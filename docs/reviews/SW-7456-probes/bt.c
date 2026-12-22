// binary-trees (bench/compare/binary-trees) written by hand in C twice over,
// to split its gap to Lean by design choice (SW-7456, docs/proposals/native-gap.md).
//
//   -DWIDE=1    values are three words (kind+constructor, payload, length) and a
//               cell is two counts plus 24 bytes a field, 64 bytes for a node:
//               Stitchwort's layout (crates/rt/src/native_abi.rs). Functions
//               take a context and the frames pending, as its native code does.
//   -DWIDE=0    values are one word (a pointer, or a number with its low bit
//               set) and a node is an 8-byte header plus 8 bytes a field, 24
//               bytes: Lean's layout (lean.h).
//   -DCHECKS=1  every call counts a step, tests the frame limit and the stack
//               pointer first, and tests an error flag after: Stitchwort's
//               limits (crates/native/src/n1.rs, "Counting").
//   -DOWNED=1   `check` owns the tree and frees each node as it walks, testing
//               for sharing first (Stitchwort). 0: `check` borrows the tree and
//               the caller frees it whole afterwards (Lean's generated C).
//
// All four programs print bench/compare/binary-trees/expected.txt. Both
// layouts share the depth-0 node, as both compilers do (a hoisted constant).
// Allocation is a free list in both; WIDE=1 has it inline (the cell cache),
// WIDE=0 behind a call (Lean calls mimalloc).
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef WIDE
#define WIDE 1
#endif
#ifndef CHECKS
#define CHECKS 1
#endif
#ifndef OWNED
#define OWNED 1
#endif

typedef struct Ctx {
  uint64_t steps, frame_limit, error, stack_limit;
  void *cache;
  uint64_t room;
} Ctx;
// Filled in at run time through a volatile, so the compiler can't fold the
// limits into the code: Stitchwort's native code loads them from its context.
static volatile Ctx start = {~0ull >> 1, 2000000, 0, 4096, 0, 1ull << 40};

#define UNLIKELY(x) __builtin_expect(!!(x), 0)

#if CHECKS
#define BEFORE_CALL(fail)                                                       \
  do {                                                                          \
    if (UNLIKELY(c->steps == 0)) { c->error = 1; return fail; }                 \
    c->steps--;                                                                 \
    if (UNLIKELY(frames >= c->frame_limit) |                                    \
        UNLIKELY((uint64_t)__builtin_frame_address(0) < c->stack_limit)) {      \
      c->error = 2; return fail;                                                \
    }                                                                           \
  } while (0)
#define AFTER_CALL(fail) do { if (UNLIKELY(c->error)) return fail; } while (0)
#else
#define BEFORE_CALL(fail) do { } while (0)
#define AFTER_CALL(fail) do { } while (0)
#endif

#if WIDE
// ------------------------------------------------------------ three words
typedef struct { uint64_t tag, payload, len; } V;
typedef struct Cell { uint64_t strong, weak; V f[2]; } Cell;
enum { K_NAT = 1, K_TAG = 7, K_DATA = 8 };
#define KIND(v) ((v).tag & 0xff)
// The kinds whose payload is a counted pointer, as native code tests them.
#define HEAP(v) ((3892u >> KIND(v)) & 1)
#define RET __attribute__((swiftcall)) V
static const V ERASED = {0, 0, 0};
static const V LEAF = {K_TAG, 0, 0};
static V nat(uint64_t n) { V v = {K_NAT, n, 0}; return v; }

__attribute__((noinline)) static Cell *alloc_slow(void) { return malloc(sizeof(Cell)); }
__attribute__((noinline)) static V nat_slow(V a, V b) { (void)a; (void)b; abort(); }
__attribute__((noinline)) static void drop_slow(V v) { (void)v; abort(); }

static inline V node(Ctx *c, V l, V r) {
  Cell *p = c->cache;
  if (p) { c->cache = *(void **)p; c->room += 64; } else { p = alloc_slow(); p->weak = 1; }
  p->strong = 1;
  p->f[0] = l;
  p->f[1] = r;
  V v = {K_DATA | (1ull << 32), (uint64_t)p, 2};
  return v;
}
static inline void inc(V v) { if (HEAP(v)) ++*(uint64_t *)v.payload; }
static inline V nat_add(V a, V b) {
  uint64_t r;
  if (UNLIKELY(KIND(a) != K_NAT) | UNLIKELY(KIND(b) != K_NAT)) return nat_slow(a, b);
  if (UNLIKELY(__builtin_add_overflow(a.payload, b.payload, &r))) return nat_slow(a, b);
  return nat(r);
}

static V shared_node;
__attribute__((swiftcall, noinline)) static V make(Ctx *c, uint64_t frames, uint64_t dt, uint64_t depth, uint64_t dl) {
  // A number is a value too: its kind is tested before it is matched.
  if (UNLIKELY((dt & 0xff) != K_NAT)) abort();
  (void)dl;
  if (depth == 0) { inc(shared_node); return shared_node; }
  BEFORE_CALL(ERASED);
  V l = make(c, frames + 1, K_NAT, depth - 1, 0);
  AFTER_CALL(ERASED);
  BEFORE_CALL(ERASED);
  V r = make(c, frames + 1, K_NAT, depth - 1, 0);
  AFTER_CALL(ERASED);
  return node(c, l, r);
}

#if OWNED
__attribute__((swiftcall, noinline)) static V check(Ctx *c, uint64_t frames, uint64_t t0, uint64_t t1, uint64_t t2) {
  if ((t0 >> 32) == 0) return nat(0);
  Cell *p = (Cell *)t1;
  V l = p->f[0], r = p->f[1];
  if (p->strong == 1) {
    // Unique: the fields move out and the cell goes back to the cache.
    if (t2 == 2 && c->room >= 64) { *(void **)p = c->cache; c->cache = p; c->room -= 64; }
    else free(p);
  } else {
    inc(l);
    inc(r);
    --p->strong;
  }
  BEFORE_CALL(ERASED);
  V a = check(c, frames + 1, l.tag, l.payload, l.len);
  AFTER_CALL(ERASED);
  a = nat_add(nat(1), a);
  BEFORE_CALL(ERASED);
  V b = check(c, frames + 1, r.tag, r.payload, r.len);
  AFTER_CALL(ERASED);
  return nat_add(a, b);
}
static void release(Ctx *c, V t) { (void)c; (void)t; }
#else
__attribute__((swiftcall, noinline)) static V check(Ctx *c, uint64_t frames, uint64_t t0, uint64_t t1, uint64_t t2) {
  (void)t2;
  if ((t0 >> 32) == 0) return nat(0);
  Cell *p = (Cell *)t1;
  BEFORE_CALL(ERASED);
  V a = check(c, frames + 1, p->f[0].tag, p->f[0].payload, p->f[0].len);
  AFTER_CALL(ERASED);
  a = nat_add(nat(1), a);
  BEFORE_CALL(ERASED);
  V b = check(c, frames + 1, p->f[1].tag, p->f[1].payload, p->f[1].len);
  AFTER_CALL(ERASED);
  return nat_add(a, b);
}
__attribute__((noinline)) static void release(Ctx *c, V t) {
  if (!HEAP(t)) return;
  Cell *p = (Cell *)t.payload;
  if (p->strong != 1) { --p->strong; return; }
  release(c, p->f[0]);
  release(c, p->f[1]);
  *(void **)p = c->cache; c->cache = p; c->room -= 64;
}
#endif

static uint64_t run_make_check(Ctx *c, uint64_t depth) {
  V t = make(c, 1, K_NAT, depth, 0);
  V n = check(c, 1, t.tag, t.payload, t.len);
  release(c, t);
  return n.payload;
}
typedef V Tree;
static Tree keep(Ctx *c, uint64_t depth) { return make(c, 1, K_NAT, depth, 0); }
static uint64_t check_kept(Ctx *c, Tree t) {
  V n = check(c, 1, t.tag, t.payload, t.len);
  release(c, t);
  return n.payload;
}
static void init(Ctx *c) { shared_node = node(c, LEAF, LEAF); }

#else
// --------------------------------------------------------------- one word
typedef struct Obj { int32_t rc; uint16_t size; uint8_t other, tag; struct Obj *f[2]; } Obj;
typedef Obj *V;
#define SCALAR(v) ((uintptr_t)(v) & 1)
#define BOX(n) ((V)(((uintptr_t)(n) << 1) | 1))
#define UNBOX(v) ((uintptr_t)(v) >> 1)
static const V ERASED = 0;

__attribute__((noinline)) static Obj *alloc(Ctx *c) {
  Obj *p = c->cache;
  if (p) { c->cache = *(void **)p; return p; }
  return malloc(sizeof(Obj));
}
__attribute__((noinline)) static void dealloc(Ctx *c, Obj *p) { *(void **)p = c->cache; c->cache = p; }
__attribute__((noinline)) static V nat_slow(V a, V b) { (void)a; (void)b; abort(); }

static inline V node(Ctx *c, V l, V r) {
  Obj *p = alloc(c);
  p->rc = 1; p->size = 24; p->other = 2; p->tag = 1;
  p->f[0] = l;
  p->f[1] = r;
  return p;
}
static inline V nat_add(V a, V b) {
  if (UNLIKELY(!(SCALAR(a) && SCALAR(b)))) return nat_slow(a, b);
  uintptr_t r = UNBOX(a) + UNBOX(b);
  if (UNLIKELY(r >> 63)) return nat_slow(a, b);
  return BOX(r);
}
// Lean's persistent objects have a count of 0 and are never counted.
static Obj shared_node = {0, 24, 2, 1, {BOX(0), BOX(0)}};

__attribute__((noinline)) static V make(Ctx *c, uint64_t frames, V depth) {
  (void)frames;
  if (depth == BOX(0)) return &shared_node;
  if (UNLIKELY(!SCALAR(depth))) abort();
  V less = BOX(UNBOX(depth) - 1);
  BEFORE_CALL(ERASED);
  V l = make(c, frames + 1, less);
  AFTER_CALL(ERASED);
  BEFORE_CALL(ERASED);
  V r = make(c, frames + 1, less);
  AFTER_CALL(ERASED);
  return node(c, l, r);
}

__attribute__((noinline)) static void release(Ctx *c, V t) {
  if (SCALAR(t)) return;
  if (t->rc > 1) { --t->rc; return; }
  if (t->rc == 0) return;
  release(c, t->f[0]);
  release(c, t->f[1]);
  dealloc(c, t);
}

#if OWNED
__attribute__((noinline)) static V check(Ctx *c, uint64_t frames, V t) {
  (void)frames;
  if (SCALAR(t)) return BOX(0);
  V l = t->f[0], r = t->f[1];
  if (t->rc == 1) dealloc(c, t);
  else {
    if (!SCALAR(l) && l->rc > 0) ++l->rc;
    if (!SCALAR(r) && r->rc > 0) ++r->rc;
    if (t->rc > 1) --t->rc;
  }
  BEFORE_CALL(ERASED);
  V a = check(c, frames + 1, l);
  AFTER_CALL(ERASED);
  a = nat_add(BOX(1), a);
  BEFORE_CALL(ERASED);
  V b = check(c, frames + 1, r);
  AFTER_CALL(ERASED);
  return nat_add(a, b);
}
#define RELEASE(c, t) ((void)0)
#else
__attribute__((noinline)) static V check(Ctx *c, uint64_t frames, V t) {
  (void)frames;
  if (SCALAR(t)) return BOX(0);
  BEFORE_CALL(ERASED);
  V a = check(c, frames + 1, t->f[0]);
  AFTER_CALL(ERASED);
  a = nat_add(BOX(1), a);
  BEFORE_CALL(ERASED);
  V b = check(c, frames + 1, t->f[1]);
  AFTER_CALL(ERASED);
  return nat_add(a, b);
}
#define RELEASE(c, t) release(c, t)
#endif

static uint64_t run_make_check(Ctx *c, uint64_t depth) {
  V t = make(c, 1, BOX(depth));
  V n = check(c, 1, t);
  RELEASE(c, t);
  return UNBOX(n);
}
typedef V Tree;
static Tree keep(Ctx *c, uint64_t depth) { return make(c, 1, BOX(depth)); }
static uint64_t check_kept(Ctx *c, Tree t) {
  V n = check(c, 1, t);
  RELEASE(c, t);
  return UNBOX(n);
}
static void init(Ctx *c) { (void)c; }
#endif

int main(int argc, char **argv) {
  Ctx *c = malloc(sizeof(Ctx));
  *c = start;
  uint64_t max_depth = argc > 1 ? strtoull(argv[1], 0, 10) : 18, min_depth = 4;
  init(c);
  printf("stretch tree of depth %llu\t check: %llu\n", max_depth + 1, run_make_check(c, max_depth + 1));
  Tree long_lived = keep(c, max_depth);
  for (uint64_t depth = min_depth; depth <= max_depth; depth += 2) {
    uint64_t count = 1ull << (max_depth - depth + min_depth), total = 0;
    for (uint64_t i = 0; i < count; i++) total += run_make_check(c, depth);
    printf("%llu\t trees of depth %llu\t check: %llu\n", count, depth, total);
  }
  printf("long lived tree of depth %llu\t check: %llu\n", max_depth, check_kept(c, long_lived));
  return 0;
}
