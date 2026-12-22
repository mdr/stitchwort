// rbmap (bench/compare/rbmap, Lean's tests/compile_bench/rbmap.lean) written by
// hand in C in two layouts, to split its gap to Lean by design choice
// (SW-7456, docs/proposals/native-gap.md). The flags are bt.c's:
//
//   -DWIDE=1    Stitchwort's layout: three-word values, a node of two counts
//               and five 24-byte fields (colour, left, key, value, right), 136
//               bytes; arguments and results as three words each.
//   -DWIDE=0    Lean's: one-word values, a node of an 8-byte header, three
//               pointers and two bytes (colour, value), 40 bytes.
//   -DCHECKS=1  Stitchwort's limits around every call.
//
// Both own the tree, take a unique node apart and build the result in the
// same cell (both compilers do), and count a shared node's fields otherwise.
// The benchmark inserts keys in falling order, so an insertion only ever goes
// left: the branches for an equal or larger key and `balanceRight` are never
// reached, and are `abort()` here.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef WIDE
#define WIDE 1
#endif
#ifndef CHECKS
#define CHECKS 1
#endif

typedef struct Ctx {
  uint64_t steps, frame_limit, error, stack_limit;
  void *cache;
  uint64_t room;
} Ctx;
static volatile Ctx start = {~0ull >> 1, 2000000, 0, 4096, 0, 1ull << 40};

#define UNLIKELY(x) __builtin_expect(!!(x), 0)
#define INLINE __attribute__((always_inline)) static inline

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
typedef V C;
typedef V B;
typedef struct Cell { uint64_t strong, weak; V f[5]; } Cell;
enum { K_NAT = 1, K_TAG = 7, K_DATA = 8 };
#define KIND(v) ((v).tag & 0xff)
#define HEAP(v) ((3892u >> KIND(v)) & 1)
#define RET __attribute__((swiftcall, noinline)) static V
#define VP(x) uint64_t x##0, uint64_t x##1, uint64_t x##2
#define VV(x) ((V){x##0, x##1, x##2})
#define VA(v) (v).tag, (v).payload, (v).len
static const V ERASED = {0, 0, 0};
static const V LEAF = {K_TAG, 0, 0};
static const V RED = {K_TAG, 0, 0};
static const V BLACK = {K_TAG | (1ull << 32), 0, 0};
#define IS_LEAF(t) (((t).tag >> 32) == 0)
#define IS_RED(x) (((x).tag >> 32) == 0)
#define IS_TRUE(x) (((x).tag >> 32) == 1)
INLINE V nat(uint64_t n) { return (V){K_NAT, n, 0}; }
INLINE V flag(int b) { return (V){K_TAG | ((uint64_t)b << 32), 0, 0}; }
__attribute__((noinline)) static Cell *alloc_slow(void) { Cell *p = malloc(sizeof(Cell)); p->weak = 1; return p; }
__attribute__((noinline)) static int nat_slow(V a, V b) { (void)a; (void)b; abort(); }
INLINE void inc(V v) { if (HEAP(v)) ++*(uint64_t *)v.payload; }
INLINE int nat_lt(V a, V b) {
  if (UNLIKELY(KIND(a) != K_NAT) | UNLIKELY(KIND(b) != K_NAT)) return nat_slow(a, b);
  return a.payload < b.payload;
}
typedef struct { C color; V l; V key; B val; V r; Cell *tok; } Parts;
INLINE Parts take(Ctx *c, V t) {
  (void)c;
  Cell *p = (Cell *)t.payload;
  Parts r = {p->f[0], p->f[1], p->f[2], p->f[3], p->f[4], 0};
  if (p->strong == 1) r.tok = p;
  else { inc(r.color); inc(r.l); inc(r.key); inc(r.val); inc(r.r); --p->strong; }
  return r;
}
INLINE C color_of(V t) { return ((Cell *)t.payload)->f[0]; }
INLINE V mk(Ctx *c, Cell *p, C color, V l, V key, B val, V r) {
  if (!p) {
    p = c->cache;
    if (p) { c->cache = *(void **)p; c->room += 136; } else p = alloc_slow();
  }
  p->strong = 1;
  p->f[0] = color; p->f[1] = l; p->f[2] = key; p->f[3] = val; p->f[4] = r;
  return (V){K_DATA | (1ull << 32), (uint64_t)p, 5};
}
INLINE void drop_tok(Ctx *c, Cell *p) {
  if (!p) return;
  if (c->room >= 136) { *(void **)p = c->cache; c->cache = p; c->room -= 136; } else free(p);
}
#define NODE_L(t) (((Cell *)(t).payload)->f[1])
#define NODE_VAL(t) (((Cell *)(t).payload)->f[3])
#define NODE_R(t) (((Cell *)(t).payload)->f[4])

#else
// --------------------------------------------------------------- one word
typedef struct Obj { int32_t rc; uint16_t size; uint8_t other, tag; struct Obj *f[3]; uint8_t color, val; } Obj;
typedef Obj *V;
typedef uint8_t C;
typedef uint8_t B;
#define SCALAR(v) ((uintptr_t)(v) & 1)
#define BOX(n) ((V)(((uintptr_t)(n) << 1) | 1))
#define RET __attribute__((noinline)) static V
#define VP(x) V x
#define VV(x) (x)
#define VA(v) (v)
static const V ERASED = 0;
#define LEAF BOX(0)
#define RED 0
#define BLACK 1
#define IS_LEAF(t) SCALAR(t)
#define IS_RED(x) ((x) == 0)
#define IS_TRUE(x) ((x) == 1)
INLINE V nat(uint64_t n) { return BOX(n); }
INLINE B flag(int b) { return (B)b; }
// Lean allocates and frees through calls of its allocator.
__attribute__((noinline)) static Obj *alloc(Ctx *c) {
  Obj *p = c->cache;
  if (p) { c->cache = *(void **)p; return p; }
  return malloc(sizeof(Obj));
}
__attribute__((noinline)) static void dealloc(Ctx *c, Obj *p) { *(void **)p = c->cache; c->cache = p; }
__attribute__((noinline)) static int nat_slow(V a, V b) { (void)a; (void)b; abort(); }
INLINE void inc(V v) { if (!SCALAR(v) && v->rc > 0) ++v->rc; }
INLINE int nat_lt(V a, V b) {
  if (UNLIKELY(!(SCALAR(a) && SCALAR(b)))) return nat_slow(a, b);
  return (uintptr_t)a < (uintptr_t)b;
}
typedef struct { C color; V l; V key; B val; V r; Obj *tok; } Parts;
INLINE Parts take(Ctx *c, V t) {
  (void)c;
  Parts r = {t->color, t->f[0], t->f[1], t->val, t->f[2], 0};
  if (t->rc == 1) r.tok = t;
  else { inc(r.l); inc(r.key); inc(r.r); --t->rc; }
  return r;
}
INLINE C color_of(V t) { return t->color; }
INLINE V mk(Ctx *c, Obj *p, C color, V l, V key, B val, V r) {
  if (!p) p = alloc(c);
  p->rc = 1; p->size = 40; p->other = 3; p->tag = 1;
  p->f[0] = l; p->f[1] = key; p->f[2] = r; p->color = color; p->val = val;
  return p;
}
INLINE void drop_tok(Ctx *c, Obj *p) { if (p) dealloc(c, p); }
#define NODE_L(t) ((t)->f[0])
#define NODE_VAL(t) ((t)->val)
#define NODE_R(t) ((t)->f[2])
#endif

// ------------------------------------------------------------ the program
#if WIDE
#define KP(x) VP(x)
#define KA(x) VA(x)
#define BP(x) VP(x)
#define BV(x) VV(x)
#define BA(x) VA(x)
#else
#define KP(x) V x
#define KA(x) (x)
#define BP(x) B x
#define BV(x) (x)
#define BA(x) (x)
#endif

RET balance_left(Ctx *c, uint64_t frames, VP(l_), KP(key_), BP(val_), VP(right_)) {
  V l = VV(l_), key = VV(key_), right = VV(right_);
  B val = BV(val_);
  (void)frames;
  if (IS_LEAF(l)) abort();
  Parts p = take(c, l);
  if (!IS_LEAF(p.l) && IS_RED(color_of(p.l))) {
    Parts q = take(c, p.l);
    V a = mk(c, q.tok, BLACK, q.l, q.key, q.val, q.r);
    V b = mk(c, 0, BLACK, p.r, key, val, right);
    return mk(c, p.tok, RED, a, p.key, p.val, b);
  }
  if (!IS_LEAF(p.r) && IS_RED(color_of(p.r))) {
    Parts q = take(c, p.r);
    V a = mk(c, q.tok, BLACK, p.l, p.key, p.val, q.l);
    V b = mk(c, 0, BLACK, q.r, key, val, right);
    return mk(c, p.tok, RED, a, q.key, q.val, b);
  }
  V a = mk(c, p.tok, RED, p.l, p.key, p.val, p.r);
  return mk(c, 0, BLACK, a, key, val, right);
}

RET ins(Ctx *c, uint64_t frames, VP(t_), KP(k_), BP(v_)) {
  V t = VV(t_), k = VV(k_);
  B v = BV(v_);
  if (IS_LEAF(t)) return mk(c, 0, RED, LEAF, k, v, LEAF);
  Parts p = take(c, t);
  if (!nat_lt(k, p.key)) abort();
  if (IS_RED(p.color)) {
    BEFORE_CALL(ERASED);
    V a = ins(c, frames + 1, VA(p.l), KA(k), BA(v));
    AFTER_CALL(ERASED);
    return mk(c, p.tok, RED, a, p.key, p.val, p.r);
  }
  if (!IS_LEAF(p.l) && IS_RED(color_of(p.l))) {
    BEFORE_CALL(ERASED);
    V a = ins(c, frames + 1, VA(p.l), KA(k), BA(v));
    AFTER_CALL(ERASED);
    drop_tok(c, p.tok);
    BEFORE_CALL(ERASED);
    V r = balance_left(c, frames + 1, VA(a), KA(p.key), BA(p.val), VA(p.r));
    AFTER_CALL(ERASED);
    return r;
  }
  BEFORE_CALL(ERASED);
  V a = ins(c, frames + 1, VA(p.l), KA(k), BA(v));
  AFTER_CALL(ERASED);
  return mk(c, p.tok, BLACK, a, p.key, p.val, p.r);
}

RET insert(Ctx *c, uint64_t frames, VP(t_), KP(k_), BP(v_)) {
  V t = VV(t_), k = VV(k_);
  B v = BV(v_);
  int red = !IS_LEAF(t) && IS_RED(color_of(t));
  BEFORE_CALL(ERASED);
  V r = ins(c, frames + 1, VA(t), KA(k), BA(v));
  AFTER_CALL(ERASED);
  if (!red || IS_LEAF(r)) return r;
  Parts p = take(c, r);
  return mk(c, p.tok, BLACK, p.l, p.key, p.val, p.r);
}

static uint64_t count_true(V t, uint64_t acc) {
  if (IS_LEAF(t)) return acc;
  acc = count_true(NODE_L(t), acc);
  if (IS_TRUE(NODE_VAL(t))) acc++;
  return count_true(NODE_R(t), acc);
}

int main(int argc, char **argv) {
  Ctx *c = malloc(sizeof(Ctx));
  *c = start;
  uint64_t count = argc > 1 ? strtoull(argv[1], 0, 10) : 2000000, frames = 1;
  V tree = LEAF;
  for (uint64_t key = count; key-- > 0;) {
    // The loop is a tail call in Stitchwort: a step, no frame.
#if CHECKS
    if (UNLIKELY(c->steps == 0)) return 1;
    c->steps--;
    BEFORE_CALL(1);
#endif
    V k = nat(key);
    B v = flag(key % 10 == 0);
    tree = insert(c, frames + 1, VA(tree), KA(k), BA(v));
    AFTER_CALL(1);
  }
  printf("%llu\n", count_true(tree, 0));
  return 0;
}
