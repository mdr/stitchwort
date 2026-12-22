// Runs the C that clif2c.py makes of const-fold's bodies (mkExpr, reassoc,
// constFolding, eval and what they call), in place of Stitchwort's runtime,
// as bt_clif_driver.c does for binary-trees. `round` is written here. Helper
// numbers and context offsets are those of the build this was made for
// (aa6e7e59d2).
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint64_t a, b, c; } R3;
#define SW __attribute__((swiftcall))
SW R3 f_7(uint64_t ctx, uint64_t frames, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t); // mkExpr depth value
SW R3 f_10(uint64_t ctx, uint64_t frames, uint64_t, uint64_t, uint64_t);                              // reassoc
SW R3 f_11(uint64_t ctx, uint64_t frames, uint64_t, uint64_t, uint64_t);                              // constFolding
SW R3 f_14(uint64_t ctx, uint64_t frames, uint64_t, uint64_t, uint64_t);                              // eval

uint64_t pinned = 1ull << 62; // the steps left
enum { FRAME_LIMIT = 24, ERROR = 40, STACK_LIMIT = 48, ROOM = 168, CONSTANTS = 192 };
enum { NAT = 1, DATA = 8 };
#define HEAP(tag) ((3892u >> ((tag) & 0xff)) & 1)

static void never(const char *what) { fprintf(stderr, "reached %s\n", what); abort(); }
uint64_t ext_73(uint64_t kind, uint64_t fields) {
  (void)kind;
  uint64_t *cell = malloc(16 + 24 * fields);
  cell[0] = 1; cell[1] = 1;
  return (uint64_t)cell;
}
void ext_66(uint64_t tag, uint64_t payload, uint64_t fields);
static void release(uint64_t *value) {
  if (!HEAP(value[0])) return;
  uint64_t *count = (uint64_t *)value[1];
  if (*count == 1) ext_66(value[0], value[1], value[2]); else --*count;
}
// The drop of a last reference: release the fields, then the cell.
void ext_66(uint64_t tag, uint64_t payload, uint64_t fields) {
  if ((tag & 0xff) != DATA) never("the drop of something that isn't a cell");
  uint64_t *cell = (uint64_t *)payload;
  for (uint64_t i = 0; i < fields; i++) release(cell + 2 + 3 * i);
  free(cell);
}
// `sw_drop_reuse` (crates/rt/src/native_abi.rs), as in rbmap_clif_driver.c.
void ext_77(uint64_t source, uint64_t token) {
  uint64_t *src = (uint64_t *)source, *tok = (uint64_t *)token;
  uint64_t value[3] = {src[0], src[1], src[2]};
  src[0] = src[1] = src[2] = 0;
  if ((value[0] & 0xff) == DATA) {
    uint64_t *cell = (uint64_t *)value[1];
    if (cell[0] == 1 && cell[1] == 1) {
      for (uint64_t i = 0; i < value[2]; i++) {
        release(cell + 2 + 3 * i);
        cell[2 + 3 * i] = 0;
      }
      tok[0] = value[0]; tok[1] = value[1]; tok[2] = value[2];
      return;
    }
  }
  release(value);
  tok[0] = tok[1] = tok[2] = 0;
}
// A cell whose fields have been moved out, of a size the inline cache
// doesn't take.
void ext_76(uint64_t cell, uint64_t fields) { (void)fields; free((void *)cell); }
void ext_93(uint64_t ctx, uint64_t cell, uint64_t fields) { (void)ctx; (void)fields; free((void *)cell); }
// Constants: not yet computed, then kept with a reference of the table's.
uint64_t ext_83(uint64_t ctx, uint64_t index, uint64_t out) { (void)ctx; (void)index; (void)out; return 0; }
void ext_84(uint64_t ctx, uint64_t index, uint64_t value) {
  uint64_t *slot = (uint64_t *)(*(uint64_t *)(ctx + CONSTANTS) + 24 * index);
  memcpy(slot, (void *)value, 24);
  if (HEAP(slot[0])) ++*(uint64_t *)slot[1];
}
void ext_68(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e) { (void)a; (void)b; (void)c; (void)d; (void)e; never("an error exit (68)"); }
void ext_74(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e) { (void)a; (void)b; (void)c; (void)d; (void)e; never("an error exit (74)"); }
void ext_78(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e) { (void)a; (void)b; (void)c; (void)d; (void)e; never("an error exit (78)"); }
uint64_t ext_80(uint64_t a, uint64_t b, uint64_t c, uint64_t d) { (void)a; (void)b; (void)c; (void)d; never("helper 80"); return 0; }
void ext_81(uint64_t a, uint64_t b) { (void)a; (void)b; never("helper 81"); }

static int the_argc;
static char **the_argv;

static void *run(void *unused) {
  (void)unused;
  int argc = the_argc;
  char **argv = the_argv;
  uint64_t *context = calloc(512, 8), *constants = calloc(512, 8);
  uint64_t ctx = (uint64_t)context;
  context[FRAME_LIMIT / 8] = 2000000;
  context[STACK_LIMIT / 8] = 4096;
  context[ROOM / 8] = 1ull << 40;
  context[CONSTANTS / 8] = (uint64_t)constants;
  memset(constants, 255, 512 * 8);
  uint64_t depth = argc > 1 ? strtoull(argv[1], 0, 10) : 20, rounds = argc > 2 ? strtoull(argv[2], 0, 10) : 1;
  int borrows = -1;
  for (uint64_t start = 1; start <= rounds; start++) {
    R3 e = f_7(ctx, 1, NAT, depth, 0, NAT, start, 0);
    // `e` is used twice. Whether `eval` owns its argument (the caller then
    // passes a second reference) or borrows it is found by looking: give it
    // a second reference and see whether it is still there afterwards.
    uint64_t *root = (uint64_t *)e.b;
    ++root[0];
    R3 before = f_14(ctx, 1, e.a, e.b, e.c);
    if (borrows < 0) { borrows = root[0] == 2; fprintf(stderr, "eval %s its argument\n", borrows ? "borrows" : "owns"); }
    if (borrows) --root[0];
    R3 r = f_10(ctx, 1, e.a, e.b, e.c);
    R3 folded = f_11(ctx, 1, r.a, r.b, r.c);
    R3 after = f_14(ctx, 1, folded.a, folded.b, folded.c);
    if (borrows) release((uint64_t *)&folded);
    printf("%llu %llu\n", before.b, after.b);
  }
  return (void *)(uintptr_t)(context[ERROR / 8] != 0);
}

// Reassociating makes a chain of 2^depth additions, walked by recursion:
// Stitchwort reserves a stack for its frame limit, so this does too.
int main(int argc, char **argv) {
  the_argc = argc;
  the_argv = argv;
  pthread_attr_t attr;
  pthread_attr_init(&attr);
  pthread_attr_setstacksize(&attr, 4ull << 30);
  pthread_t thread;
  void *result;
  if (pthread_create(&thread, &attr, run, 0)) return 2;
  pthread_join(thread, &result);
  return result != 0;
}
