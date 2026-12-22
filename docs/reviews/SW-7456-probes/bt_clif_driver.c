// Runs the C that clif2c.py makes of binary-trees' four hot bodies (Tree.make,
// Tree.check, checks and the shared depth-0 node), in place of Stitchwort's
// runtime: a context laid out as the native code expects, the runtime helpers
// those bodies can reach, and `main` written by hand. See README.md here.
//
// The context's offsets and the helpers' numbers are read off the listing of
// the build this was made for (aa6e7e59d2); another build may differ, and a
// helper that isn't defined here fails at link time, by its number.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint64_t a, b, c; } R3;
#define SW __attribute__((swiftcall))
SW R3 f_8(uint64_t ctx, uint64_t frames, uint64_t t, uint64_t p, uint64_t l);   // Tree.make
SW R3 f_9(uint64_t ctx, uint64_t frames, uint64_t t, uint64_t p, uint64_t l);   // Tree.check
SW R3 f_10(uint64_t ctx, uint64_t frames, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
           uint64_t, uint64_t);                                                // checks

uint64_t pinned = 1ull << 62; // the steps left
enum { FRAME_LIMIT = 24, ERROR = 40, STACK_LIMIT = 48, CACHE = 112, ROOM = 168, CONSTANTS = 192, NODE_CONSTANT = 408 };
enum { NAT = 1 };

static void never(const char *what) { fprintf(stderr, "reached %s\n", what); abort(); }
// A cell the cache couldn't give: both counts 1, as `Rc` makes it.
uint64_t ext_55(uint64_t kind, uint64_t fields) {
  (void)kind;
  uint64_t *cell = malloc(16 + 24 * fields);
  cell[0] = 1; cell[1] = 1;
  return (uint64_t)cell;
}
// A constant not yet computed: say so, and keep the value the body then makes
// (the table's reference is one more count).
uint64_t ext_65(uint64_t ctx, uint64_t index, uint64_t out) { (void)ctx; (void)index; (void)out; return 0; }
void ext_66(uint64_t ctx, uint64_t index, uint64_t value) {
  (void)index;
  uint64_t *slot = (uint64_t *)(*(uint64_t *)(ctx + CONSTANTS) + NODE_CONSTANT);
  memcpy(slot, (void *)value, 24);
  ++*(uint64_t *)slot[1];
}
void ext_48(uint64_t a, uint64_t b, uint64_t c) { (void)a; (void)b; (void)c; never("the drop of a last reference"); }
void ext_50(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e) { (void)a; (void)b; (void)c; (void)d; (void)e; never("an error exit"); }
void ext_60(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e) { (void)a; (void)b; (void)c; (void)d; (void)e; never("helper 60"); }
void ext_63(uint64_t a, uint64_t b) { (void)a; (void)b; never("helper 63"); }
void ext_75(uint64_t a, uint64_t b, uint64_t c) { (void)a; (void)b; (void)c; never("a free past the cache"); }

static uint64_t make_check(uint64_t ctx, uint64_t depth) {
  R3 tree = f_8(ctx, 1, NAT, depth, 0);
  return f_9(ctx, 1, tree.a, tree.b, tree.c).b;
}

int main(int argc, char **argv) {
  uint64_t *context = calloc(512, 8), *constants = calloc(512, 8);
  uint64_t ctx = (uint64_t)context;
  context[FRAME_LIMIT / 8] = 2000000;
  context[STACK_LIMIT / 8] = 4096;
  context[ROOM / 8] = 1ull << 40;
  context[CONSTANTS / 8] = (uint64_t)constants;
  *((uint8_t *)constants + NODE_CONSTANT) = 255;
  uint64_t max_depth = argc > 1 ? strtoull(argv[1], 0, 10) : 18, min_depth = 4;
  printf("stretch tree of depth %llu\t check: %llu\n", max_depth + 1, make_check(ctx, max_depth + 1));
  R3 long_lived = f_8(ctx, 1, NAT, max_depth, 0);
  for (uint64_t depth = min_depth; depth <= max_depth; depth += 2) {
    uint64_t count = 1ull << (max_depth - depth + min_depth);
    R3 total = f_10(ctx, 1, NAT, count, 0, NAT, depth, 0, NAT, 0, 0);
    printf("%llu\t trees of depth %llu\t check: %llu\n", count, depth, total.b);
  }
  printf("long lived tree of depth %llu\t check: %llu\n", max_depth, f_9(ctx, 1, long_lived.a, long_lived.b, long_lived.c).b);
  return context[ERROR / 8] != 0;
}
