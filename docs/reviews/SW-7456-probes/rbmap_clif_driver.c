// Runs the C that clif2c.py makes of rbmap's hot bodies (Tree.ins, the two
// balance functions, Tree.insert, mkMap and their in-place copies), in place
// of Stitchwort's runtime, as bt_clif_driver.c does for binary-trees. The
// final count is a walk written here. Helper numbers and context offsets are
// those of the build this was made for (aa6e7e59d2).
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { uint64_t a, b, c; } R3;
#define SW __attribute__((swiftcall))
SW R3 f_10(uint64_t ctx, uint64_t frames, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t); // mkMap

uint64_t pinned = 1ull << 62; // the steps left
enum { FRAME_LIMIT = 24, ERROR = 40, STACK_LIMIT = 48, ROOM = 168 };
enum { NAT = 1, TAG = 7, DATA = 8 };
#define HEAP(tag) ((3892u >> ((tag) & 0xff)) & 1)

static void never(const char *what) { fprintf(stderr, "reached %s\n", what); abort(); }
uint64_t ext_47(uint64_t kind, uint64_t fields) {
  (void)kind;
  uint64_t *cell = malloc(16 + 24 * fields);
  cell[0] = 1; cell[1] = 1;
  return (uint64_t)cell;
}
// The drop of a last reference: release the fields, then the cell.
void ext_40(uint64_t tag, uint64_t payload, uint64_t fields) {
  if ((tag & 0xff) != DATA) never("the drop of something that isn't a cell");
  uint64_t *cell = (uint64_t *)payload;
  for (uint64_t i = 0; i < fields; i++) {
    uint64_t *field = cell + 2 + 3 * i;
    if (!HEAP(field[0])) continue;
    uint64_t *count = (uint64_t *)field[1];
    if (*count == 1) ext_40(field[0], field[1], field[2]); else --*count;
  }
  free(cell);
}
void ext_42(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e) { (void)a; (void)b; (void)c; (void)d; (void)e; never("an error exit (42)"); }
void ext_48(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e) { (void)a; (void)b; (void)c; (void)d; (void)e; never("an error exit (48)"); }
void ext_52(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e) { (void)a; (void)b; (void)c; (void)d; (void)e; never("an error exit (52)"); }
void ext_50(uint64_t a, uint64_t b) { (void)a; (void)b; never("helper 50"); }
static void release(uint64_t *value) {
  if (!HEAP(value[0])) return;
  uint64_t *count = (uint64_t *)value[1];
  if (*count == 1) ext_40(value[0], value[1], value[2]); else --*count;
}
// `sw_drop_reuse` (crates/rt/src/native_abi.rs): a unique cell has its fields
// released and becomes the token; anything else is released, with no token.
void ext_51(uint64_t source, uint64_t token) {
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
void ext_55(uint64_t a, uint64_t b) { (void)a; (void)b; never("helper 55"); }
uint64_t ext_54(uint64_t a, uint64_t b, uint64_t c, uint64_t d) { (void)a; (void)b; (void)c; (void)d; never("helper 54"); return 0; }

static uint64_t count_true(uint64_t tag, uint64_t payload, uint64_t acc) {
  if ((tag & 0xff) != DATA) return acc;
  uint64_t *cell = (uint64_t *)payload;
  acc = count_true(cell[2 + 3], cell[2 + 4], acc);
  if (cell[2 + 9] >> 32) acc++;
  return count_true(cell[2 + 12], cell[2 + 13], acc);
}

int main(int argc, char **argv) {
  uint64_t *context = calloc(512, 8);
  context[FRAME_LIMIT / 8] = 2000000;
  context[STACK_LIMIT / 8] = 4096;
  context[ROOM / 8] = 1ull << 40;
  uint64_t count = argc > 1 ? strtoull(argv[1], 0, 10) : 2000000;
  R3 tree = f_10((uint64_t)context, 1, NAT, count, 0, TAG, 0, 0);
  if (context[ERROR / 8]) return 1;
  printf("%llu\n", count_true(tree.a, tree.b, 0));
  return 0;
}
