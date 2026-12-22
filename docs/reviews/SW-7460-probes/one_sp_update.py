#!/usr/bin/env python3
"""one_sp_update.py PROGRAM.O: rewrites Cranelift's aarch64 prologues and
epilogues in place so that the saves move the stack pointer once (SW-7460).

Cranelift saves registers with a chain of `stp ..., [sp, #-16]!`, then
`sub sp, sp, #N`; each needs the stack pointer the one before made. This
writes the same stores and loads, to the same addresses, in as many
instructions: with one `sub sp` before them and one `add sp` after, or, for a
frame past the offsets' range or one without a `sub`, with one move for the
saves beside the frame's own. A function that saves only x29 and x30, or
probes its stack, is left alone. The frame, its layout and
everything else are unchanged. Says how many it did."""
import struct, sys

SP = 31 << 5
path = sys.argv[1]
data = bytearray(open(path, "rb").read())


def get(i):
    return struct.unpack_from("<I", data, i)[0]


def save(w):
    """A pre-indexed save by 16: its registers, and whether a pair."""
    if w & 0xFFFF83E0 == 0xA9BF0000 | SP:
        return (w & 31, w >> 10 & 31)
    if w & 0xFFFFFFE0 == 0xF81F0C00 | SP:
        return (w & 31,)


def at(regs, offset, load):
    if len(regs) == 2:
        return (0xA9400000 if load else 0xA9000000) | offset // 8 << 15 | regs[1] << 10 | SP | regs[0]
    return (0xF9400000 if load else 0xF9000000) | offset // 8 << 10 | SP | regs[0]


def moving(regs, by, load):
    """The access that also moves the stack pointer: `[sp, #-by]!` for a
    save, `[sp], #by` for a load."""
    if len(regs) == 2:
        imm = (by if load else -by) // 8 & 127
        return (0xA8C00000 if load else 0xA9800000) | imm << 15 | regs[1] << 10 | SP | regs[0]
    imm = (by if load else -by) & 511
    return (0xF8400400 if load else 0xF8000C00) | imm << 12 | SP | regs[0]


def words(ws):
    return struct.pack(f"<{len(ws)}I", *ws)


once = twice = moved = alone = exits = 0
epilogue = None
i = 0
while i + 4 <= len(data):
    if get(i) == 0xA9BF7BFD and get(i + 4) == 0x910003FD:
        epilogue, saves, j = None, [(29, 30)], i + 8
        while regs := save(get(j)):
            saves.append(regs)
            j += 4
        if len(saves) == 1:
            # A function whose tail calls need more room for arguments than
            # it was given moves x29 and x30 down first: its saves come after.
            if get(j) & 0xFFC003FF == 0xD10003FF and get(j + 8) == 0xA9007BFD and get(j + 12) == 0x910003FD:
                i = j = j + 16
                saves = []
                while regs := save(get(j)):
                    saves.append(regs)
                    j += 4
            if len(saves) < 2:
                alone += 1
                i = j
                continue
            w, depth = get(j), 16 * len(saves)
            size = w >> 10 & 0xFFF if w & 0xFFC003FF == 0xD10003FF else 0
            posts = [moving(r, 16, True) for r in reversed(saves)]
            offsets = [depth - 16 * (n + 1) for n in range(len(saves))]
            if size and size + depth <= 504:
                total = size + depth
                new = [0xD10003FF | total << 10] + [at(r, size + o, False) for r, o in zip(saves, offsets)]
                loads = [at(r, size + o, True) for r, o in reversed(list(zip(saves, offsets)))]
                epilogue = (words([0x910003FF | size << 10] + posts), words(loads + [0x910003FF | total << 10]))
                j += 4
            else:
                new = [moving(saves[-1], depth, False)] + [at(r, o, False) for r, o in zip(saves[:-1], offsets[:-1])]
                loads = [at(r, o, True) for r, o in reversed(list(zip(saves[:-1], offsets[:-1])))]
                epilogue = (words(posts), words(loads + [moving(saves[-1], depth, True)]))
            assert 4 * len(new) == j - i
            data[i:j] = words(new)
            i = j
            moved += 1
            continue
        w, depth = get(j), 16 * len(saves)
        size = w >> 10 & 0xFFF
        posts = [moving(r, 16, True) for r in reversed(saves)]
        if w & 0xFFC003FF == 0xD10003FF and size + depth <= 504:
            total = size + depth
            offsets = [total - 16 * (n + 1) for n in range(len(saves))]
            new = [0xD10003FF | total << 10]
            new += [at(r, o, False) for r, o in zip(saves[1:], offsets[1:])]
            new += [at(saves[0], offsets[0], False), 0x910003FD | (total - 16) << 10]
            loads = [at(r, o, True) for r, o in reversed(list(zip(saves, offsets)))]
            epilogue = (words([0x910003FF | size << 10] + posts), words(loads + [0x910003FF | total << 10]))
            j += 4
            once += 1
        else:
            offsets = [depth - 16 * (n + 1) for n in range(len(saves))]
            new = [moving(saves[-1], depth, False)]
            new += [at(r, o, False) for r, o in zip(saves[:-1], offsets[:-1])]
            new += [0x910003FD | (depth - 16) << 10]
            loads = [at(r, o, True) for r, o in reversed(list(zip(saves[:-1], offsets[:-1])))]
            epilogue = (words(posts), words(loads + [moving(saves[-1], depth, True)]))
            twice += 1
        assert 4 * len(new) == j - i
        data[i:j] = words(new)
        i = j
        continue
    if epilogue and data[i : i + len(epilogue[0])] == epilogue[0]:
        data[i : i + len(epilogue[0])] = epilogue[1]
        exits += 1
    i += 4
open(path, "wb").write(data)
print(f"one move: {once} functions, two: {twice}, after room for a tail call: {moved}, left alone: {alone}; {exits} exits", file=sys.stderr)
