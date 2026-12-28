"""Verify an order-six certificate directly, with one pass over the marked text.

No construction code or template data is needed. After the line 'sigma q'
each whitespace-separated token is a decimal letter, optionally followed
by * if that occurrence is marked. Use - for standard input.
"""
import argparse
from pathlib import Path
import sys


class Seen:
    """Lazy bitset of integers, 65536 integers per allocated block."""
    def __init__(self):
        self.blocks = {}
        self.count = 0

    def add(self, number):
        block, offset = divmod(number, 65536)
        buf = self.blocks.get(block)
        if buf is None:
            buf = self.blocks[block] = bytearray(8192)
        i, b = divmod(offset, 8)
        mask = 1 << b
        if buf[i] & mask:
            return False
        buf[i] |= mask
        self.count += 1
        return True


def verify(lines):
    """Read any iterable of text lines. Reject a failure by raising ValueError."""
    lines = iter(lines)
    header = next(lines, "").split()
    if (len(header) != 2 or header[0] != "sigma"
            or not header[1].isascii() or not header[1].isdecimal()):
        raise ValueError("expected header 'sigma q'")
    q = int(header[1])
    if q < 3:
        raise ValueError("sigma must be >= 3")
    sizes = [q**k for k in range(7)]
    n = sizes[6]
    hit = [Seen() for _ in range(7)]
    prefix = []
    pos = marks = code = 0
    last = -6
    for line in lines:
        for token in line.split():
            if pos >= n + 5:
                raise ValueError("too many symbols")
            marked = token.endswith("*")
            raw = token.removesuffix("*")
            if not raw.isascii() or not raw.isdecimal() or int(raw) >= q:
                raise ValueError(f"invalid symbol at {pos}: {token!r}")
            x = int(raw)
            if pos < 5:
                prefix.append(x)
            if pos >= n and x != prefix[pos - n]:
                raise ValueError(f"wrong copy of the prefix at {pos}")
            if marked:
                last = pos
                marks += 1

            # The suffix of length k is code modulo q**k, leading zeros included.
            code = (code * q + x) % n
            if pos >= 5:
                if last < pos - 5:
                    raise ValueError(f"unmarked 6-window ending at {pos}")
                if not hit[6].add(code):
                    raise ValueError(f"repeated 6-window ending at {pos}")
            # Count a short word only on an actual interval containing a mark.
            for k in range(pos - last + 1, min(5, pos + 1) + 1):
                hit[k].add(code % sizes[k])
            pos += 1

    if pos != n + 5:
        raise ValueError(f"length {pos}, expected {n + 5}")
    if marks != (n + 5) // 6:
        raise ValueError(f"{marks} marks, expected {(n + 5) // 6}")
    for k in range(1, 7):
        if hit[k].count != sizes[k]:
            raise ValueError(f"length {k}: hit {hit[k].count} of {sizes[k]} words")
    return q, pos, marks, [s.count for s in hit[1:]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="+", help="certificate paths or -")
    args = parser.parse_args()
    for name in args.files:
        try:
            if name == "-":
                result = verify(sys.stdin)
            else:
                with Path(name).open(encoding="ascii") as stream:
                    result = verify(stream)
        except (OSError, ValueError) as exc:
            parser.exit(1, f"{name}: FAIL  {exc}\n")
        q, length, marks, counts = result
        print(f"{name}: OK  sigma={q}  length={length}  marks={marks}  hits={counts}")


if __name__ == "__main__":
    main()
