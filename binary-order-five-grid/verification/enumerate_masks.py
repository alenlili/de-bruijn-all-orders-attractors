"""Generate one phase-zero obstruction per binary order-five rotation class."""

from collections import Counter
from pathlib import Path


def orbit(mask):
    x = 0
    states = []
    for _ in range(32):
        states.append(x)
        v = x % 16
        x = 2 * v + ((x // 16) ^ ((mask >> v) & 1))
    if x == 0 and len(set(states)) == 32:
        return states
    return []


def obstructions(states, length):
    """Yield the first failing cut for each word for which one exists."""
    allowed = {5 * j + r for j in range(1, 7) for r in range(5 - length)}
    for word in range(1 << length):
        positions = [i for i, x in enumerate(states) if x >> (5 - length) == word]
        for s in range(32):
            starts = sorted((i - s) % 32 for i in positions)
            if set(starts) <= allowed:
                yield s, format(word, f"0{length}b"), starts
                break


def enumerate_masks():
    histogram = Counter()
    lines = ["mask\tcut\tword\tstarts"]
    residual = []
    for mask in range(0x8001, 0x10000, 2):
        states = orbit(mask)
        if not states:
            continue
        bad4 = list(obstructions(states, 4))
        histogram[len(bad4)] += 1
        candidates = bad4 or list(obstructions(states, 3))
        if not candidates:
            raise ValueError(f"No obstruction for mask {mask:04X}")
        s, word, starts = candidates[0]
        row = f"{mask:04X}\t{s}\t{word}\t" + ",".join(map(str, starts))
        lines.append(row)
        if not bad4:
            residual.append(row)
    print("cycles", len(lines) - 1)
    print("bad four-letter words per cycle", sorted(histogram.items()))
    print("residual", len(residual))
    print(*residual, sep="\n")
    return ("\n".join(lines) + "\n").encode("ascii")


if __name__ == "__main__":
    import sys

    data = enumerate_masks()
    target = Path(__file__).with_name("witnesses.tsv")
    if sys.argv[1:] == ["--create"]:
        with target.open("xb") as f:
            f.write(data)
    elif sys.argv[1:]:
        raise SystemExit("Usage: python enumerate_masks.py [--create]")
    elif target.read_text(encoding="ascii") != data.decode("ascii"):
        raise ValueError("Stored certificate differs from generated rows")
    else:
        print("Certificate reproduced")
