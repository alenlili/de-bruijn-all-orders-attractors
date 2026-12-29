"""Independent checker. Run python verify.py q3.json [another.json ...].

No generator, templates, phase rule, or cyclic matching in the coverage test.
"""

import argparse
import json
from pathlib import Path


def verify(data: dict) -> tuple[int, ...]:
    q = data["sigma"]
    cut = data["cut"]
    base = data["base_cycle"]
    marks = data["marks"]
    if type(q) is not int or q < 2:
        raise ValueError("invalid alphabet size")
    n = q**4
    if len(base) != n or any(type(x) is not int or not 0 <= x < q for x in base):
        raise ValueError("invalid cycle length or symbol")
    if type(cut) is not int or not 0 <= cut < n:
        raise ValueError("invalid cut")
    if len(marks) != (n + 3) // 4:
        raise ValueError("mark count does not attain the lower bound")
    marked = bytearray(n + 3)
    for pos in marks:
        if type(pos) is not int or not 0 <= pos < n + 3 or marked[pos]:
            raise ValueError("invalid or repeated mark")
        marked[pos] = 1

    word = base[cut:] + base[:cut]
    word.extend(word[:3])
    # For each length, encode windows as fixed-width base-q integers. Track
    # the latest marked position to test intersection, including endpoints.
    counts = []
    for k in (4, 3, 2, 1):
        total = q**k
        seen = bytearray(total)
        value = 0
        last = -1
        for end, symbol in enumerate(word):
            value = (value * q + symbol) % total
            if marked[end]:
                last = end
            start = end - k + 1
            if start < 0:
                continue
            if k == 4:
                if seen[value]:
                    raise ValueError(f"repeated length-four window at {start}")
                if last < start:
                    raise ValueError(f"unmarked length-four window at {start}")
            if last >= start:
                seen[value] = 1
        count = seen.count(1)
        if count != total:
            missing = seen.index(0)
            digits = [(missing // q**j) % q for j in reversed(range(k))]
            raise ValueError(f"missing marked occurrence of {digits} at length {k}")
        counts.append(count)
    return tuple(reversed(counts))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="+", type=Path)
    args = parser.parse_args()
    for path in args.files:
        try:
            data = json.loads(path.read_text(encoding="utf-8-sig"))
            counts = verify(data)
        except (OSError, ValueError, TypeError, KeyError) as exc:
            parser.error(f"{path}: {exc}")
        print(f"{path} OK  sigma={data['sigma']}  cut={data['cut']}  "
              f"marks={len(data['marks'])}  covered(1..4)={counts}")


if __name__ == "__main__":
    main()
