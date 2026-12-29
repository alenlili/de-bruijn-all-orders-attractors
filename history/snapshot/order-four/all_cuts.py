"""Check every rotation directly on a small example. Python 3.10+."""
import json
import sys
from pathlib import Path

from verify import verify


def check(path):
    data = json.loads(path.read_text(encoding="utf-8-sig"))
    verify(data)
    n = len(data["base_cycle"])
    if data["marks"] != list(range(3, n + 3, 4)):
        raise ValueError(f"{path}: expected the fixed marking rule")
    for cut in range(n):
        try:
            verify(dict(data, cut=cut))
        except ValueError as exc:
            raise ValueError(f"{path}: cut {cut}: {exc}") from exc
    print(f"{path}: all {n} cuts passed")


if __name__ == "__main__":
    for name in sys.argv[1:] or ["q3.json", "q4.json", "q5.json"]:
        check(Path(name))
