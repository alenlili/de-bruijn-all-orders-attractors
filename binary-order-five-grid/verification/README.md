# Verifying the binary order-five counterexample

Run both commands from the repository root with Python 3.10 or later.
They use only the standard library, run offline and leave the files unchanged.

```sh
python -B binary-order-five-grid/verification/check.py
python -B binary-order-five-grid/verification/enumerate_masks.py
```

## Expected results

[check.py](check.py) prints

```text
Verified 2048 rotation classes and witnesses
bad four-letter words per cycle [(0, 16), (1, 60), (2, 102), (3, 260), (4, 482), (5, 644), (6, 382), (7, 100), (8, 2)]
```

Each pair counts the cycles with a given number of distinct four-letter
words missed at one or more cuts. The cut may depend on the word.
[enumerate_masks.py](enumerate_masks.py) prints `cycles 2048`, the same
histogram, `residual 16` and the 16 three-letter witnesses. It ends with
`Certificate reproduced`. Both commands should exit with status 0.

## Certificate

[witnesses.tsv](witnesses.tsv) is an ASCII tab-separated file with a header
and one row per rotation class, sorted by mask. Each cycle starts at its
unique `00000` window. All positions are zero-based.

| Field | Meaning |
| --- | --- |
| `mask` | Four hexadecimal digits encoding the successor rule in Section 3 of the [paper](../paper.md). |
| `cut` | Start of the unfolding, from 0 through 31. Read 32 letters and repeat the first four. |
| `word` | Missed binary word of length three or four, including leading zeros. |
| `starts` | Comma-separated list of all occurrence starts in the 36-letter unfolding, in increasing order. |

## Coverage

The checker starts with `00000` and tries both letters at every step,
excluding repeated five-letter windows. It keeps closed walks using all
32 windows, matches each walk to exactly one row and checks every listed
word by direct search, including the repeated tail. Every occurrence must
avoid the phase-zero marks `4, 9, 14, 19, 24, 29, 34`. It also recomputes
the histogram across all 32 cuts.

Independently, the generator tests all 16,384 masks with both required
bits set, keeps single cycles of length 32 and compares the regenerated
certificate with the file. The witness has length four in 2,032 classes
and length three in the remaining 16.

One failing cut at the legal phase zero per cycle disproves the requirement
that every cut succeed at every legal phase. The checks do not rule out
choosing a phase separately for each cut or using arbitrary sets of seven marks.
