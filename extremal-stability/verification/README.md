# Reproducing the binary order-eight example

[check.py](check.py) is the program in Section 9.2 of the
[paper](../paper.md) ([Chinese version](../paper.zh-CN.md)). It checks one
binary de Bruijn cycle of order eight. Its minimum circular attractor has
33 marks. Covering only the words of lengths seven and eight takes 32.

Run from the repository root with Python 3.10 or later.

```sh
python -B extremal-stability/verification/check.py
```

From the paper directory, run `python -B verification/check.py`.
The script uses only the standard library and runs offline without input
files. Keep assertions enabled. A successful run exits with status 0.

## Expected output

```text
OK
```

## Why eight grids suffice here

Positions run from 0 to 255 around the cycle. The script checks that all
256 length-eight windows are distinct. Each must contain a mark, and one
mark lies in eight such windows. With 32 marks the circular gaps must
therefore all equal eight, since each gap is at most eight and their
average is eight. This leaves exactly eight possible sets of 32 marks.
Grid `p` marks all positions congruent to `p` modulo eight.

For each word of length one through seven, the script lists all its
circular starts and checks their count. A grid misses a word if it misses
every occurrence. For grids 0 through 7 the numbers of distinct missed
words are `1, 1, 3, 5, 5, 3, 2, 3`. Grid 0 misses only `000111`, whose
starts are 17, 66, 162 and 169. Thus grid 0 covers lengths seven and
eight, and adding position 17 covers the remaining word. Every longer
occurrence contains a length-eight window.

## What the arc calculation checks

No length-seven word has two starts eight positions apart in either
direction. The script also finds the shortest circular arc that contains,
for each grid, **all starts of at least one word missed by that grid**.
The word may vary with the grid. Arc length counts positions, including
both endpoints.

For a fixed left endpoint, `need` counts positions through the last start
of a given word in forward order. The function `width` takes the minimum
over missed words for each grid, then the maximum over grids. The minimum
over all 256 left endpoints is 201.

This calculation proves the finite example in Section 9.2. It does not
classify order-eight cycles or establish the asymptotic results.
