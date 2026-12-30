# Reproducing the finite part of the zero-gap criterion

[boundary.py](boundary.py) reproduces the two enumerations in Section 8 of
the [paper](../paper.md) ([Chinese version](../paper.zh-CN.md)). They supply
the finite cases of the zero-gap criterion in (2a).

Run from the repository root with Python 3.10 or later.

```sh
python -B factor-profile-separation/verification/boundary.py
```

From the paper directory, run `python -B verification/boundary.py`.
The script uses only the standard library and runs offline without input
files. Keep assertions enabled. A successful run exits with status 0 and
prints the following tables.

## Expected output

```text
n  canonical_words  gamma_equals_alphabet_size
1 1 1
2 2 2
3 5 5
4 15 15
5 52 52
k  distinct_ordered_pairs  same_curve  gap_0  gap_1  larger_gap
1 11 11 11 0 0
2 21 21 21 0 0
3 40 40 40 0 0
4 60 60 60 0 0
5 94 94 90 4 0
6 118 118 118 0 0
```

## What the tables count

For lengths 1 through 5, the first table counts words up to renaming the
letters. In all 75 classes the minimum string attractor size equals the
number of letters that actually occur.

For each `k` from 1 through 6, the second table counts ordered pairs of
distinct words of length `2k+1` up to a simultaneous renaming of the letters.
The pairs agree on the occurrence count of each nonempty word of length at
most `k`, including overlapping occurrences. The `same_curve` column counts those
pairs that also agree on the number of distinct factors at every length.
The last three columns partition these pairs by the absolute difference
between their minimum attractor sizes. Only `k=5` has a positive gap, with
four ordered pairs of gap one.

## Why the enumeration is exhaustive

Letters are numbered in order of first appearance, reading the first word
of a pair before the second. Each new position can use any existing letter
or the next unused number. This covers every alphabet up to renaming.
Restricting the available alphabet to a fixed size can only remove classes.

At `k=1`, the script pairs each canonical three-letter word with all its
distinct rearrangements other than itself. For larger `k`, equality of the
short-word counts forces equal prefixes and equal suffixes of length
`k-1`. Removing both ends of each word therefore preserves equality of
counts through length `k-1`. At each length the two removed occurrences
count separately even when their contents coincide. The shorter words
remain distinct.

To reverse this step, the script prepends the same letter to both words
and appends the same letter to both. It tries all existing letters and
allows a new letter at each end. The ends may share a new letter or use
two different new letters. It rechecks all counts through length `k` and
deduplicates the resulting pairs. The factor complexity test applies only
when reporting a row. Every pair with matching short-word counts remains
available for the next step.

For each distinct nonempty factor of a linear word, the script takes the
union of the positions covered by all its occurrences. A set of marks is a
string attractor exactly when it intersects every such union. Trying sets
in increasing order of size gives the exact minimum for each word.

The computation concerns the two finite ranges above. Sections 2 and 3
supply the remaining cases of (2a), including binary witnesses satisfying
the stronger condition (1) on repeated factors. The script does not test
that extra condition or compute the general asymptotic bounds.
