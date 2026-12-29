"""Reproduce the research examples offline, sequentially. No file writes."""
from hashlib import shake_256
import json
from pathlib import Path

import audit
import circles
import packing
import structure
import tours

HERE = Path(__file__).resolve().parent
need = audit.require


def example(word, q, k, expected):
    c = list(map(int, word))
    audit.cycle(c, q, k)
    n, b, slack = structure.parameters(q, k)
    direct, phases, exceptions = audit.literals(word, q, k, check_extra=True)
    need(direct == structure.census(c, q, k) == expected, "cut counts")
    mask = structure.good_cuts(c, k, (0,)*b)
    for e in range(slack+1):
        shifted = ((mask << e) | (mask >> (n-e))) & ((1 << n)-1)
        need(shifted == structure.good_cuts(c, k, (e,)*b), "phase translation")
        need(shifted == phases[e], "phase masks")
    # Check the entire family at circular optimum, including nonsharp examples.
    size = b if direct[2] else b+1
    if size > b:
        need(not list(circles.circular_solutions(c, q, k, b)), "unexpected b-cover")
    covered = set()
    lifted = [set() for _ in range(n)]
    count = 0
    for points in circles.circular_solutions(c, q, k, size):
        count += 1
        cuts = circles.compatible(points, n, k)
        if size == b:
            need(len(cuts) == b+slack, "number of lifts")
        for s in cuts:
            lifted[s].update(circles.lifts(points, n, k, s))
        covered |= cuts
    pool = list(audit.window_covers(n, k, size))
    for s in range(n):
        t = word[s:]+word[:s]
        linear = {ps for ps in pool if not audit.uncovered(t+t[:k-1], ps)}
        need(linear == lifted[s], "circular and direct linear sets differ")
    mass = sum(map(len, lifted))
    need(mass == ((k+1)*size-n)*count, "total number of lifts")
    need(count and len(covered) == (direct[2] if size == b else n), "seam union")
    if size == b:
        failed = {s for s, _, witness in exceptions if len(witness) > b}
        need(covered == set(range(n))-failed, "sharp cuts differ")
    if expected == [16, 31, 32]:
        need(exceptions == [(17, [['1001'], ['100', '0100'], ['10', '1010'], ['1101']],
                             (2, 6, 11, 16, 21, 26, 31))], "separation certificate")
    return dict(word=word, q=q, k=k, counts=direct, phase_totals=[x.bit_count() for x in phases],
                total_lifts=mass, circular_min=size, circular_minimizers=count, seam_union=len(covered))


def core_case(q, k):
    c, details = tours.layered(q, k)
    digest = audit.cycle(c, q, k)
    audit.core(c, q, k)
    if q**k <= 125:
        n, b, slack = structure.parameters(q, k)
        word = ''.join(map(str, c))
        # Direct slicing of all lengths on every phase and cut, without pruning.
        for s in range(n):
            t = word[s:]+word[:s]
            for e in range(slack+1):
                ps = [i*k-e-1 for i in range(1, b+1)]
                need(not audit.uncovered(t+t[:k-1], ps), "direct core test")
    return dict(q=q, k=k, sha256=digest, **details)


def obstruction(q, k, walks):
    c, spans = tours.with_insertions(q, k, walks)
    digest = audit.cycle(c, q, k)
    minimum = audit.protected(c, q, k, spans)
    lower = structure.forced(q, k, len(spans))
    upper, h = structure.upper(q, k)
    need(0 < lower <= upper, "inconsistent bounds")
    result = dict(q=q, k=k, sha256=digest, segments=len(spans),
                  min_protected=minimum, lower=lower, upper=upper, upper_h=h)
    if q == 2:
        result["spans"] = [list(span) for span in spans]
    return result


def tagged():
    q, k = 2, 64
    H, h, d, _ = structure.tag_parameters(q, k)
    stream = iter(shake_256(b"spines-v1").digest(2*k*(k-2)))
    fam = [[tuple(next(stream) % 2 for _ in range(k-2)) for _ in range(k)]
           for _ in range(2)]
    roots = k-2-d//2
    walks = [packing.spine_tour(q, words, roots) for words in fam]
    stats = packing.dictionary(q, fam, h)
    need(stats == audit.source_check(q, fam, h, walks), "dictionary checks differ")
    need(stats[0] == 2*H and stats[2] == 6*k, "dictionary totals")
    for walk in walks:
        base = tuple(walk[:k-1])
        need(sum(tuple(w[i:i+k-1]) == base for w in (a+a[:k-2] for a in walks)
                 for i in range(len(w)-k+2)) == 1, "saturated base")
    P, run, length, g = structure.tag_parameters(2, 175)
    need(g > 0 and 2**(run-3) >= 4*P and length == 175-run-1, "union bound")
    return dict(q=q, k=k, h=h, d=d, edges=stats[0], fragments=stats[1], gap_tags=stats[2],
                k175_guaranteed_segments=g, k175_lower=structure.forced(2, 175, g))


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise ValueError("corrupt input accepted")


def results():
    cases = [
        example("0000100110101111", 2, 4, [16, 16, 16]),
        example("0000100111101011", 2, 4, [12, 12, 12]),
        example("00000100011001010011111010110111", 2, 5, [16, 32, 32]),
        example("00000100011001010011101011011111", 2, 5, [16, 31, 32]),
        example("000222021221012010011121102", 3, 3, [0, 0, 0]),
    ]
    layers = [core_case(q, k) for q, k in [(5, 3), (7, 4), (7, 5), (10, 6)]]
    families = json.loads((HERE/"binary16.json").read_text(encoding='utf-8'))
    walks = [packing.spine_tour(2, [tuple(map(int, w)) for w in ws], 6)
             for ws in families]
    packs = [obstruction(2, 16, walks)]
    for q, k, r, b in [(12, 3, 1, 7), (12, 4, 1, 6), (17, 3, 2, 8)]:
        packs.append(obstruction(q, k, list(packing.separated(q, k, r, b))))
    reject(audit.cycle, [0]*16, 2, 4)
    reject(audit.protected, list(map(int, cases[0]['word'])), 2, 4, [(0, 6)])
    reject(tours.with_insertions, 2, 16, [walks[0]]*2)
    reject(packing.dictionary, 2, [[(0,)*14]*16], 5)
    reject(structure.good_cuts, tuple(cases[2]['word']), 5, [1, 0, 0, 0, 0, 0, 0])
    return dict(small=cases, layers=layers, packing=packs, local=tagged())


if __name__ == "__main__":
    actual = results()
    expected = json.loads((HERE/"evidence.json").read_text(encoding='utf-8'))
    need(actual == expected, "results differ from evidence.json")
    print("PASS   5 literal / circular comparisons, 4 layered cycles, 4 packings")
    print("PASS   binary k=64 local dictionary, k=175 integer bound, rejection tests")
