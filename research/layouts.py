"""Generate all locally affordable placements, including the score threshold itself."""

import itertools
from math import gcd
import sys
import numpy as np

threshold = int(sys.argv[1])
# Group partition and radial prices of Abomination81, revision a39e509.
groups = [
    (16, 32, 24, 48),
    (18, 36),
    (20, 40),
    (14, 28, 21, 42),
    (11, 33, 22, 44),
    (13, 26, 39),
    (15, 30, 45),
    (17, 34),
    (19, 38),
    (23, 46),
    (5, 25),
    (7, 49),
    (9, 27),
    (1, 29, 31, 37, 41, 43, 47),
]
used = set(itertools.chain.from_iterable(groups))
groups.extend((v,) for v in range(1, 50) if v not in used)
pos = np.array(list(itertools.product(range(-3, 4), repeat=2)), dtype=np.int32)
rad = (pos**2).sum(axis=1)
price = np.array(
    [
        dict(
            zip(
                (0, 1, 2, 4, 5, 8, 9, 10, 13, 18),
                (0, 49, 98, 266, 357, 680, 801, 926, 1397, 2358),
            )
        )[v]
        for v in rad
    ]
)
phi = {d: sum(gcd(i, d) == 1 for i in range(1, d + 1)) for d in range(1, 25)}
weight = {n: sum(phi[d] * (49 // d) for d in phi if n % d == 0) for n in range(1, 50)}


# The original singleton maxima can be added when joining identical singleton rows.
# The seven neutral labels can all occupy zero-loss cells.
def options(g):
    if len(g) == 7:
        loss = price - 49 * rad
        assert min(loss) == 0 and (loss == 0).sum() >= 7
        eligible = np.flatnonzero(loss <= budget)
        for c in itertools.combinations(eligible, 7):
            v = int(sum(loss[list(c)]))
            if v <= budget:
                yield v, c
        return
    tails = np.array(
        list(itertools.permutations(range(49), len(g) - 1)), dtype=np.int32
    )
    ds = [d for d in range(2, 25) if set(range(d, 50, d)) <= set(g)]

    def batches():
        for i in range(49):
            t = tails[np.all(tails != i, axis=1)]
            a = np.column_stack((np.full(len(t), i, dtype=np.int32), t))
            val = sum(
                weight[n] * rad[a[:, j]] - price[a[:, j]] for j, n in enumerate(g)
            )
            for d in ds:
                moment = sum(pos[a[:, j]] for j, n in enumerate(g) if n % d == 0)
                val -= phi[d] * (moment**2).sum(axis=1)
            yield a, val

    global total
    maximum = max(int(v.max()) for _, v in batches())
    total += maximum
    for a, v in batches():
        keep = maximum - v <= budget
        if g[0] in (5, 7, 9, 16):
            keep &= a[:, 0] < a[:, 1]
        if 48 in g:
            # One representative per D4 orbit after the 16/32 labels are sorted.
            for c in np.flatnonzero(keep):
                t = tuple(a[c])
                if t != canonical_anchor(t):
                    keep[c] = False
        for c in np.flatnonzero(keep):
            yield int(maximum - v[c]), a[c]


def canonical_anchor(t):
    variants = []
    for s in range(8):

        def transform(c):
            x, y = divmod(int(c), 7)
            if s & 1:
                x = 6 - x
            if s & 2:
                y = 6 - y
            if s & 4:
                x, y = y, x
            return 7 * x + y

        a, b, c, d = map(transform, t)
        variants.append((min(a, b), max(a, b), c, d))
    return min(variants)


# Merged singleton groups have compatible maximizing cells for each member.
# The end check recomputes the constant, so a change cannot silently invalidate the cutoff.
budget = 57262 - threshold
total = int(price.sum())
for g in groups:
    print("group", *g)
    for v, c in options(g):
        print(v, *c)
assert total == 57262, total
