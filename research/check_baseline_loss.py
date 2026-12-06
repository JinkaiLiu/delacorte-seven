"""Measure the 62 points left by the Gist certificate on the archived board."""

from math import gcd
from orbit import contest

position = {n: (i // 7 - 3, i % 7 - 3) for i, n in enumerate(contest)}
radius = {n: x * x + y * y for n, (x, y) in position.items()}
prices = dict(
    zip(sorted(set(radius.values())), [0, 0, 0, 64, 106, 280, 348, 422, 739, 1481])
)
phi = {d: sum(gcd(i, d) == 1 for i in range(1, d + 1)) for d in range(2, 25)}
debit = {}
for n in contest:
    weight = sum(phi[d] * (49 // d) for d in phi if n % d == 0)
    maximum = max(weight * r - price for r, price in prices.items())
    debit[n] = maximum - weight * radius[n] + prices[radius[n]]
moment = {
    d: phi[d] * sum(sum(position[i][k] for i in range(d, 50, d)) ** 2 for k in (0, 1))
    for d in phi
}
blocks = [
    ([13, 26, 39], [13], 6),
    ([16, 32, 48], [16], 16),
    ([17, 34], [17], 10),
    ([19, 38], [19], 12),
    ([23, 46], [23], 22),
    ([14, 28, 21, 42], [14, 21], 54),
    ([11, 33, 22, 44], [11, 22], 10),
    ([10, 15, 20, 30, 40, 45], [10, 15, 20], 20),
    ([12, 36, 18], [12, 18, 24], 10),
]
unused_labels = set(debit)
unused_divisors = set(moment)
extra = 0
for labels, divisors, floor in blocks:
    assert set(labels) <= unused_labels and set(divisors) <= unused_divisors
    unused_labels.difference_update(labels)
    unused_divisors.difference_update(divisors)
    gap = sum(debit[i] for i in labels) + sum(moment[d] for d in divisors) - floor
    extra += gap
    print(divisors, "cost above floor", gap)
remaining = [
    sum(debit[n] for n in unused_labels),
    sum(moment[d] for d in unused_divisors),
]
assert extra + sum(remaining) == 62
print("unassigned label debits", remaining[0], "uncharged moments", remaining[1])
