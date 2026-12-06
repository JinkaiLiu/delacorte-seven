"""Score a whitespace-separated seven-by-seven board from its unordered cell pairs."""

from itertools import combinations
from math import gcd
from pathlib import Path
import sys


def score(rows):
    if len(rows) != 7 or any(len(row) != 7 for row in rows):
        raise ValueError("expected seven rows of seven labels")
    entries = [
        (label, x, y) for x, row in enumerate(rows) for y, label in enumerate(row)
    ]
    if sorted(label for label, _, _ in entries) != list(range(1, 50)):
        raise ValueError("labels must form a permutation of 1 through 49")
    return sum(
        gcd(a, b) * ((x - u) ** 2 + (y - v) ** 2)
        for (a, x, y), (b, u, v) in combinations(entries, 2)
    )


if __name__ == "__main__":
    rows = [
        list(map(int, row.split()))
        for row in Path(sys.argv[1]).read_text().splitlines()
    ]
    print(score(rows))
