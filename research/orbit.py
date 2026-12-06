"""Determine the label symmetries and enumerate a board's normalized orientations."""

from collections import defaultdict
from math import factorial, gcd, prod
from pathlib import Path
from score import score

root = Path(__file__).resolve().parents[1]
contest = [int(n) for n in (root / "evidence/contest-board.txt").read_text().split()]
profiles = defaultdict(list)
for i in range(1, 50):
    profiles[tuple(sorted(gcd(i, j) for j in range(1, 50) if i != j))].append(i)
classes = [block for block in profiles.values() if len(block) > 1]
for block in classes:
    for i in block:
        for j in block:
            assert all(gcd(i, k) == gcd(j, k) for k in range(1, 50) if k not in (i, j))


def orientations(board):
    out = set()
    for sx in (-1, 1):
        for sy in (-1, 1):
            for transpose in (False, True):
                placed = [0] * 49
                for cell, n in enumerate(board):
                    x, y = divmod(cell, 7)
                    u, v = sx * (x - 3) + 3, sy * (y - 3) + 3
                    if transpose:
                        u, v = v, u
                    placed[7 * u + v] = n
                for group in classes:
                    cells = sorted(placed.index(n) for n in group)
                    for c, n in zip(cells, group):
                        placed[c] = n
                out.add(tuple(placed))
    return sorted(out)


if __name__ == "__main__":
    reps = orientations(contest)
    print("gcd classes", classes)
    print(
        "normalized orientations",
        len(reps),
        "labeled orbit size",
        len(reps) * prod(factorial(len(g)) for g in classes),
    )
    boards = (root / "evidence/census/boards.txt").read_text().splitlines()
    for line in boards:
        s, *b = map(int, line.split())
        assert score([b[i : i + 7] for i in range(0, 49, 7)]) == s == 57192
        assert tuple(b) in reps
    assert len(set(boards)) == 2
    print("Both census leaves belong to the archived board's orbit.")
