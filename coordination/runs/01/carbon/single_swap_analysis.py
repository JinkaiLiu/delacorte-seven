#!/usr/bin/env python3
"""
Independent single-swap enumeration, exact scoring, and D4 x S_labels orbit classification
starting from evidence/contest-board.txt.
"""

from __future__ import annotations

from collections import Counter, defaultdict
from itertools import combinations
import json
from math import factorial, gcd, prod
from pathlib import Path


ROOT = Path(__file__).resolve().parents[4]
CONTEST_PATH = ROOT / "evidence/contest-board.txt"
RUNNER_UP_PATH = ROOT / "evidence/runner-up/57190.txt"
OUT_JSON = Path(__file__).resolve().parent / "single_swap_results.json"

# Precompute 49x49 squared Euclidean distances and 50x50 gcd table independently
DIST2 = [
    [(i // 7 - j // 7) ** 2 + (i % 7 - j % 7) ** 2 for j in range(49)]
    for i in range(49)
]
GCD = [[gcd(a, b) if a and b else 0 for b in range(50)] for a in range(50)]

# Expected 5 non-trivial label symmetry groups
EXPECTED_CLASSES = [
    [1, 29, 31, 37, 41, 43, 47],
    [5, 25],
    [7, 49],
    [9, 27],
    [16, 32],
]


def load_board(path: Path) -> list[int]:
    rows = [list(map(int, line.split())) for line in path.read_text().splitlines() if line.strip()]
    if len(rows) != 7 or any(len(r) != 7 for r in rows):
        raise ValueError(f"{path}: expected 7x7 grid")
    flat = [x for r in rows for x in r]
    if sorted(flat) != list(range(1, 50)):
        raise ValueError(f"{path}: labels must be a permutation of 1..49")
    return flat


def exact_pairwise_score(board: list[int] | tuple[int, ...]) -> int:
    """Original unordered pairwise sum_{0 <= j < i < 49} gcd(b[i], b[j]) * dist^2(i, j)."""
    total = 0
    for i in range(49):
        bi = board[i]
        g_row = GCD[bi]
        d_row = DIST2[i]
        for j in range(i):
            total += g_row[board[j]] * d_row[j]
    return total


def delta_score_formula(board: list[int], c1: int, c2: int) -> int:
    """
    Exact score difference F(swapped) - F(board) when swapping labels at cells c1 and c2.
    Let a = board[c1], b = board[c2]. The pair {c1, c2} itself keeps gcd(a, b) * dist^2(c1, c2).
    For every other cell k != c1, c2 with label m = board[k]:
      new - old = (gcd(b, m) - gcd(a, m)) * dist^2(c1, k) + (gcd(a, m) - gcd(b, m)) * dist^2(c2, k)
                = (gcd(a, m) - gcd(b, m)) * (dist^2(c2, k) - dist^2(c1, k)).
    """
    a, b = board[c1], board[c2]
    diff = 0
    for k in range(49):
        if k == c1 or k == c2:
            continue
        m = board[k]
        diff += (GCD[a][m] - GCD[b][m]) * (DIST2[c2][k] - DIST2[c1][k])
    return diff


def derive_label_classes() -> list[list[int]]:
    profiles = defaultdict(list)
    for i in range(1, 50):
        profiles[tuple(sorted(gcd(i, j) for j in range(1, 50) if j != i))].append(i)
    classes = sorted([ sorted(block) for block in profiles.values() if len(block) > 1 ])
    assert classes == sorted(EXPECTED_CLASSES), f"Unexpected classes: {classes}"
    return classes


def d4_transforms(board: list[int] | tuple[int, ...]) -> list[tuple[str, list[int]]]:
    """Return all 8 D4 geometric images of board before label sorting."""
    images = []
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
                name = f"sx={sx:+d},sy={sy:+d},T={int(transpose)}"
                images.append((name, placed))
    return images


def normalize_labels(board: list[int] | tuple[int, ...], classes: list[list[int]]) -> tuple[int, ...]:
    placed = list(board)
    pos = {n: idx for idx, n in enumerate(placed)}
    for group in classes:
        cells = sorted(pos[n] for n in group)
        for c, n in zip(cells, group):
            placed[c] = n
    return tuple(placed)


def orientations_and_stabilizer(board: list[int] | tuple[int, ...], classes: list[list[int]]):
    """
    Compute sorted distinct normalized orientations (matching research/orbit.py),
    and explicitly verify the stabilizer in G = D4 x S_labels.
    """
    base_norm = normalize_labels(board, classes)
    label_to_fiber = {}
    for idx, g in enumerate(classes):
        for n in g:
            label_to_fiber[n] = idx

    norm_set = set()
    stabilizer_elements = []
    for name, geom_board in d4_transforms(board):
        norm = normalize_labels(geom_board, classes)
        norm_set.add(norm)
        # Check directly whether there exists sigma in S_labels such that sigma(geom_board) == board:
        # Since all 49 labels are distinct, sigma is uniquely forced: geom_board[c] -> board[c].
        # This forced bijection lies in S_labels iff for all c, geom_board[c] and board[c]
        # are either equal singletons or belong to the same label-symmetry fiber.
        in_s_labels = True
        sigma_map = {}
        for c in range(49):
            u, v = geom_board[c], board[c]
            if u != v:
                if u not in label_to_fiber or label_to_fiber.get(u) != label_to_fiber.get(v):
                    in_s_labels = False
                    break
                sigma_map[u] = v
        # Cross-check: in_s_labels must be equivalent to (norm == base_norm)
        assert in_s_labels == (norm == base_norm)
        if in_s_labels:
            stabilizer_elements.append({"d4": name, "sigma_nonfixed": sigma_map})

    reps = sorted(norm_set)
    s_labels_size = prod(factorial(len(g)) for g in classes)  # 7! * 2^4 = 80,640
    full_group_size = 8 * s_labels_size  # 645,120
    stab_size = len(stabilizer_elements)
    assert 8 % stab_size == 0
    assert len(reps) * stab_size == 8
    orbit_size = full_group_size // stab_size
    assert orbit_size == len(reps) * s_labels_size
    return reps, stabilizer_elements, orbit_size


def format_grid(board: tuple[int, ...] | list[int]) -> str:
    lines = []
    for r in range(7):
        lines.append(" ".join(f"{board[7 * r + c]:2d}" for c in range(7)))
    return "\n".join(lines)


def main():
    classes = derive_label_classes()
    contest = load_board(CONTEST_PATH)
    runner_up = load_board(RUNNER_UP_PATH)

    contest_score = exact_pairwise_score(contest)
    runner_up_score = exact_pairwise_score(runner_up)
    assert contest_score == 57192, f"Expected 57192, got {contest_score}"
    assert runner_up_score == 57190, f"Expected 57190, got {runner_up_score}"

    label_pos = {n: idx for idx, n in enumerate(contest)}

    # Verify swapping (25, 3) on contest board reproduces runner-up/57190.txt
    b_25_3 = list(contest)
    p25, p3 = label_pos[25], label_pos[3]
    b_25_3[p25], b_25_3[p3] = b_25_3[p3], b_25_3[p25]
    assert b_25_3 == runner_up, "Swapping (25, 3) did not reproduce evidence/runner-up/57190.txt!"
    assert exact_pairwise_score(b_25_3) == 57190

    score_counts = Counter()
    swaps_by_score = defaultdict(list)

    for c1, c2 in combinations(range(49), 2):
        swapped = list(contest)
        swapped[c1], swapped[c2] = swapped[c2], swapped[c1]
        s_full = exact_pairwise_score(swapped)
        s_delta = contest_score + delta_score_formula(contest, c1, c2)
        assert s_full == s_delta, f"Mismatch on cells ({c1}, {c2}): {s_full} vs {s_delta}"

        a, b = contest[c1], contest[c2]
        pair_labels = (min(a, b), max(a, b))
        score_counts[s_full] += 1
        swaps_by_score[s_full].append(
            {
                "labels": pair_labels,
                "cells": (c1, c2) if a < b else (c2, c1),
                "coords": (
                    (label_pos[pair_labels[0]] // 7, label_pos[pair_labels[0]] % 7),
                    (label_pos[pair_labels[1]] // 7, label_pos[pair_labels[1]] % 7),
                ),
                "board": swapped,
            }
        )

    assert sum(score_counts.values()) == 1176

    # Analyze 57192 swaps
    swaps_57192 = sorted(x["labels"] for x in swaps_by_score[57192])

    # Analyze 57190 orbits
    orbits_57190 = {}
    for entry in swaps_by_score[57190]:
        reps, stab, orbit_size = orientations_and_stabilizer(entry["board"], classes)
        canon = reps[0]
        # Verify canonical representative also scores 57190
        assert exact_pairwise_score(canon) == 57190
        if canon not in orbits_57190:
            orbits_57190[canon] = {
                "canonical_1line": " ".join(map(str, canon)),
                "canonical_tuple": list(canon),
                "canonical_grid": format_grid(canon),
                "num_normalized_orientations": len(reps),
                "all_normalized_orientations": [" ".join(map(str, r)) for r in reps],
                "stabilizer_size": len(stab),
                "stabilizer_elements": stab,
                "labeled_orbit_size": orbit_size,
                "generating_swaps": [],
            }
        orbits_57190[canon]["generating_swaps"].append(
            {
                "labels": list(entry["labels"]),
                "cells_rowmajor": list(entry["cells"]),
                "coords_0based": [list(c) for c in entry["coords"]],
            }
        )

    # Sort orbits deterministically by canonical tuple
    sorted_orbits = []
    for idx, canon in enumerate(sorted(orbits_57190.keys()), start=1):
        info = orbits_57190[canon]
        info["orbit_id"] = f"O{idx}"
        info["generating_swaps"].sort(key=lambda x: x["labels"])
        sorted_orbits.append(info)

    # Also check which orbit runner-up/57190.txt belongs to
    ru_reps, _, _ = orientations_and_stabilizer(runner_up, classes)
    ru_canon_str = " ".join(map(str, ru_reps[0]))

    top_scores = sorted(score_counts.items(), key=lambda kv: -kv[0])[:25]

    summary = {
        "contest_score": contest_score,
        "runner_up_57190_score": runner_up_score,
        "runner_up_canonical_1line": ru_canon_str,
        "total_swaps": sum(score_counts.values()),
        "count_57192": score_counts[57192],
        "count_57191": score_counts[57191],
        "count_57190": score_counts[57190],
        "swaps_57192": [list(p) for p in swaps_57192],
        "top_25_score_frequencies": [[s, c] for s, c in top_scores],
        "full_score_distribution_desc": [[s, c] for s, c in sorted(score_counts.items(), key=lambda kv: -kv[0])],
        "num_57190_orbits": len(sorted_orbits),
        "orbits_57190": sorted_orbits,
    }
    OUT_JSON.write_text(json.dumps(summary, indent=2))

    print(f"Contest board score: {contest_score}")
    print(f"Swapping (25, 3) matches evidence/runner-up/57190.txt, score: {runner_up_score}")
    print(f"Total single swaps checked: {sum(score_counts.values())}")
    print(f"Count at 57,192: {score_counts[57192]}")
    print(f"Count at 57,191: {score_counts[57191]}")
    print(f"Count at 57,190: {score_counts[57190]}")
    print("\nTop 20 distinct scores across all 1,176 swaps:")
    for s, c in top_scores[:20]:
        sw_preview = [x["labels"] for x in sorted(swaps_by_score[s], key=lambda z: z["labels"])[:8]]
        more = "..." if c > 8 else ""
        print(f"  score {s} (loss {57192 - s:+d} vs opt): {c:3d} swaps  e.g. {sw_preview}{more}")

    print(f"\nDistinct 57,190 orbits from single swaps: {len(sorted_orbits)}")
    for info in sorted_orbits:
        print(f"\n=== Orbit {info['orbit_id']} ===")
        print(f"Generating swaps ({len(info['generating_swaps'])}): {[tuple(x['labels']) for x in info['generating_swaps']]}")
        print(f"Normalized orientations: {info['num_normalized_orientations']} | Stabilizer size: {info['stabilizer_size']} | Labeled orbit size: {info['labeled_orbit_size']}")
        print(f"Canonical 1-line: {info['canonical_1line']}")
        print("Canonical 7x7 grid:")
        print(info["canonical_grid"])


if __name__ == "__main__":
    main()
