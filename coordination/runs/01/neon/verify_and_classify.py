"""Independent re-scoring, orbit normalization, and stabilizer analysis for census outputs."""

import json
from math import factorial, prod
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "research"))

from orbit import classes, contest, orientations  # noqa: E402
from score import score  # noqa: E402

LABEL_GROUP_SIZE = prod(factorial(len(g)) for g in classes)  # 7! * 2^4 = 80640


def format_board_7x7(b):
    lines = []
    for r in range(7):
        lines.append(" ".join(f"{b[7 * r + c]:2d}" for c in range(7)))
    return "\n".join(lines)


def main():
    if len(sys.argv) < 2:
        print("usage: verify_and_classify.py boards.txt [--json out.json]")
        sys.exit(1)

    boards_path = Path(sys.argv[1])
    json_out = None
    if len(sys.argv) >= 4 and sys.argv[2] == "--json":
        json_out = Path(sys.argv[3])

    opt_reps = set(orientations(contest))
    opt_canon = min(opt_reps)

    raw_lines = [ln.strip() for ln in boards_path.read_text().splitlines() if ln.strip()]
    total_leaves = len(raw_lines)

    opt_leaves = []
    sub_orbits = {}  # canon -> dict
    other_scores = []

    for idx, line in enumerate(raw_lines, 1):
        parts = list(map(int, line.split()))
        if len(parts) != 50:
            raise ValueError(f"Line {idx}: expected 50 ints, got {len(parts)}")
        reported_score, board = parts[0], parts[1:]
        rows = [board[i : i + 7] for i in range(0, 49, 7)]
        true_score = score(rows)
        if true_score != reported_score:
            raise ValueError(
                f"Line {idx}: reported score {reported_score} != recomputed {true_score}"
            )
        if true_score == 57192:
            if tuple(board) not in opt_reps:
                raise ValueError(f"Line {idx}: 57192 board outside optimal orbit!")
            opt_leaves.append(tuple(board))
        elif true_score == 57190:
            reps = orientations(board)
            canon = reps[0]
            if canon not in sub_orbits:
                n_orient = len(reps)
                assert 8 % n_orient == 0
                stab = 8 // n_orient
                sub_orbits[canon] = {
                    "canonical_rep": list(canon),
                    "normalized_orientations": n_orient,
                    "d4_stabilizer_size": stab,
                    "labeled_board_count": n_orient * LABEL_GROUP_SIZE,
                    "census_leaf_count": 0,
                    "sample_leaf": board,
                }
            sub_orbits[canon]["census_leaf_count"] += 1
        else:
            other_scores.append((idx, true_score, board))

    print(f"Input file: {boards_path}")
    print(f"Total leaves verified with research/score.py: {total_leaves}")
    print(f"  Score 57,192 leaves: {len(opt_leaves)} (unique: {len(set(opt_leaves))}, all in optimal orbit)")
    print(f"  Score 57,190 leaves: {sum(v['census_leaf_count'] for v in sub_orbits.values())}")
    print(f"  Other scores: {len(other_scores)}")
    if other_scores:
        for idx, s, _ in other_scores[:10]:
            print(f"    Line {idx}: score {s}")

    sorted_orbits = sorted(sub_orbits.items(), key=lambda kv: kv[0])
    total_labeled_57190 = sum(v["labeled_board_count"] for _, v in sorted_orbits)
    print(f"\nDistinct 57,190 orbits: {len(sorted_orbits)}")
    print(f"Total labeled 57,190 boards across these orbits: {total_labeled_57190:,}")

    # Verify canonical representatives themselves re-score to 57190
    summary = {
        "input_file": str(boards_path),
        "total_leaves": total_leaves,
        "score_57192_leaves": len(opt_leaves),
        "score_57192_unique_leaves": len(set(opt_leaves)),
        "score_57192_canonical": list(opt_canon),
        "score_57190_leaves": sum(v["census_leaf_count"] for _, v in sorted_orbits),
        "score_57190_orbit_count": len(sorted_orbits),
        "score_57190_total_labeled_boards": total_labeled_57190,
        "other_score_count": len(other_scores),
        "orbits_57190": [],
    }

    for oi, (canon, info) in enumerate(sorted_orbits, 1):
        c_rows = [canon[i : i + 7] for i in range(0, 49, 7)]
        assert score(c_rows) == 57190
        print(
            f"  Orbit #{oi:02d}: orientations={info['normalized_orientations']}, "
            f"stab={info['d4_stabilizer_size']}, "
            f"labeled={info['labeled_board_count']:,}, "
            f"census_leaves={info['census_leaf_count']}"
        )
        entry = {"orbit_index": oi, **info}
        summary["orbits_57190"].append(entry)

    if json_out:
        json_out.write_text(json.dumps(summary, indent=2) + "\n")
        print(f"\nWrote JSON summary to {json_out}")


if __name__ == "__main__":
    main()
