"""Rebuild the orbit-exclusion models and check every leaf with VeriPB.

Use --solve to create traces; default mode verifies the stored traces alone.
The partition choices set branch granularity only. All children are regenerated.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile
from orbit import contest, orientations, root

source = root / "sources/side-7/source"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--veripb", required=True)
parser.add_argument("--solve", metavar="ROUNDINGSAT")
parser.add_argument("--jobs", type=int, default=1)
parser.add_argument(
    "--odd", action="store_true", help="exclude odd scores at or above 57191"
)
args = parser.parse_args()
threshold = 57191 if args.odd else 57192
budget = 57262 - threshold
out = root / "evidence" / ("odd-certificate" if args.odd else "orbit-certificate")


def digest(path):
    h = sha256()
    with path.open("rb") as f:
        for b in iter(lambda: f.read(1024 * 1024), b""):
            h.update(b)
    return h.hexdigest()


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(old)
    return text.replace(old, new)


# Each normalized orientation is identified by its 42 nonneutral locations.
# At most 41 of the 42 location indicators may agree with a forbidden board.
block_code = """
for board in json.loads((base/'orientations.json').read_text()):
    positions=[(label,cell) for cell,label in enumerate(board) if label not in neutral]
    assert len(positions)==42
    if all(ip in z for ip in positions):
        add([(-1,z[ip]) for ip in positions],'>=',-41)
"""
names = ("case_pb.py", "case_pb4.py", "case_pb5.py")


def prepare(temp):
    (temp / "orientations.json").write_text(json.dumps(orientations(contest)))
    cpp = replace_once(
        (source / "generate_layouts.cpp").read_text(), "<= 69", f"<= {budget}"
    )
    (temp / "generate.cpp").write_text(cpp)
    exe = temp / "generator"
    sp.run(["c++", "-O3", "-std=c++17", temp / "generate.cpp", "-o", exe], check=True)
    with (temp / "layouts.txt").open("wb") as f:
        sp.run([exe], stdout=f, check=True)
    for name in (*names, "case_pb3.py"):
        code = replace_once(
            (source / name).read_text(), "budget <= 69", f"budget <= {budget}"
        )
        key = "outfile.write_text(f'* #variable="
        restriction = block_code
        if args.odd:
            # F mod 2 counts even labels on odd-colored cells, modulo two.
            # Exactly one of the two coordinates of S_2 is odd.
            code = replace_once(
                code,
                "variables=0;constraints=[]",
                "parity_axes=[]\nvariables=0;constraints=[]",
            )
            marker = "        one([v for _,v in choices])"
            code = replace_once(
                code,
                marker,
                marker
                + "\n        if d==2: parity_axes.append([v for r,v in choices if r%2])",
            )
            restriction = (
                "assert len(parity_axes)==2\none(parity_axes[0]+parity_axes[1])"
            )
        (temp / name).write_text(replace_once(code, key, restriction + "\n" + key))

    # At difficult tertiary prefixes enumerate the remaining 14/21 group.
    # Restrict its layouts before any merging. The original moment offsets stay intact.
    extra = """
fourth = next(j for j, (_,labels,_) in enumerate(groups) if 14 in labels)
others = [opts for j,(_,_,opts) in enumerate(groups) if j!=fourth]
cap = budget - sum(min((loss for loss,_ in opts),default=budget+1) for opts in others)
options4 = sorted((loss,cells) for loss,cells in groups[fourth][2] if loss<=cap)
index4 = int(sys.argv[6])
if index4<0:
    print(json.dumps(options4))
    sys.exit(0)
choice = options4[index4]
blocked = set(choice[1])
for j,(_,labels,opts) in enumerate(groups):
    opts[:] = [choice] if j==fourth else [(l,c) for l,c in opts if blocked.isdisjoint(c)]
"""
    fourth_code = (temp / "case_pb5.py").read_text()
    (temp / "case_fourth.py").write_text(
        replace_once(fourth_code, "def impossible():", extra + "\ndef impossible():")
    )


def generate(temp, name, model, branch):
    output = sp.check_output(
        [sys.executable, "-B", temp / name, str(threshold), model, *map(str, branch)]
    )
    if isinstance(model, Path) and " = 1 ;" in model.read_text().splitlines():
        # No possible occupant for a mandatory cell or no choice for a mandatory group.
        # The empty sum equals zero; emit a portable contradictory instance.
        model.write_text(
            "* #variable= 1 #constraint= 2 #equal= 0 intsize= 32\n"
            "+1 x1 >= 1 ;\n-1 x1 >= 0 ;\n"
        )
    return output


def leaves(temp, branch=()):
    generators = (*names, "case_fourth.py")
    split = {
        (0,),
        (1,),
        (2,),
        (3,),
        (4,),
        (5,),
        (1, 0),
        (2, 2),
        (1, 0, 0),
    }
    if args.odd:
        split.add((0, 2))
    if not branch or branch in split:
        options = json.loads(
            generate(temp, generators[len(branch)], "/dev/null", (*branch, -1))
        )
        for i in range(len(options)):
            yield from leaves(temp, (*branch, i))
    else:
        # Primary-only leaves use a strengthened generator that merges divisors 8 and 12.
        yield (
            branch,
            ("case_pb3.py" if len(branch) == 1 else generators[len(branch) - 1]),
        )


def verify_leaf(temp, item, prior):
    branch, name = item
    key = "-".join(map(str, branch))
    with tempfile.TemporaryDirectory(dir=temp) as td:
        folder = Path(td)
        model, trace = folder / "problem.opb", folder / "proof.pbp"
        generate(temp, name, model, branch)
        mh = digest(model)
        checkpoint = out / (key + ".json")
        if args.solve and checkpoint.exists():
            rec = json.loads(checkpoint.read_text())
            if rec["model"] == mh:
                prior = {key: rec}
        if args.solve and key not in prior:
            res = sp.run(
                [args.solve, "--verbosity=0", "--proof-log=" + str(trace), model],
                capture_output=True,
                text=True,
            )
            if res.returncode not in (0, 20) or "s UNSATISFIABLE" not in res.stdout:
                raise RuntimeError(
                    (branch, res.returncode, res.stdout[-600:], res.stderr[-600:])
                )
            ph = digest(trace)
        else:
            rec = prior[key]
            if mh != rec["model"]:
                raise ValueError(("model digest mismatch", branch))
            ph = rec["proof"]
            with trace.open("wb") as f:
                sp.run(["zstd", "-dq", "-c", out / (ph + ".zst")], stdout=f, check=True)
            if digest(trace) != ph:
                raise ValueError(("proof digest mismatch", branch))
        checked = sp.run(
            [args.veripb, model, trace], stdout=sp.PIPE, stderr=sp.STDOUT, text=True
        )
        if (
            checked.returncode
            or "s VERIFIED UNSATISFIABLE" not in checked.stdout.splitlines()
        ):
            raise ValueError((branch, checked.returncode, checked.stdout[-2400:]))
        if args.solve and not (out / (ph + ".zst")).exists():
            compressed = folder / "compressed.zst"
            sp.run(["zstd", "-q", "-3", trace, "-o", compressed], check=True)
            shutil.copyfile(compressed, out / (ph + ".zst." + key))
            (out / (ph + ".zst." + key)).replace(out / (ph + ".zst"))
        record = {"model": mh, "proof": ph}
        if args.solve:
            checkpoint.write_text(json.dumps(record))
        return key, record


if __name__ == "__main__":
    manifest = out / "manifest.json"
    if args.solve:
        out.mkdir(parents=True, exist_ok=True)
    prior = {} if args.solve else json.loads(manifest.read_text())
    with tempfile.TemporaryDirectory() as td:
        temp = Path(td)
        prepare(temp)
        cases = list(leaves(temp))
        print("Exhaustive branch cover:", len(cases), "leaves", flush=True)
        received = {}
        with ThreadPoolExecutor(args.jobs) as pool:
            from concurrent.futures import as_completed

            pending = [pool.submit(verify_leaf, temp, b, prior) for b in cases]
            for f in as_completed(pending):
                k, v = f.result()
                received[k] = v
                if len(received) % 20 == 0:
                    print("verified", len(received), flush=True)
        assert len(received) == len(cases)
        if args.solve:
            manifest.write_text(json.dumps(received, indent=2, sort_keys=True) + "\n")
            for key in received:
                (out / (key + ".json")).unlink(missing_ok=True)
        else:
            assert received == prior
        print(
            "VERIFIED:",
            len(received),
            (
                "leaves exclude every odd score >=57191."
                if args.odd
                else "leaves exclude every board outside the contest orbit at score >=57192."
            ),
        )
