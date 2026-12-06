# The two highest score levels of the order-seven Delacorte problem

Submitted for independent review by JinkaiLiu. The contest supplied the optimal board. Abomination81 publicly certified the maximum of 57,192 before this work. We study which boards attain it and the next score. The competition counts each unordered pair of cells once. Its contribution is the gcd of their labels times their squared Euclidean distance.

At order seven the 57,192-point boards form one orbit of 645,120 labeled boards. No board scores 57,191. Exchanging 3 and 25 on the contest board gives 57,190, so this is the second-highest score. For the orbit exclusion and missing score the release includes two sets of re-playable VeriPB certificates (436 and 459 leaves respectively). The reduction from boards to these models uses the cited cost identity, group partition and branch coverage.

At threshold 57,190 the census visits 34,081,530 nodes. Its four remaining normalized leaves give two score levels and one symmetry orbit at each level. The runner-up orbit also has 645,120 boards. Among the 1,176 single swaps from the contest board, exactly one reaches the runner-up orbit. Symmetry gives degree one at every optimum. Transitivity on the runner-up orbit and equal orbit sizes give degree one in the reverse direction by counting incident pairs. This last classification relies on the exhaustive enumerator. The parallel and serial implementations share pruning rules. The VeriPB files cover the two earlier claims. End-to-end Lean verification and external review of the classification are pending.

## Reproduce

From the checkout root, with Python 3, NumPy and a C++17 compiler:

```sh
bash research/verify_census.sh
python3 -B research/layouts.py 57190 > layouts-57190.txt
c++ -O3 -std=c++17 research/census.cpp -o census
./census layouts-57190.txt 57190 > boards-57190.txt
diff -u coordination/runs/01/neon/par_57190_boards.txt boards-57190.txt
python3 -B coordination/runs/01/neon/verify_and_classify.py boards-57190.txt
python3 -B coordination/runs/01/carbon/single_swap_analysis.py
```

For the independent pseudo-Boolean replay, download Delacorte-7-certificates.zip from release v1 and unzip at the checkout root. SHA-256: dee9fc56b8eb440e4e6218d32ff0ebe53652bb02f69c6f11beacd3b48d743b26. With VeriPB 3.0.2 and zstd available:

```sh
python3 -B research/orbit_certificate.py --veripb veripb
python3 -B research/orbit_certificate.py --odd --veripb veripb
```

## Provenance

JinkaiLiu directed the investigation and provided the research environment. Codex developed the optimal-board classification and certificate work. Gemini Carbon and Neon contributed the single-swap analysis and runner-up census respectively. Codex cross-checked the reported boards and swaps. The mathematical derivation, inheritance of upstream methods and original sources are documented in [CLASSIFICATION](research/CLASSIFICATION.md) and [BASELINE](research/BASELINE.md). The labels and geometric symmetries used for the count are specified in CLASSIFICATION. No claim of priority for the known optimum or solution of the full OEIS sequence is made.

[Abomination81's earlier public result](https://github.com/lefttosolve2/open-math-agents/pull/137944#issuecomment-7269462696) · [OEIS A261177](https://oeis.org/A261177)
