# Counting independent sets at fixed deficit in the two-token graph of a cycle

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology. Correspondence to Xiaojuan Luo.

## Revised preprint and verification, v1.1.0

[Eight-page paper](revisions/2026-12-30/paper/main.pdf) · [TeX source](revisions/2026-12-30/paper/main.tex) · [Build script](revisions/2026-12-30/paper/build.sh)

In the two-token graph of a labelled cycle of order n ≥ 3, let α = floor(n floor(n/2)/2). For any nonnegative integer d, we count the independent sets of size α − d. The construction gives four rational polynomials of degree at most 4d + 2, valid by residue modulo four for n ≥ 4d + 4. It also gives all earlier values and the exact list of exceptions. The empty set contributes once at d = α and the count vanishes for d > α.

This revision expands the argument for the same result. The proof shortens corresponding intervals in several rows at once so that expanding the rows preserves the conflicts between them. The revised formalisation retains the original 31 modules and adds seven modules for bounds, boundary cases and reconstruction. The Lake package keeps its original version field. The release version identifies the complete paper and verification bundle.

* Claim `cycle-two-token-deficit` · [P66.solution : P66.Claim](https://github.com/AlexZander-666/cycle-two-token-deficit/blob/7cae66843eabce5a27965992a500d6c13bc6fc73/revisions/2026-12-30/S/lean/Solution.lean) · [Full statement](https://github.com/AlexZander-666/cycle-two-token-deficit/blob/7cae66843eabce5a27965992a500d6c13bc6fc73/revisions/2026-12-30/S/lean/Statement.lean)
* [Clean build record](https://github.com/AlexZander-666/cycle-two-token-deficit/blob/8583108e0c1a1cdeaf8713fca5e38c5805bd913d/revisions/2026-12-30/evidence/run.json) · [Build log](https://github.com/AlexZander-666/cycle-two-token-deficit/blob/8583108e0c1a1cdeaf8713fca5e38c5805bd913d/revisions/2026-12-30/evidence/build.log) · [Kernel replay](https://github.com/AlexZander-666/cycle-two-token-deficit/blob/8583108e0c1a1cdeaf8713fca5e38c5805bd913d/revisions/2026-12-30/evidence/kernel.log)
* [Reproduction instructions for the 38 modules](revisions/2026-12-30/README.md). Lean 4.33.1 checked the proof with pinned dependencies. No external numerical certificate is required. The [declaration exports](revisions/2026-12-30/evidence/) give the types and axiom dependencies in six JSON Lines files. Identical declarations occurring more than once count once across the six files. To rebuild the PDF, run `sh build.sh` in a separate copy of the revised paper directory with pdfLaTeX installed.

Bowen Zuo provided the ideas, decided on the methods and coordinated the research. Xiaojuan Luo supervised the direction. Under Bowen Zuo's direction, OpenAI tools helped develop and check the arguments, write code and Lean proofs, test examples, compare references, and draft and edit the English and LaTeX. The revised paper gives details. The authors’ code and verification scripts in both versions, including the seven additional modules, are available under Apache-2.0. The authors retain copyright in both versions of the paper and their TeX sources.

## Original preprint, v1.0.0

The [original announcement](ANNOUNCEMENT.md), the top-level paper, lean, verification and evidence directories, and the instructions below refer to the first release.

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology. Correspondence to Xiaojuan Luo.

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Formal statement](lean/Statement.lean) · [Proof](lean/Solution.lean)

For a labelled cycle of order n at least 3, set k = floor(n/2) and α = floor(nk/2). For each fixed nonnegative deficit d, we count independent sets of size α − d in the two-token graph. We give four rational polynomials of degree at most 4d + 2, valid for n at least 4d + 4, and all earlier values. The positions retain their labels. The empty set counts once, and a negative size contributes zero.

The maximum case was classified by [Rivera, Theorem 1.1 and Corollary 1.2](https://arxiv.org/abs/2611.22830v1). The paper treats arbitrary deficits by a finite table of reduced arrays. The proof derives the bounds and bijections directly.

### Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and the [dependency lock](lean/lake-manifest.json). In the lean directory, obtain the matching dependencies and Mathlib cache with Lake. For example, with elan and Python 3 available, run

    cd lean
    lake exe cache get
    LEAN_NUM_THREADS=1 lake env python3 -IB ../verification/check.py

The checker builds the project modules from source in dependency order and replays them one at a time. Use a clean checkout. The external packages are cached dependencies. The project proof uses no external computation certificate.

### Proof map

* Original defines the graph by symmetric difference and counts subsets with size plus d equal to α. Arc and Actual prove equivalence to rows of short arcs. Attainment and Remainder establish the independence number.
* RingWord, Pair, Remainder and Marks account for every missing position. Classify and Partition recover the full rows uniquely.
* Runs and Stretch treat repeated letters. Vertical, VFiber, LayoutRun and RunCount remove and restore full pairs. Gap, HorizontalCore, Horizontal, HorizontalInverse, HSum and WidthSum implement the common horizontal gaps.
* Representative enumerates rectangles from d and the residue. Composition and Tail count lengths and justify the paired boundary. Main combines the two sums. Coeff expands rational coefficients. Contract and Join derive the exact output interfaces.

In Lean, import Solution. For residue a from 0 to 3, P66.coefficient d a j returns the coefficient of degree j. P66.prefixValues (P66.generate d) d and P66.exceptions (P66.generate d) d return the full prefix and the exceptional pairs. P66.exactValue (P66.generate d) n gives the count. Direct exhaustive enumeration can be very expensive, even at small d. The correctness proof does not depend on running that enumeration at sample values.

### Authorship and rights

由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。Xiaojuan Luo supervised the research direction.

The original code and verification scripts are licensed under Apache-2.0. The paper and its TeX source are copyright 2026 Bowen Zuo and Xiaojuan Luo. The authors retain the rights to the paper. Third-party dependencies retain their own licences.
