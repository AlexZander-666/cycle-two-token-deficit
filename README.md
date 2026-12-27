# Counting independent sets at fixed deficit in the two-token graph of a cycle

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology. Correspondence to Xiaojuan Luo.

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Formal statement](lean/Statement.lean) · [Proof](lean/Solution.lean)

For a labelled cycle of order n at least 3, set k = floor(n/2) and α = floor(nk/2). For each fixed nonnegative deficit d, we count independent sets of size α − d in the two-token graph. We give four rational polynomials of degree at most 4d + 2, valid for n at least 4d + 4, and all earlier values. The positions retain their labels. The empty set counts once, and a negative size contributes zero.

The maximum case was classified by [Rivera, Theorem 1.1 and Corollary 1.2](https://arxiv.org/abs/2611.22830v1). The paper treats arbitrary deficits by a finite table of reduced arrays. The proof derives the bounds and bijections directly.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and the [dependency lock](lean/lake-manifest.json). In the lean directory, obtain the matching dependencies and Mathlib cache with Lake. For example, with elan and Python 3 available, run

    cd lean
    lake exe cache get
    LEAN_NUM_THREADS=1 lake env python3 -IB ../verification/check.py

The checker builds the project modules from source in dependency order and replays them one at a time. Use a clean checkout. The external packages are cached dependencies. The project proof uses no external computation certificate.

## Proof map

* Original defines the graph by symmetric difference and counts subsets with size plus d equal to α. Arc and Actual prove equivalence to rows of short arcs. Attainment and Remainder establish the independence number.
* RingWord, Pair, Remainder and Marks account for every missing position. Classify and Partition recover the full rows uniquely.
* Runs and Stretch treat repeated letters. Vertical, VFiber, LayoutRun and RunCount remove and restore full pairs. Gap, HorizontalCore, Horizontal, HorizontalInverse, HSum and WidthSum implement the common horizontal gaps.
* Representative enumerates rectangles from d and the residue. Composition and Tail count lengths and justify the paired boundary. Main combines the two sums. Coeff expands rational coefficients. Contract and Join derive the exact output interfaces.

In Lean, import Solution. For residue a from 0 to 3, P66.coefficient d a j returns the coefficient of degree j. P66.prefixValues (P66.generate d) d and P66.exceptions (P66.generate d) d return the full prefix and the exceptional pairs. P66.exactValue (P66.generate d) n gives the count. Direct exhaustive enumeration can be very expensive, even at small d. The correctness proof does not depend on running that enumeration at sample values.

## Authorship and rights

由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。Xiaojuan Luo supervised the research direction.

The original code and verification scripts are licensed under Apache-2.0. The paper and its TeX source are copyright 2026 Bowen Zuo and Xiaojuan Luo. The authors retain the rights to the paper. Third-party dependencies retain their own licences.
