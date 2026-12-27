# Counting independent sets at fixed deficit in the two-token graph of a cycle

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology

Repository `AlexZander-666/cycle-two-token-deficit` · Version `v1.0.0` · Object `github:AlexZander-666/cycle-two-token-deficit:v1.0.0`

[Read the paper](https://github.com/AlexZander-666/cycle-two-token-deficit/blob/5c1e80b8ce7305cb759c636e73a59dbb36587efc/paper/main.pdf) · [TeX source](https://github.com/AlexZander-666/cycle-two-token-deficit/blob/5c1e80b8ce7305cb759c636e73a59dbb36587efc/paper/main.tex)

For the labelled cycle of order n ≥ 3, put α = floor(n floor(n/2)/2). For every integer d ≥ 0 we give a finite construction counting independent sets of size α − d in the two-token graph. It returns four rational polynomials in n of degree at most 4d + 2, one for each residue modulo 4, valid for n ≥ 4d + 4. It also returns every earlier value and the exact list of exceptions. We count the empty set once and assign zero to coefficients with negative indices.

[Rivera](https://arxiv.org/abs/2611.22830v1) classified the maximum sets. The paper treats arbitrary fixed deficits by shortening repeated rows and columns while retaining the labels in the reconstruction.

## Verification of claim `cycle-two-token-deficit-1`

* S · [P66.solution : P66.Claim](https://github.com/AlexZander-666/cycle-two-token-deficit/blob/5c1e80b8ce7305cb759c636e73a59dbb36587efc/lean/Solution.lean) · [Expanded statement](https://github.com/AlexZander-666/cycle-two-token-deficit/blob/5c1e80b8ce7305cb759c636e73a59dbb36587efc/lean/Statement.lean)
* V · [Clean build record](https://github.com/AlexZander-666/cycle-two-token-deficit/blob/dd25e0b3e5992034c79f1bcb9d62fccb7ce8e568/evidence/run.json) · [Compilation](https://github.com/AlexZander-666/cycle-two-token-deficit/blob/dd25e0b3e5992034c79f1bcb9d62fccb7ce8e568/evidence/build.log) · [Kernel replay](https://github.com/AlexZander-666/cycle-two-token-deficit/blob/dd25e0b3e5992034c79f1bcb9d62fccb7ce8e568/evidence/kernel.log) · [Types and axioms](https://github.com/AlexZander-666/cycle-two-token-deficit/blob/dd25e0b3e5992034c79f1bcb9d62fccb7ce8e568/evidence/audit.jsonl)

The proof uses Lean 4.33.1 with pinned dependencies. The [reproduction instructions](https://github.com/AlexZander-666/cycle-two-token-deficit/blob/5c1e80b8ce7305cb759c636e73a59dbb36587efc/README.md) cover all 31 project modules. No numerical sample is used as a premise.

由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。Xiaojuan Luo supervised the research direction.
