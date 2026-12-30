# Supplementary verification for the cycle enumeration

The main statement and the 31 original modules are unchanged. Seven additional modules check boundary cases, the marks and inverse constructions, bounds, attainment and diagnostic examples. The directory S is an immutable source snapshot. The paper hashes in its reference file identify the version checked. The source commit field in that file identifies the original dependency, not this revision.

Use Lean 4.33.1 on Linux with the package revisions in S/lean/lake-manifest.json. Set TC to the Lean installation root and PKGS to the directory containing the nine pinned Git checkouts with their dependency builds. Keep those builds outside S. From this directory run the following with Python 3.11 or later, using a fresh, nonexistent output directory.

    (cd S && sha256sum -c SHA256SUMS)
    python3 -IB S/test.py ./fresh-output

The test compiles the 38 project modules from source and replays each with leanchecker. It then checks the types, dependencies on axioms and the target declarations against the recorded digests. Diagnostic log hashes assume the pinned environment. The historical script S/verification/check.py follows only the 31-module import closure of Solution. Use that script only with the original v1.0.0 tree. In the historical Tail.lean, the comment on line 132 refers to the paired polynomial substitution in the proof of Theorem 1 (Section 5 of the revision), not to the exact count in equation (2) of the revision. The checks require an unoptimised Python interpreter. The script rejects -O and -OO before creating any output.
