# PERA approximation-bound counterexample

A small, independently checked correction concerning Appendix A.3, Theorem 1
of [PERA (Findings of ACL 2026)](https://aclanthology.org/2026.findings-acl.650.pdf).
This is an independent verification repository, not the authors’ implementation.

## Status

- 18 November 2026: the issue was reported to the PERA authors.
- No corrected version of the paper has been published.

**[Read the technical note](docs/technical-note.md)** ·
**[Verification receipt](verification/result.json)** ·
**[Axiom audit](verification/axioms.log)**

For the real rank-one-base update

$$
M=ba^T+h(b\odot b)(a\odot a)^T,
\qquad P=I-\mathbf1\mathbf1^T/3\in\mathbb R^{3\times3},
$$

Lean proves that P has rank two and that **every** choice of real a, b and h
satisfies spectral error `||P-M||₂ ≥ 1/√3`, including the infimum. The source
bound would require zero error for this target. The project uses mathlib’s
Euclidean operator norm, not a different matrix norm.

There is also a positive result. Lean proves that an explicit rational PERA
witness, with `a = Πb` where `Π` swaps the first two coordinates, has error at
most `0.6511`, while every rank-one LoRA update has error at least 1 on this
target. The earlier witness `diag(1,1,0)` gave `√(2/3) ≈ 0.8165`. Lean now
also proves a tighter upper bound `0.651075` and, through exact sum-of-squares
certificates checked by Lean's kernel, a lower bound `0.650999`. The best PERA
error therefore lies in `[0.650999, 0.651075]`. Numerically the optimum is about
`0.6510726`; that value itself is not proved. This is a bounded algebraic comparison, not a downstream model benchmark.

## Inspect without running anything

- [Short report and proposed correction](docs/technical-note.md)
- [Exact source-claim scope](docs/claim-scope.md)
- [Independent formalization audit](docs/independent-formal-audit.md)
- [Prior-publication check](docs/prior-check.md)
- [Core Lean theorem](PeraVerification/Counterexample.lean)
- [Rank-two premise and refutation](PeraVerification/TargetProperties.lean)
- [Constructive bound](PeraVerification/Usefulness.lean), [improved bound](PeraVerification/ImprovedBound.lean) and [LoRA comparison](PeraVerification/LoRAComparison.lean)
- [Author contact](docs/contact.md)
- [Regenerating and checking the SOS certificates](tools/sos/README.md)

## Reproduce the verification

Install [Lean/Elan](https://lean-lang.org/install/manual/), then:

```sh
git clone https://github.com/Techn0Ninja27/pera-counterexample.git
cd pera-counterexample
git checkout v1.1.0
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get Mathlib.Tactic Mathlib.Analysis.CStarAlgebra.Matrix Mathlib.LinearAlgebra.Matrix.Rank
tools/sos/build_sos.sh 3
python3 verify.py --output /tmp/pera-verification-fresh
```

**Memory:** the SOS certificate files need about 4–15 GB of RAM each while
Lean's kernel checks them (15 GB peak for one file). A plain `lake build`
starts one job per core and can run out of memory, so build them first with
`tools/sos/build_sos.sh JOBS` using 2–3 jobs; use fewer jobs on machines
with less memory. A fresh build with 3 jobs took about 41 minutes on a
Ryzen 9 9950X under WSL. `verify.py`'s own `lake build` is then a no-op.
The tag `v1.0.0` reproduces the original 18 theorems.

Lean 4.24.0 and mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`
are pinned. The verifier builds the project, audits the 79 theorems listed in `theorems.json`,
rejects unfinished proofs and added axioms, and records source/log hashes.
Only Lean’s standard `propext`, `Classical.choice`, and `Quot.sound` occur.
The output directory must be new. First setup downloads compiler/library files;
no model weights, datasets or paid APIs are needed.

Optional numerical companion: install `examples/requirements.txt` under
Python 3.12.14, then run
`python examples/run_v2.py --output /tmp/pera-numerical-fresh.json`.
It uses exact rational matrix identities and float64 spectral norms.
The search for the numerical optimum and its checks are in
[`examples/optimum/`](examples/optimum/README.md).

## Scope

The result concerns the tied real parameterization and the specified theorem.
It does not refute empirical benchmark results, establish priority for this
observation, or introduce a new adapter. We found no prior public correction in
the sources recorded in the search note; that is not proof of first discovery.

These artifacts were separated from a broader research project. Their origin
is recorded in [PROVENANCE.json](PROVENANCE.json). The Lean proof sources
tagged `v1.0.0` were unchanged by that separation; verification was rerun in
this standalone repository. The authors
were contacted on 18 November 2026; see [Status](#status).

## Changes after v1.0.0

The `v1.0.0` tag is unchanged, and its receipt still describes the tagged sources.
The changes below are tagged `v1.1.0`.

- Status and contact prose in `README.md` and `docs/` was updated.
- 7 December 2026: added `PeraVerification/ImprovedBound.lean` (upper bound
  0.6511, five new theorems, 23 audited in total), the numerical companion in
  `examples/optimum/`, and a dated section in the technical note. The 18
  earlier theorems are unchanged.
- 7 December 2026: `verify.py` now writes a platform-independent receipt
  (UTF-8, LF-normalized logs, POSIX source paths, explicit UTF-8 reads), so
  its own `verifier_sha256` differs from `v1.0.0`; `test_verify.py` gained a
  test for this. The files under `verification/` were regenerated with it on
  Linux (WSL) and hash the new sources.
- 7 December 2026: added `PeraVerification/ImprovedLowerBound.lean`: the
  rank-one test Lemmas K and R and a Lean-proved lower bound of 0.58 > 1/√3
  (17 new audited theorems, 40 in total). See the last section of the
  technical note.
- 7 December 2026: added `PeraVerification/TightUpperBound.lean` (upper bound
  0.651075), `PolynomialBounds.lean` (polynomial forms of Lemmas K and R, the
  permutation, scaling and transposition symmetries, and the reduction to a
  normalized domain), and an SOS route to the lower bound: `SosChecker.lean`
  (a kernel-evaluated checker for integer polynomial identities, proved sound),
  `SosData.lean`, `SosReduction.lean`, `SosBound.lean` (lower bound 0.65),
  `SosBound4238.lean` (lower bound √(2119/5000) > 0.650999), and the generated
  certificate files `SosCert*.lean`. There are 39 new audited theorems, 79 in total. The
  certificate files are checked by `decide +kernel` in many small declarations;
  each needs 4–15 GB of memory, so build them with `tools/sos/build_sos.sh`
  (see [Reproduce the verification](#reproduce-the-verification)). See the last section of the technical note. "Tight" in the
  file and theorem names (`TightUpperBound.lean`,
  `tight_optimal_error_upper_bound`) means close to the numerical optimum; it
  is not a proven optimality claim.
