# Numerical companion: the PERA optimum on P = I − 11ᵀ/3

These scripts produce the numbers in the 7 December 2026 update of the
[technical note](../../docs/technical-note.md). At that stage only the upper bound
0.6511 was proved in Lean ([`ImprovedBound.lean`](../../PeraVerification/ImprovedBound.lean)).
Lean now proves 0.650999 ≤ E* ≤ 0.651075; see the last section of the
technical note.
Everything here is numerical evidence, apart from the exact rational checks in
`certify.py` and the exact projector check at the end of `parrott.py`.

## Rerun

Python 3.12.14:

```sh
python -m pip install -r requirements.txt
python run_all.py            # full rerun
python run_all.py --quick    # skip search.py and refine.py; use the committed hp.txt
```

Seeds are fixed. BLAS threads are set to 1 in the search scripts.

## Scripts

| Script | What it does |
| --- | --- |
| `search.py` | Seeded multistart over all 7 parameters and over the ansatz `a = Πb`; both reach E* ≈ 0.6510726493. Writes `search.json`. |
| `refine.py` | Newton's method on the polynomial optimality system (two tied eigenvalues ±E, parallel gradients) at 1200 digits. Writes `hp.txt` (b₁, b₂, b₃, h, E*). |
| `certify.py` | Exact rational arithmetic: a 16-digit rounding of `hp.txt` has error within 1e-15 of E*; the short Lean witness has error < 0.6511 (positive LDLᵀ pivots). |
| `stationarity.py` | Clarke-stationarity certificate in all 7 parameters and a seeded random-perturbation test. |
| `verpoly.py` | The degree-11 polynomial conjectured for E*²: residual at 1150 digits, irreducibility, real roots. `--search` reruns PSLQ. |
| `parrott.py` | The rank-plus-nonnegativity relaxation of the lower-bound argument attains 1/√3 (numerically, and exactly at a projector). |
| `relax.py` | Replacing diag(1, h) by a general 2×2 coefficient matrix gets within about 5e-5 of 1/√3 as the parameters grow (numerically). |

`hp.txt` is committed so the quick run works without the search. `refine.py`
regenerates it from `search.json`, or from a built-in 10-digit start when
`search.py` has not been run; both give the same 1200 digits. `search.py` is
the slow step (serial Nelder–Mead polishing of 40 + 40 starts).
