"""Relaxing the tied coefficients: the best error falls to 1/sqrt(3).

PERA is M = [b, b*b] diag(1, h) [a, a*a]^T. Replacing diag(1, h) by an
arbitrary 2x2 matrix C gives a larger family. The lower-bound argument still
applies to it (rank <= 1 gives error >= 1; otherwise the row space is
span{a, a*a}, which contains a*a >= 0), so its infimum is >= 1/sqrt(3).
A seeded multistart (l_p smoothing of the singular values, p up to 4096) gets
within about 5e-5 of 1/sqrt(3) while the parameters grow large, which suggests
the relaxed infimum is exactly 1/sqrt(3), approached but not attained.
Numerical only. A better lower bound for PERA must use the tied coefficients.
"""
import os
import sys

for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import numpy as np
from scipy.optimize import minimize

P = np.eye(3) - np.ones((3, 3)) / 3


def sv(x):
    a, b, C = x[:3], x[3:6], x[6:].reshape(2, 2)
    return np.linalg.svd(P - np.c_[b, b * b] @ C @ np.c_[a, a * a].T, compute_uv=False)


def smooth(x, p):
    s = sv(x)
    m = s.max()
    return m * np.sum((s / m) ** p) ** (1 / p)


rng = np.random.default_rng(7)
runs = []
for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 40):
    x = rng.normal(size=10) * rng.choice([0.5, 1, 2])
    for p in (4, 16, 64, 256, 1024, 4096):
        x = minimize(smooth, x, args=(p,), method="BFGS").x
    runs.append((sv(x).max(), np.abs(x).max()))
runs.sort()
print("1/sqrt(3) =", 1 / np.sqrt(3))
print("best relaxed errors minus 1/sqrt(3), with max |parameter|:")
for e, size in runs[:6]:
    print(f"  {e - 1 / np.sqrt(3):.3e}   {size:.3g}")
print("tied PERA optimum (search.py) minus 1/sqrt(3): about 7.4e-2")
