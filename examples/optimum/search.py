"""Float64 multistart search for the PERA optimum on P = I - 11^T/3.

Stage 1 searches the full 7-parameter family M = b a^T + h (b*b)(a*a)^T.
Stage 2 searches the reduced ansatz a = Pi b (Pi swaps coordinates 1 and 2),
where P - M = (S - b b^T - h c c^T) Pi with S = Pi - J/3 and c = b*b, so the
spectral error is the largest |eigenvalue| of a symmetric matrix.
Each stage smooths max(sigma) by an l_p norm of the singular values, then
polishes the max with Nelder-Mead. Seeds are fixed. Writes search.json.
"""
import json
import os
import sys

for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import numpy as np
from scipy.optimize import minimize

P = np.eye(3) - np.ones((3, 3)) / 3
PI = np.array([[0, 1, 0], [1, 0, 0], [0, 0, 1.0]])
S = PI - np.ones((3, 3)) / 3


def full_sv(x):
    a, b, h = x[:3], x[3:6], x[6]
    return np.linalg.svd(P - np.outer(b, a) - h * np.outer(b * b, a * a), compute_uv=False)


def sym_sv(t):
    b, h = t[:3], t[3]
    c = b * b
    return np.abs(np.linalg.eigvalsh(S - np.outer(b, b) - h * np.outer(c, c)))


def smooth(sv_fn):
    def f(x, p):
        s = sv_fn(x)
        m = s.max()
        return m * np.sum((s / m) ** p) ** (1 / p)
    return f


def polish(sv_fn, x, rounds):
    for p in (4, 16, 64, 256, 1024):
        x = minimize(smooth(sv_fn), x, args=(p,), method="BFGS").x
    for _ in range(rounds):
        x = minimize(lambda y: sv_fn(y).max(), x, method="Nelder-Mead",
                     options=dict(xatol=1e-15, fatol=1e-17, maxiter=40000, adaptive=True)).x
    return sv_fn(x).max(), x


def main(n_full, n_sym):
    rng = np.random.default_rng(0)
    full = []
    for _ in range(n_full):
        x = rng.normal(size=7) * rng.choice([0.25, 0.5, 1, 2, 4])
        x[6] = rng.normal() * rng.choice([0.1, 1, 10])
        full.append(polish(full_sv, x, 4))
    full.sort(key=lambda r: r[0])
    rng = np.random.default_rng(1)
    sym = []
    for _ in range(n_sym):
        t = rng.normal(size=4) * rng.choice([0.5, 1, 2])
        sym.append(polish(sym_sv, t, 3))
    sym.sort(key=lambda r: r[0])
    e_full, x = full[0]
    e_sym, t = sym[0]
    np.set_printoptions(precision=12)
    print(f"full 7-param search, {n_full} starts: best error {e_full!r}")
    print("  singular values:", np.sort(full_sv(x))[::-1])
    print(f"symmetric ansatz a = Pi b, {n_sym} starts: best error {e_sym!r}")
    print("  b =", t[:3], " h =", t[3])
    print("  singular values:", np.sort(sym_sv(t))[::-1])
    json.dump({"full_best": e_full, "full_x": list(x), "sym_best": e_sym,
               "b": list(t[:3]), "h": t[3]}, open("search.json", "w", newline="\n"), indent=2)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 40,
         int(sys.argv[2]) if len(sys.argv) > 2 else 40)
