"""Kernel-only and rank-plus-nonnegativity arguments cannot beat 1/sqrt(3).

The proof of the lower bound uses only that M has rank <= 2 and that its row
space contains a nonnegative vector. Here every M whose row and column spaces
both equal span{e1, (0,1,-1)} (which contains e1 >= 0) is allowed:
M = W X W^T with W an orthonormal basis of (0,1,1)^perp and X any 2x2 matrix.
Over this class the best spectral error is 1/sqrt(3), so these properties alone
cannot give a better lower bound for the PERA family.
"""
import numpy as np
import sympy as sp
from scipy.optimize import minimize

P = np.eye(3) - np.ones((3, 3)) / 3
W = np.array([[1, 0], [0, 1 / np.sqrt(2)], [0, -1 / np.sqrt(2)]])


def err(z):
    return np.linalg.norm(P - W @ z.reshape(2, 2) @ W.T, 2)


best = min((minimize(err, np.random.default_rng(s).normal(size=4), method="Nelder-Mead",
                     options=dict(xatol=1e-14, fatol=1e-16, maxiter=20000)) for s in range(20)),
           key=lambda r: r.fun)
print("relaxed class minimum:", best.fun, "  1/sqrt(3):", 1 / np.sqrt(3))
M = W @ best.x.reshape(2, 2) @ W.T
print("minimizer M =")
print(np.round(M, 6))
print("singular values of P - M:", np.linalg.svd(P - M, compute_uv=False))
# Exact attaining point: the orthogonal projector onto span{e1, (0,1,-1)}.

Pe = sp.eye(3) - sp.ones(3, 3) / 3
Me = sp.Matrix([[1, 0, 0], [0, sp.Rational(1, 2), -sp.Rational(1, 2)], [0, -sp.Rational(1, 2), sp.Rational(1, 2)]])
Re = Pe - Me
print("exact: M = projector onto span{e1,(0,1,-1)}, rank", Me.rank(),
      "; eigenvalues of (P-M)^T(P-M):", (Re.T * Re).eigenvals(), "-> error 1/sqrt(3)")
