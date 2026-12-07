"""Refine the symmetric optimum to high precision; writes hp.txt.

Unknowns: b1, b2, b3, h, E for A = S - b b^T - h c c^T (c = b*b, S = Pi - J/3).
Equations: det(A - E I) = 0 and det(A + E I) = 0 (eigenvalues +E and -E tie),
and the gradients of the two determinants in (b, h) are parallel (first-order
optimality of the tie). Newton's method from search.json (or a 10-digit start if it is absent).
hp.txt holds b1, b2, b3, h, E, one per line.
"""
import json
import sys

import mpmath as mp
import sympy as sp

dps = int(sys.argv[1]) if len(sys.argv) > 1 else 1200
mp.mp.dps = dps + 20
b1, b2, b3, h, E = sp.symbols("b1 b2 b3 h E")
b = sp.Matrix([b1, b2, b3])
c = b.applyfunc(lambda x: x**2)
S = sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 1]]) - sp.ones(3, 3) / 3
A = S - b * b.T - h * c * c.T
D1 = sp.expand((A - E * sp.eye(3)).det())
D2 = sp.expand((A + E * sp.eye(3)).det())
V = [b1, b2, b3, h]
g1 = [sp.diff(D1, v) for v in V]
g2 = [sp.diff(D2, v) for v in V]
eqs = [D1, D2] + [sp.expand(g1[0] * g2[k] - g1[k] * g2[0]) for k in (1, 2, 3)]
X = [b1, b2, b3, h, E]
F = sp.lambdify(X, eqs, "mpmath")
J = sp.lambdify(X, sp.Matrix(eqs).jacobian(X), "mpmath")

try:
    start = json.load(open("search.json"))
    x0 = [*start["b"], start["h"], start["sym_best"]]
except FileNotFoundError:  # 10-digit start, if search.py has not been run
    x0 = ["0.5580010695", "1.705564308", "-0.2617091765", "-0.3174799722", "0.6510726493"]
x = mp.matrix([mp.mpf(v) for v in x0])
for it in range(60):
    dx = mp.lu_solve(mp.matrix(J(*x)), mp.matrix(F(*x)))
    x = x - dx
    if mp.norm(dx) < mp.mpf(10) ** -(dps + 10):
        break
print("Newton iterations", it + 1, " residual", mp.nstr(mp.norm(mp.matrix(F(*x))), 5))
print("b =", [mp.nstr(v, 25) for v in x[:3]], " h =", mp.nstr(x[3], 25))
print("E* =", mp.nstr(x[4], 40))
open("hp.txt", "w", newline="\n").write("\n".join(mp.nstr(v, dps) for v in x) + "\n")
