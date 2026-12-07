"""Exact rational certificates (fractions.Fraction, no floating point).

1. Rounding hp.txt to 16 significant digits gives a witness with a = Pi b whose
   error lies within 1e-15 of E*: t^2 I - R^T R is positive definite at
   t = E* + 1e-15 and not at t = E* - 1e-15 (leading principal minors).
2. The short witness used in PeraVerification/ImprovedBound.lean,
   b = (14/25, 171/100, -13/50), a = Pi b, h = -1571/5000, has error < 6511/10000:
   the L D L^T pivots of (6511/10000)^2 I - R^T R are all positive.
"""
from fractions import Fraction as Fr

import mpmath as mp

mp.mp.dps = 80
P = [[Fr(int(i == j)) - Fr(1, 3) for j in range(3)] for i in range(3)]


def gram(b, h):
    a = [b[1], b[0], b[2]]
    R = [[P[i][j] - b[i] * a[j] - h * b[i] ** 2 * a[j] ** 2 for j in range(3)] for i in range(3)]
    return [[sum(R[k][i] * R[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def pivots(t2, G):
    Q = [[(t2 if i == j else 0) - G[i][j] for j in range(3)] for i in range(3)]
    d0 = Q[0][0]
    if d0 <= 0:
        return [d0]
    l10, l20 = Q[0][1] / d0, Q[0][2] / d0
    d1 = Q[1][1] - d0 * l10**2
    if d1 <= 0:
        return [d0, d1]
    l21 = (Q[1][2] - d0 * l10 * l20) / d1
    return [d0, d1, Q[2][2] - d0 * l20**2 - d1 * l21**2]


def below(t, G):  # ||R||_2 < t  iff  t^2 I - R^T R is positive definite
    return all(p > 0 for p in pivots(t * t, G))


x = open("hp.txt").read().split()
b = [Fr(mp.nstr(mp.mpf(s), 16)) for s in x[:3]]
h = Fr(mp.nstr(mp.mpf(x[3]), 16))
G = gram(b, h)
Estar = mp.mpf(x[4])
print("16-digit witness: b =", [str(v) for v in b], " h =", h)
for eps in ("1e-14", "1e-15"):
    hi = Fr(mp.nstr(Estar + mp.mpf(eps), 40))
    lo = Fr(mp.nstr(Estar - mp.mpf(eps), 40))
    print(f"  error < E*+{eps}: {below(hi, G)};  error > E*-{eps}: {not below(lo, G)}")

b = [Fr(14, 25), Fr(171, 100), Fr(-13, 50)]
h = Fr(-1571, 5000)
c = Fr(6511, 10000)
d = pivots(c * c, gram(b, h))
print("Lean witness: b =", [str(v) for v in b], " h =", h)
print("  pivots of c^2 I - R^T R at c = 6511/10000:", [f"{float(p):.6e}" for p in d])
print("  error < 6511/10000:", all(p > 0 for p in d))
print("  error > 0.65109 (so the bound is close to this witness):", not below(Fr(65109, 100000), gram(b, h)))
