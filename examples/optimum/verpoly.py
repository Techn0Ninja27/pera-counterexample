"""Numerical evidence for the algebraic degree of E*^2 (not a proof).

The degree-11 integer polynomial below was found by PSLQ (mpmath.findpoly) on
E*^2 at about 1150 digits. This script evaluates it at the hp.txt value, checks
irreducibility over Q, and lists its real roots. Pass --search to rerun PSLQ.
"""
import sys

import mpmath as mp
import sympy as sp

mp.mp.dps = 1150
x = [mp.mpf(s) for s in open("hp.txt").read().split()]
t2 = x[4] ** 2
co = [13060694016, -50065993728, 76671111168, -20762293248, -38807924256, 30106685232,
      -10673636652, 5314352436, -2087124732, 343120965, -26474017, -85184]
if "--search" in sys.argv:
    for d in range(2, 13):
        p = mp.findpoly(t2, d, maxcoeff=10**40, maxsteps=200000)
        print("degree", d, "->", p)
        if p:
            break
t = sp.symbols("t")
p = sp.Poly(co, t)
print("p(t) =", p.as_expr())
print("|p(E*^2)| =", mp.nstr(abs(mp.polyval(co, t2)), 5), " (largest coefficient ~1e11)")
print("irreducible over Q:", p.is_irreducible)
real = sorted(float(sp.re(r)) for r in p.nroots(n=30) if abs(sp.im(r)) < 1e-25)
print("real roots:", real)
print("E*^2 =", mp.nstr(t2, 30), " smallest positive root:", min(r for r in real if r > 0))
