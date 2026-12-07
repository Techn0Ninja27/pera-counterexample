"""Top-level exact check of a certificate SET for  E* >= sqrt(t).
Usage: python check_all.py A.json B1.json B2.json
Each file may be either Gram format (verify.py) or explicit-SOS format (verify_sos.py).
Checks: every identity exact, every multiplier SOS, eps>0, and the set is CONSISTENT:
  B1 and B2 use the same t; A uses t_A >= t (A's constraint forms are decreasing in t, so A at t_A implies A at t);
  all three use the same rho2 (so regions A = {p^2+q^2 >= rho2, |p|,|q|<=1} and B = {p^2+q^2<=rho2, r^2+s^2<=rho2} cover)."""
import sys, json
from fractions import Fraction as Fr
import verify, verify_sos
files=sys.argv[1:4]; C=[json.load(open(f)) for f in files]
assert [c['problem'] for c in C]==['A','B','B'] and C[1]['case']==1 and C[2]['case']==2
ok=True
for f,c in zip(files,C):
    ok &= (verify_sos.check(f) if c.get('format')=='explicit-sos' else verify.check(f))
t=Fr(C[1]['t']); assert Fr(C[2]['t'])==t and Fr(C[0]['t'])>=t, 't mismatch'
assert len({c['rho2'] for c in C})==1, 'rho2 mismatch'
print(f"\nCONSISTENT SET: t = {t} = {float(t):.10f},  sqrt(t) = {float(t)**0.5:.10f},  rho2 = {C[0]['rho2']}")
print('RESULT:', f'E* >= sqrt({t})  (sqrt = {float(t)**0.5:.10f})' if ok else 'NOT VERIFIED')
