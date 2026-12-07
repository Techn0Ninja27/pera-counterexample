"""EXACT checker for the explicit-SOS ('Lean-ready') certificate format. No floats.
Each multiplier is   Sigma_k = sum_j w_j (l_j . m)^2  [+ sum_i e_i m_i^2 + sum f (m_i + sg m_j)^2]
with all w_j, e_i, f >= 0 rationals and m the monomial basis. Checks  sum_k s_k Sigma_k == eps > 0  exactly,
where the s_k are REBUILT from the problem definition (verify.expected_constraints)."""
import sys, json
from fractions import Fraction as Fr
from verify import expected_constraints, add, mul

def lin(B,l):
    r={}
    for b,x in zip(B,l):
        if x: r[b]=r.get(b,0)+x
    return r

def check(path):
    C=json.load(open(path)); n,exp,mults=expected_constraints(C); eps=Fr(C['eps']); assert eps>0
    total={}; nsq=0; maxdig=0
    for T in C['terms']:
        nm=T['name']; s={tuple(map(int,k.split())):Fr(v) for k,v in T['s'].items()}
        assert s==exp[nm], 'constraint mismatch '+nm
        B=[tuple(b) for b in T['basis']]; sig={}
        for w,l in T['squares']:
            w=Fr(w); l=[Fr(x) for x in l]; assert w>=0 and len(l)==len(B)
            L=lin(B,l); sig=add(sig,{m:c*w for m,c in mul(L,L).items()}); nsq+=1
            maxdig=max(maxdig,len(str(w.numerator))+len(str(w.denominator)),*[len(str(x.numerator))+len(str(x.denominator)) for x in l])
        for i,e in enumerate(T['diag']):
            e=Fr(e); assert e>=0
            m=tuple(2*x for x in B[i]); sig=add(sig,{m:e}); nsq+=1
        for i,j,sg,h in T['pairs']:
            h=Fr(h); assert h>=0 and sg in (1,-1)
            L={B[i]:Fr(1)}; L=add(L,{B[j]:Fr(sg)}); sig=add(sig,{m:c*h for m,c in mul(L,L).items()}); nsq+=1
        total=add(total,mul(s,sig))
    zero=tuple([0]*n); ok = total=={zero:eps}
    print(f"{path}: problem {C['problem']}{' case '+str(C['case']) if C['problem']=='B' else ''} t={C['t']} rho2={C['rho2']} eps={C['eps']}: "
          f"{'EXACT IDENTITY OK' if ok else 'IDENTITY FAILS'}; {nsq} squares; max digits per coefficient {maxdig}")
    return ok
if __name__=='__main__':
    r=[check(p) for p in sys.argv[1:]]; print('ALL VERIFIED' if all(r) else 'NOT VERIFIED')
