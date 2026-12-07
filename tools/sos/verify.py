"""Independent EXACT checker for the SOS certificates (no floats anywhere).
Usage: python verify.py cert.json [more.json ...]
For each certificate it REBUILDS the constraint polynomials s_k from the problem definition
(problem A / B case 1 / B case 2, with t, rho2 from the file) and checks:
  (1) every Gram matrix is PSD (exact LDL^T over Q),
  (2) the polynomial identity  sum_k s_k * (m_k^T G_k m_k) == eps  holds exactly,
  (3) eps > 0 and the s_k attached to each name are exactly the expected ones.
"""
import sys, json, itertools
from fractions import Fraction as Fr

# --- tiny exact polynomial algebra over Q in n variables: dict{exp tuple: Fr}
def P_const(c,n): return {tuple([0]*n):Fr(c)} if c!=0 else {}
def P_var(i,n): e=[0]*n; e[i]=1; return {tuple(e):Fr(1)}
def add(a,b,s=1):
    r=dict(a)
    for m,c in b.items():
        v=r.get(m,0)+s*c
        if v: r[m]=v
        else: r.pop(m,None)
    return r
def mul(a,b):
    r={}
    for m1,c1 in a.items():
        for m2,c2 in b.items():
            m=tuple(x+y for x,y in zip(m1,m2)); r[m]=r.get(m,0)+c1*c2
    return {m:c for m,c in r.items() if c}
def sc(a,k): return {m:c*k for m,c in a.items() if c*k}
def dot(u,v):
    r={}
    for x,y in zip(u,v): r=add(r,mul(x,y))
    return r
def ssum(u):
    r={}
    for x in u: r=add(r,x)
    return r
def cross(u,v):
    return [add(mul(u[1],v[2]),mul(u[2],v[1]),-1), add(mul(u[2],v[0]),mul(u[0],v[2]),-1), add(mul(u[0],v[1]),mul(u[1],v[0]),-1)]
def sq(x): return mul(x,x)

def ldl_psd(G):
    n=len(G); L=[[Fr(0)]*n for _ in range(n)]; D=[Fr(0)]*n
    for j in range(n):
        d=G[j][j]-sum(L[j][k]*L[j][k]*D[k] for k in range(j) if D[k])
        if d<0: return False
        D[j]=d
        for i in range(j+1,n):
            num=G[i][j]-sum(L[i][k]*L[j][k]*D[k] for k in range(j) if D[k])
            if d==0:
                if num!=0: return False
            else: L[i][j]=num/d
    return True

def expected_constraints(cert):
    t=Fr(cert['t']); rho2=Fr(cert['rho2'])
    if cert['problem']=='A':
        n=2; one=P_const(1,n); p,q=P_var(0,n),P_var(1,n)
        a=[one,p,q]; d=[sq(x) for x in a]; v=cross(a,d)
        hK=add(sc(dot(v,v),3*(1-t)), sq(ssum(v)),-1)          # 3(1-t)|v|^2-(Sum v)^2  >=0  <=> K^2>=t
        h1=add(sq(ssum(a)), sc(dot(a,a),3*t),-1)               # (Sum a)^2-3t|a|^2       >=0  <=> S(a)>=t
        h2=add(sq(ssum(d)), sc(dot(d,d),3*t),-1)               # (Sum d)^2-3t|d|^2       >=0  <=> S(d)>=t
        g0=add(add(sq(p),sq(q)),P_const(rho2,n),-1)            # p^2+q^2-rho2 >= 0
        g1=add(one,sq(p),-1); g2=add(one,sq(q),-1)             # 1-p^2, 1-q^2 >= 0
        exp={'lamK':hK,'lam1':h1,'lam2':h2,'sg0':sc(g0,-1),'sg1':sc(g1,-1),'sg2':sc(g2,-1),
             'sg01':sc(mul(g0,g1),-1),'sg02':sc(mul(g0,g2),-1),'sigma0':P_const(-1,n)}
        mults={'lamK','lam1','lam2'}
    else:
        n=4; one=P_const(1,n); p,q,r,s=[P_var(i,n) for i in range(4)]
        a=[one,p,q]; b=[r,one,s] if cert['case']==2 else [one,r,s]
        d=[sq(x) for x in a]; c=[sq(x) for x in b]
        def Q(b,d):
            B=dot(b,b); D=dot(d,d); sb=ssum(b); sd=ssum(d)
            bPd=add(dot(b,d), sc(mul(sb,sd),Fr(1,3)),-1)
            Qv=sc(mul(B,D),9*t*t)
            Qv=add(Qv, sc(add(add(sc(mul(sq(sb),D),3), sc(mul(sq(sd),B),3)), sc(sq(bPd),9)), t), -1)
            Qv=add(Qv, mul(sq(sb),sq(sd)))
            # trace form 9BD(F-2t) = 3 sb^2 D + 3 sd^2 B + 9 bPd^2 - 18 t B D  (>=0  => lambda_max >= t)
            Tv=add(add(add(sc(mul(sq(sb),D),3), sc(mul(sq(sd),B),3)), sc(sq(bPd),9)), sc(mul(B,D),18*t),-1)
            return Qv, add(sq(sb),sc(B,3*t),-1), add(sq(sd),sc(D,3*t),-1), Tv
        Q1,be1,de1,T1=Q(b,d); Q2,be2,de2,T2=Q(c,a)
        ga=add(P_const(rho2,n),add(sq(p),sq(q)),-1); gb=add(P_const(rho2,n),add(sq(r),sq(s)),-1)
        exp={'lamQ1':sc(Q1,-1),'lamQ2':sc(Q2,-1),'lT1':T1,'lT2':T2,'lb1':be1,'ld1':de1,'lb2':be2,'ld2':de2,
             'sga':sc(ga,-1),'sgb':sc(gb,-1),'sgab':sc(mul(ga,gb),-1),'sigma0':P_const(-1,n)}
        mults={'lamQ1','lamQ2','lT1','lT2','lb1','ld1','lb2','ld2'}
    return n,exp,mults

def check(path):
    cert=json.load(open(path)); n,exp,mults=expected_constraints(cert)
    eps=Fr(cert['eps']); assert eps>0
    total={}; maxdeg=0; nsq=0
    for T in cert['terms']:
        nm=T['name']; assert nm in exp, nm
        s={tuple(map(int,k.split())):Fr(v) for k,v in T['s'].items()}
        assert s==exp[nm], 'constraint polynomial mismatch for '+nm
        G=[[Fr(x) for x in row] for row in T['gram']]; B=[tuple(b) for b in T['basis']]
        k=len(B); assert all(len(row)==k for row in G) and len(G)==k
        assert all(G[i][j]==G[j][i] for i in range(k) for j in range(k)), 'Gram not symmetric '+nm
        assert ldl_psd(G), 'Gram not PSD '+nm
        sig={}
        for i in range(k):
            for j in range(k):
                if G[i][j]:
                    m=tuple(x+y for x,y in zip(B[i],B[j])); sig[m]=sig.get(m,0)+G[i][j]
        sig={m:c for m,c in sig.items() if c}
        total=add(total,mul(s,sig))
        maxdeg=max(maxdeg,max(sum(m) for m in mul(s,sig)) if sig else 0); nsq+=k
    ok = total==P_const(eps,n)
    print(f"{path}: problem {cert['problem']}{' case '+str(cert.get('case')) if cert['problem']=='B' else ''} "
          f"t={cert['t']} (c^2), rho2={cert['rho2']}, eps={cert['eps']}: identity {'EXACT OK' if ok else 'FAILS'}; "
          f"all Grams PSD; max product degree {maxdeg}; total Gram size {nsq}")
    return ok

if __name__=='__main__':
    res=[check(p) for p in sys.argv[1:]]
    print('ALL VERIFIED' if all(res) else 'NOT VERIFIED')
