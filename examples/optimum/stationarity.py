"""Seven-parameter checks at the refined symmetric optimum (reads hp.txt).

First order: with v1, v3 the top and bottom eigenvectors of the symmetric
matrix (P - M) Pi, Z = w v1 (Pi v1)^T - (1 - w) v3 (Pi v3)^T with w in [0, 1]
has nuclear norm 1, <P - M, Z> = E*, and is orthogonal to dM/dtheta for all
seven parameters, i.e. a Clarke-stationarity certificate (numerical, 50 digits).
Second: 50000 seeded random perturbations at each scale never go below E*.
Neither check proves global optimality.
"""
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
import numpy as np, mpmath as mp
mp.mp.dps=50
x=[mp.mpf(l) for l in open("hp.txt").read().split()]
b=x[:3]; h=x[3]; E=x[4]; a=[b[1],b[0],b[2]]
P=mp.eye(3)-mp.ones(3,3)/3
def M(a,b,h): return mp.matrix([[b[i]*a[j]+h*b[i]**2*a[j]**2 for j in range(3)] for i in range(3)])
R=P-M(a,b,h); Pi=mp.matrix([[0,1,0],[1,0,0],[0,0,1]])
A=R*Pi; ev,Q=mp.eigsy((A+A.T)/2); idx=sorted(range(3),key=lambda i:ev[i])
v1=Q[:,idx[2]]; v3=Q[:,idx[0]]
# KKT weight w: solve least squares for w in grad conditions
def dM(k):
    e=mp.mpf(10)**-25; th=list(a)+list(b)+[h]; tp=list(th); tp[k]+=e; tm=list(th); tm[k]-=e
    return (M(tp[:3],tp[3:6],tp[6])-M(tm[:3],tm[3:6],tm[6]))/(2*e)
Z1=v1*(Pi*v1).T; Z3=-(v3*(Pi*v3).T)
G=[(sum((dM(k)[i,j]*Z1[i,j]) for i in range(3) for j in range(3)), sum((dM(k)[i,j]*Z3[i,j]) for i in range(3) for j in range(3))) for k in range(7)]
# find w with w*g1+(1-w)*g3=0
num=sum(g3*(g3-g1) for g1,g3 in G); den=sum((g3-g1)**2 for g1,g3 in G); w=num/den
Z=w*Z1+(1-w)*Z3
print("w =",mp.nstr(w,20))
print("max |<dM/dtheta_k, Z>| over 7 params:",mp.nstr(max(abs(w*g1+(1-w)*g3) for g1,g3 in G),5))
print("<R,Z> =",mp.nstr(sum(R[i,j]*Z[i,j] for i in range(3) for j in range(3)),25)," E* =",mp.nstr(E,25))
print("nuclear norm Z =",mp.nstr(sum(mp.svd_r(Z,compute_uv=False)),20))
print("sv(P-M):",[mp.nstr(s,20) for s in mp.svd_r(R,compute_uv=False)])
# local minimality test in full space
Pn=np.eye(3)-np.ones((3,3))/3
an=np.array([float(t) for t in a]); bn=np.array([float(t) for t in b]); hn=float(h); En=float(E)
def f(t):
    a,b,h=t[:3],t[3:6],t[6]; return np.linalg.norm(Pn-np.outer(b,a)-h*np.outer(b*b,a*a),2)
t0=np.r_[an,bn,hn]; rng=np.random.default_rng(1)
for d in (1e-2,1e-3,1e-4,1e-5):
    vals=np.array([f(t0+d*rng.normal(size=7)) for _ in range(50000)])
    print(f"delta={d:g}: min f - E* = {vals.min()-En:.3e}")
