# A counterexample to PERA’s stated spectral approximation bound

**Technical note, first version 18 November 2026**

**Status, 7 December 2026:** reported to the authors on 18 November 2026; no corrected version has been published.

**Source:** *Polynomial Expansion Rank Adaptation: Enhancing Low-Rank Fine-Tuning with High-Order Interactions*, [Findings of ACL 2026, final PDF](https://aclanthology.org/2026.findings-acl.650.pdf), Appendix A.3, Theorem 1, printed page 13299 (PDF page 13). The same statement appears in [arXiv:2604.11841v1](https://arxiv.org/html/2604.11841v1).

## Summary

For the real, polynomially tied PERA parameterization, the rank upper bound does not imply that every matrix of that rank can be approximated arbitrarily closely. We give a rank-two target whose spectral approximation error is uniformly positive for nominal-rank-one PERA. The quantitative counterexample, target properties and infimum statement have been checked in Lean.

This finding concerns the stated theoretical guarantee. It does not assess the paper’s benchmark results or establish that PERA is ineffective.

## 1. The disputed implication

Write $K=2r+\binom r2$. Appendix A.3 places the PERA hypothesis family $S_{\mathrm{PERA}}$ inside the matrices of rank at most $K$, then concludes

$$
\inf_{M\in S_{\mathrm{PERA}}}\|M-E\|_2\le\sigma_{K+1}(E).
$$

The paper states this with `min`. We analyze the corresponding `inf` so no attainment assumption is needed. Our lower bound applies uniformly to every parameter value and hence to the infimum; if a minimum exists, the stated minimum claim is contradicted directly. Containment alone gives the opposite direction: restricting the feasible set cannot decrease the optimum. Since setting the polynomial coefficients to zero also recovers every rank-at-most-r LoRA update, the supported bounds are

$$
\boxed{\quad
\sigma_{K+1}(E)\le\inf_{M\in S_{\mathrm{PERA}}}\|M-E\|_2
\le\sigma_{r+1}(E).
\quad}
$$

These follow from the two set containments and Eckart–Young–Mirsky, with zero singular values beyond the matrix dimensions. We suggest this as a replacement bound, rather than a claim that either endpoint is attained by PERA. Our Lean project verifies the concrete counterexample below, not this general all-r statement through a separate singular-value API.

If the intended hypothesis family instead allows independently chosen low-rank square/cross summands, that is a different, larger family. A statement about that relaxation would need to be distinguished from the tied polynomial map defined in the method.

## 2. Counterexample

Set $r=1$, $m=n=3$, and

$$
P=I-\frac13\mathbf1\mathbf1^T
=\frac13\begin{pmatrix}2&-1&-1\\-1&2&-1\\-1&-1&2\end{pmatrix}.
$$

P is a symmetric rank-two orthogonal projector. Its singular values are $(1,1,0)$, so the disputed bound would give zero error. For this rank, the defined PERA family consists of

$$
M=ba^T+h(b\odot b)(a\odot a)^T,
\qquad a,b\in\mathbb R^3,\ h\in\mathbb R.
$$

**Proposition.** Every such M satisfies

$$
\boxed{\|P-M\|_2\ge\frac1{\sqrt3}.}
$$

### Proof

If M has rank at most one, Eckart–Young–Mirsky gives error at least $\sigma_2(P)=1$.

Otherwise M has rank two. Its row space equals the span of a and $a\odot a$, so it contains the nonnegative unit vector

$$
u=\frac{a\odot a}{\|a\odot a\|_2}.
$$

Choose a unit vector v in the right kernel of M. Then $u^Tv=0$. With $q=\mathbf1/\sqrt3$, nonnegativity gives $q^Tu=\|u\|_1/\sqrt3\ge1/\sqrt3$. Hence

$$
|q^Tv|\le\sqrt{1-(q^Tu)^2}\le\sqrt{2/3}.
$$

Therefore

$$
\|P-M\|_2\ge\|(P-M)v\|_2
=\|Pv\|_2=\sqrt{1-(q^Tv)^2}\ge1/\sqrt3.
$$

The lower bound is uniform. It excludes arbitrarily close approximation, including limits along unbounded parameter sequences, and therefore applies to the infimum. Negative h and degenerate factors are covered. ∎

## 3. Formal verification

The checked Lean proof uses an equivalent coordinate argument: construct a nonzero vector orthogonal to a and its entrywise square, prove the required three-coordinate inequality, and apply mathlib’s Euclidean operator norm. The zero-a case is handled separately.

Pinned environment:

- Lean **4.24.0**.
- mathlib commit **f897ebcf72cd16f89ab4577d0c826cd14afaafc7**.
- **18 audited theorems** in the original version (`v1.0.0`), with successful build and explicit axiom audit. The current version (`v1.1.0`) audits the 79 theorems listed in `theorems.json`; see the dated updates below.
- Only `propext`, `Classical.choice`, and `Quot.sound`; no added axioms, unfinished proofs or native proof shortcuts.

The formalization includes the universal positive error bound, positive infimum, target rank/idempotence, and refutation of the assertion that every rank-two matrix can be approximated arbitrarily closely by this nominal-rank-one family. It does not parse the paper’s prose; correspondence with the method definition is a separate source audit.

Immutable artifacts of the original version (`v1.0.0`):

- [Lean source and reproduction instructions](https://github.com/Techn0Ninja27/pera-counterexample/tree/v1.0.0).
- [Verification receipt](https://github.com/Techn0Ninja27/pera-counterexample/blob/v1.0.0/verification/result.json).
- [Axiom audit](https://github.com/Techn0Ninja27/pera-counterexample/blob/v1.0.0/verification/axioms.log).

## 4. A complementary positive result

The counterexample does not imply that PERA cannot improve on rank-one LoRA. Take

$$
a=(1,-1,0)^T,\quad b=(1/2,-1/2,0)^T,\quad h=2.
$$

Then $M=\operatorname{diag}(1,1,0)$. Lean proves

$$
\|P-M\|_2\le\sqrt{2/3}<1,
$$

and proves error at least 1 for **every** rank-one LoRA update on P. Thus the certified PERA optimum lies in

$$
[1/\sqrt3,\sqrt{2/3}].
$$

We do not claim its exact value. (The updates of 7 December 2026 below narrow this to $[0.650999,\ 0.651075]$.) This witness uses seven trainable scalars versus six for rank-one LoRA. Rank-two LoRA uses twelve and represents P exactly. These are bounded algebraic comparisons with unequal parameter budgets, not downstream model-performance conclusions.

## 5. Requested clarification

We would appreciate confirmation of whether Appendix A.3 is intended to apply to the tied polynomial family as defined, or to an independent-summand relaxation. If it is the former, the counterexample rules out the stated upper bound; revising the statement and its expressivity interpretation appears appropriate. The method’s rank upper bound itself is unaffected.

We make no claim of priority for this observation and welcome corrections to our reading.

## Update, 7 December 2026: improved upper bound

This section separates what is proved from what is only numerical evidence.

### Proved in Lean

Let $\Pi$ swap the first two coordinates. Take

$$
b=\Bigl(\tfrac{14}{25},\ \tfrac{171}{100},\ -\tfrac{13}{50}\Bigr)^T,\qquad
a=\Pi b=\Bigl(\tfrac{171}{100},\ \tfrac{14}{25},\ -\tfrac{13}{50}\Bigr)^T,\qquad
h=-\tfrac{1571}{5000}.
$$

Lean proves $\|P-M\|_2\le 0.6511=6511/10000$ for this M, and therefore

$$
\frac1{\sqrt3}\le\inf_{a,b,h}\|P-M\|_2\le 0.6511 .
$$

It also proves $1/\sqrt3<0.6511<\sqrt{2/3}$, so the new upper bound is strictly better than the $\sqrt{2/3}\approx0.8165$ from Section 4 and still compatible with the lower bound $1/\sqrt3\approx0.5774$. The certificate is an exact $LDL^T$ factorization, with three positive rational pivots, of the quadratic form $0.6511^2\|v\|^2-\|(P-M)v\|^2$; `ring` checks the identity and `positivity` the sign. The file is [`PeraVerification/ImprovedBound.lean`](../PeraVerification/ImprovedBound.lean). The new theorems are `improved_pera_operator_norm_le`, `improved_optimal_error_upper_bound`, `improved_bound_lt_previous_bound`, `lower_bound_lt_improved_bound` and `improved_error_interval`. At this stage the regenerated receipt audited 23 theorems, all using only `propext`, `Classical.choice` and `Quot.sound`.

### Numerical, not proved

Multistart searches over all seven parameters $(a,b,h)$ and over the reduced form $a=\Pi b$ both converge to

$$
E^*\approx 0.6510726493068889,
$$

at $a=\Pi b$ with $b\approx(0.558001069454659,\ 1.705564307607522,\ -0.261709176496361)$ and $h\approx-0.317479972204283$. At this point the singular values of $P-M$ are $(E^*,E^*,0.5700263640741511)$: the two largest are tied, the equioscillation pattern expected at a nonsmooth minimax optimum. A first-order (Clarke) stationarity check in all seven parameters and random local perturbations found no descent direction. None of this proves that $E^*$ is the global infimum.

Rounding this point to 16 significant digits gives a rational witness whose error, by exact rational arithmetic outside Lean, lies within $10^{-15}$ of $E^*$. So the infimum is at most $E^*+10^{-15}$. This 16-digit witness is not checked in Lean; the best Lean-checked upper bound is $0.651075$ (`TightUpperBound.lean`, see the last section).

**Conjectured algebraic degree (numerical evidence only).** Integer relation search (PSLQ) at about 1150 digits suggests that $E^{*2}$ is the smallest positive root of the degree-11 polynomial

$$
\begin{aligned}
&13060694016\,t^{11}-50065993728\,t^{10}+76671111168\,t^{9}-20762293248\,t^{8}\
&-38807924256\,t^{7}+30106685232\,t^{6}-10673636652\,t^{5}+5314352436\,t^{4}\
&-2087124732\,t^{3}+343120965\,t^{2}-26474017\,t-85184 .
\end{aligned}
$$

The polynomial is irreducible over $\mathbb Q$, and its value at the 1200-digit approximation of $E^{*2}$ is about $10^{-1143}$. This is evidence, not a proof that $E^{*2}$ is a root, and it does not identify $E^*$ as the true infimum.

### The lower bound at this stage: $1/\sqrt3$

(Superseded: the later sections below prove the lower bounds $0.58$ and $0.650999$ in Lean.) When this section was written there was no proof that $1/\sqrt3$ is not tight. The tie of two singular values at the numerical optimum, and the gap between $0.5774$ and $0.6510$, suggested it is not.

The argument in Section 2 cannot be pushed further as it stands. It uses only that M has rank at most two and that its row space contains a nonnegative vector. The orthogonal projector M onto $\operatorname{span}\{e_1,(0,1,-1)\}$ has both properties, in its row and its column space, and satisfies $\|P-M\|_2=1/\sqrt3$ exactly. Kernel-only or rank-plus-nonnegativity arguments therefore cannot give more than $1/\sqrt3$.

Relaxing the coefficients also appears to lose the gap. Write PERA as $M=[b,\ b\odot b]\,\operatorname{diag}(1,h)\,[a,\ a\odot a]^T$ and replace $\operatorname{diag}(1,h)$ by an arbitrary $2\times2$ matrix C. The Section 2 argument still applies to this larger family, so its infimum is at least $1/\sqrt3$. A seeded multistart gets within about $5\times10^{-5}$ of $1/\sqrt3$ while the parameters grow to the order of $10^2$, which suggests that the relaxed infimum equals $1/\sqrt3$ and is approached but not attained. This is numerical. If it holds, any lower bound above $1/\sqrt3$ for PERA must use the tied form of the coefficients.

The scripts for these numbers, with pinned versions and fixed seeds, are in [`examples/optimum/`](../examples/optimum/).

## Update, 7 December 2026 (later): lower bound above $1/\sqrt3$

Write $c=b\odot b$, $d=a\odot a$ and, for arbitrary real $\lambda,\mu$, $M_{\lambda,\mu}=\lambda\,ba^T+\mu\,cd^T$. PERA is the case $\lambda=1$, $\mu=h$. Every result in this section holds for all $\lambda,\mu$. This diagonal relaxation keeps the tied factors $b,c$ and $a,d$. It is not the relaxation to an arbitrary $2\times2$ coefficient matrix discussed above, whose infimum appears numerically to be $1/\sqrt3$.

### Proved in Lean

File: [`PeraVerification/ImprovedLowerBound.lean`](../PeraVerification/ImprovedLowerBound.lean).

- **Lemma R** (`relaxed_mixed_lower_bound`, `relaxed_mixed_lower_bound_ca`, and the PERA forms `pera_mixed_lower_bound`, `pera_mixed_lower_bound_ca`). If $u\perp b$ and $v\perp d$, or $u\perp c$ and $v\perp a$, then $u^TM_{\lambda,\mu}v=\lambda(u\cdot b)(a\cdot v)+\mu(u\cdot c)(d\cdot v)=0$, so
  $$\bigl(u^TPv\bigr)^2\le\|P-M_{\lambda,\mu}\|_2^2\,\|u\|^2\|v\|^2,\qquad u^TPv=u\cdot v-\tfrac13(\textstyle\sum u)(\sum v).$$
  This rests on the general `bilinear_sq_le_opNorm`: $(u^TAv)^2\le\|A\|_2^2\|u\|^2\|v\|^2$.
- **Lemma K** (`relaxed_right_kernel_lower_bound`, `relaxed_left_kernel_lower_bound`, and their `pera_` forms). If $v\perp a$ and $v\perp d$, then $\|v\|^2-\frac13(\sum v)^2\le\|P-M\|_2^2\|v\|^2$. The same holds for $w\perp b$, $w\perp c$, through $w^TM=0$.
- **Kernel bound without the kernel vector** (`relaxed_right_kernel_rho_bound`, `relaxed_left_kernel_rho_bound`):
  $$\Bigl(\sum_i a_i^2\Bigr)^2\le 3\|P-M\|_2^2\sum_i a_i^4,\qquad \Bigl(\sum_i b_i^2\Bigr)^2\le 3\|P-M\|_2^2\sum_i b_i^4 .$$
- **Main bound** (`relaxed_error_ge`, `pera_error_lower_bound_058`, `improved_optimal_error_lower_bound`, `certified_error_interval_058`):
  $$\|P-M_{\lambda,\mu}\|_2\ge 0.58=\tfrac{29}{50}\quad\text{for all }a,b,\lambda,\mu,\qquad 0.58\le\inf_{a,b,h}\|P-M\|_2\le 0.6511,$$
  and `previous_lower_bound_lt_new` proves $1/\sqrt3<0.58$.

Proof of the main bound. Suppose $E=\|P-M\|_2<0.58$, so $3E^2<2523/2500$. The kernel bounds then force $a$ and $b$ close to coordinate axes: an elementary three-variable estimate (`nondominant_small`) gives $x_p^2\le\|x\|^2/200$ for every coordinate $p$ other than the largest one, for $x=a$ and $x=b$. Choose an index $k$ that is the largest coordinate of neither $a$ nor $b$, and apply Lemma R to the test pair $u=\|b\|^2e_k-b_kb\perp b$ and $v=\|d\|^2e_k-d_kd\perp d$. An explicit expansion of $u^TPv$ in seven scalars, each bounded by Cauchy–Schwarz (`axis_core_scalar`), gives $u^TPv\ge0.58\,\|b\|^2\|d\|^2\ge0.58\,\|u\|\|v\|$, a contradiction. If $a=0$ or $b=0$ then $M=0$, and $v=(1,-1,0)$ gives $E\ge1$. Every step is a homogeneous polynomial inequality checked by `nlinarith`, `linarith` or `ring`. There is no box decomposition and no normalization of $a$ or $b$. At this stage the receipt audited 40 theorems, all using only `propext`, `Classical.choice` and `Quot.sound`.

The argument stops near $0.58$ because the axis test pair is crude. With these estimates the same chain cannot exceed about $0.584$. With the exact value of the axis test pair in place of the scalar estimates, sampling puts the limit near $0.596$.

### Computer-assisted, not in the repository

An interval-arithmetic box certificate (arb ball arithmetic, a symmetry reduction to $a=(1,a_2,a_3)$ with $|a_3|\le|a_2|\le1$ and $b$ on a face $b_j=1$) gives $E^*>0.6$ from Lemmas K and R alone, and $E^*>0.651$ once a rank-two dual certificate is added. This computer-assisted interval-arithmetic certificate for $E^*>0.651$ exists and was audited, but it is not included in this repository, and these bounds are not claimed as proved here.

### Numerical, not proved

Multistart minimization of $\max(K_{\text{right}},K_{\text{left}},\|Q_bPQ_d\|,\|Q_cPQ_a\|)$ over $(a,b)$ returns $0.6510726\ldots$, the numerical $E^*$. So Lemmas K and R appear tight at the optimum, and their full strength would nearly close the gap to the upper bound. The next section uses them, through SOS certificates, to prove $0.650999\le E^*\le0.651075$ in Lean.

## Update, 7 December 2026 (evening): Lean-proved lower bound $0.650999$ via SOS certificates

The notation is that of the previous section: $e=\|P-M_{\lambda,\mu}\|_2^2$, $c=b\odot b$, $d=a\odot a$, and every statement holds for all $\lambda,\mu$.

### Proved in Lean

Files: `PolynomialBounds.lean`, `SosChecker.lean`, `SosData.lean`, `SosReduction.lean`, `SosBound.lean`, `SosBound4238.lean` and the generated `SosCert*.lean`, all in `PeraVerification/`.

- **Main results.**
  - `sos_optimal_error_lower_bound`: $E^*\ge 13/20=0.65$.
  - `sos_optimal_error_lower_bound_4238`: $E^*\ge\sqrt{2119/5000}\approx0.6509992$.
  - `optimal_error_lower_bound_0650999`: $E^*\ge0.650999$.
  - `certified_error_interval_sos`: $0.650999\le E^*\le0.651075$. The upper end is `tight_optimal_error_upper_bound` from `TightUpperBound.lean`.
- **Axioms.** All 79 theorems listed in `theorems.json`, including these, use exactly `propext`, `Classical.choice` and `Quot.sound`. Inside the certificate files, the kernel computations (`*_final_ok` for the final sum, `*_prod_*_ok` for the products $S_k\sigma_k$, and the chunk lemmas `*_c*_ok` for blocks of squares) use no axioms. The `*_rows_ok` lemmas that assemble them use the same three standard axioms.
- **Polynomial forms of Lemmas K and R** (`PolynomialBounds.lean`).
  - `R1_bound` and `R2_bound` state the mixed test bound with $3u^TPv$.
  - `R1_perp`, `R2_perp`, `R1_cross` and `R2_cross` use explicit polynomial test vectors.
  - `K_right` and `K_left` use $v=a\times d$ and $w=b\times c$.
- **Symmetries** (`PolynomialBounds.lean`).
  - `error_perm`: the error is invariant under a simultaneous coordinate permutation of $a$ and $b$, because the $\ell_2$ operator norm is invariant under conjugation by a permutation.
  - `error_smul`: scaling and sign changes of $a$ and $b$ are absorbed into $\lambda,\mu$.
  - `error_swap`: transposition exchanges $a$ and $b$.
  - `reduce_to_normalized`: it suffices to prove a bound for $a=(1,p,q)$ with $|q|\le|p|\le1$ and $b_j=1$, $|b_k|\le1$.
- **The 2×2 form of Lemma R** (`SosReduction.lean`).
  - For $v\perp y$, Lemma R with $u=\|x\|^2Pv-(x\cdot Pv)x$ gives $\|x\|^2\|Pv\|^2-(x\cdot Pv)^2\le e\|x\|^2\|v\|^2$. This is used with $(x,y)=(b,d)$ and with $(c,a)$.
  - On the basis $(-y_1,1,0),(-y_2,0,1)$ of $y^\perp$ this is a positive semidefinite $2\times2$ form $N_e$.
  - If $e<t$, then $N_t=N_e+(t-e)\|x\|^2W$ with $W\succ0$. The exact identities $9\det N_t=\|x\|^2Q(t)$ and $9\,\mathrm{tr}(\mathrm{adj}(W)N_t)=-T(t)$ then give $Q(t)>0$ and $T(t)<0$ (`QT_of_lt`).
  - It follows that $3t\|x\|^2>(\sum x)^2$ and $3t\|y\|^2>(\sum y)^2$ (`XY_of_QT`).
- **Case split** (`SosBound.lean`), with $\rho^2=7/50$.
  - (A) $p^2+q^2\ge\rho^2$: a 2-variable certificate refutes $\{K,\ S(a)<t,\ S(d)<t\}$.
  - (A′) The same holds for $b$, through transposition and a permutation.
  - (B1) $a$ and $b$ near the same axis: a 4-variable certificate refutes $\{Q_1>0,\ Q_2>0\}$.
  - (B2) $a$ and $b$ near different axes, where the optimum lies: a 4-variable certificate refutes $\{Q_1>0,\ T_1<0,\ Q_2>0,\ T_2<0\}$. The third axis reduces to B2 by swapping coordinates 2 and 3.
- **Form of each certificate.** Each one is an exact identity $\sum_k S_k\sigma_k=E>0$ with integer coefficients, where each $\sigma_k$ is an explicit sum of squares $\sum_j c_j L_j^2$ with $c_j\in\mathbb N$. Every $S_k$ is a positive multiple of a constraint that is $\le0$ when $e<t$. That is a contradiction.
- **Polynomial arithmetic in the kernel.** The arithmetic is done by a small checker (`SosChecker.lean`): sparse integer polynomials with merge and multiply. Each operation is proved to preserve real evaluation, so soundness does not depend on sorting. The kernel evaluates it through `decide +kernel`, with no compiled code, in many small declarations:
  - one per block of squares (`checkChunk`);
  - one per product $S_k\sigma_k$ (`checkProd`);
  - one for the final sum (`checkFinal`).
- **Linking the data to the forms.** The connection between each generated constraint polynomial and $Q$, $T$, $K$, $S$ and the region constraints is proved separately by `ring`.
- **How the data are loaded.** The large certificate data are built as expressions by the commands `sos_poly` and `sos_chunk` in `SosData.lean`. They are ordinary definitions checked by the kernel, so these commands are not trusted.

| set | $t=c^2$ | certificates (squares) | certificate files | kernel time (WSL, one core per file) |
|---|---|---|---|---|
| 0.65 | 169/400 | A (121), B1 (660), B2 (670, degree 8) | 2 + 16 + 16 chunk files | 24 min summed over chunk files (about 40–55 s each), at most 6.5 GB per file |
| 0.6509992 | 2119/5000 | A, B1, B2 (1362 squares, degree 10) | 2 + 16 + 96 chunk files | 105 min summed (about 40–140 s each), at most 15 GB for one file, 5–8 GB typical |

**Build note.** Each chunk file needs about 4–15 GB of memory while the kernel checks it. `lake build` starts one job per core, so run `tools/sos/build_sos.sh [JOBS]` first, with 2–3 jobs (default 2). It builds the chunk files a few at a time and then runs `lake build`. A fresh build with 3 jobs took about 41 minutes on a Ryzen 9 9950X under WSL. The generator `tools/sos/gen2.py` and the source certificates in `tools/sos/certificates/` regenerate the `SosCert*.lean` files; the exact commands are in [`tools/sos/README.md`](../tools/sos/README.md).

### Computer-assisted, not in Lean

- **Box certificate.** The arb box certificate with the rank-two dual bound gives $E^*>0.651$. It was audited separately but is not included in this repository, and the Lean results above do not use it.
- **Origin of the SOS certificates.** They were found numerically, by SDP with rational rounding. Lean checks the rounded identities exactly, so the numerical search is not part of the trust base.

### Numerical, not proved

The numerical optimum is $E^*\approx0.6510726$. Lean now proves the enclosure $[0.650999,\ 0.651075]$, of width $7.6\times10^{-5}$.
