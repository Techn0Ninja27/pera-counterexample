import Mathlib.Tactic
import PeraVerification.PolynomialBounds
import PeraVerification.SosChecker

/-!
# Polynomial consequences of Lemma R and K used by the SOS certificates

Write `e = E²` and `t = c² = 169/400`. Suppose `e < t`.

* **2×2 reduction of Lemma R.** For `x` (`= b` or `b ⊙ b`) and `y = (1, y₁, y₂)` (`= a ⊙ a` or
  `a`), Lemma R with `u = ‖x‖² P v - (x·Pv) x` gives `X(v) := ‖x‖²‖Pv‖² - (x·Pv)² ≤ e ‖x‖² ‖v‖²`
  for every `v ⟂ y`. On the basis `v₁ = (-y₁,1,0)`, `v₂ = (-y₂,0,1)` of `y⊥` this is a PSD 2×2
  form `N_e`, and `N_t = N_e + (t-e)‖x‖² W` with `W = Gram(v₁, v₂) ≻ 0`. Exact identities give
  `9 det N_t = ‖x‖² Q(t)` and `9 tr(adj W · N_t) = -T(t)`, hence `Q(t) > 0`, `T(t) < 0`
  (`QT_of_lt`), and then `3t‖x‖² > (Σx)²`, `3t‖y‖² > (Σy)²` (`XY_of_QT`).
* **Case split** (`a = (1,p,q)` normalised, `ρ² = 7/50`):
  (A) `p² + q² ≥ ρ²`: certificate `certA`; (A') the same for `b` via transposition;
  (B1) both near the same axis: `certB1`; (B2) near different axes: `certB2`
  (the third axis reduces to B2 by swapping coordinates 2 and 3).
Each certificate is an exact identity `Σ S_k σ_k = E > 0` with `σ_k` SOS, checked by the
kernel (`SosChecker`), while every `S_k ≤ 0` under the assumption `e < t` — a contradiction.
-/

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

namespace PeraVerification

noncomputable section

open Sos

/-! ## Algebraic 2×2 lemmas -/

lemma psd2 {A B C : ℝ} (h : ∀ α β : ℝ, 0 ≤ A * α ^ 2 + 2 * B * α * β + C * β ^ 2) :
    0 ≤ A ∧ 0 ≤ C ∧ B ^ 2 ≤ A * C := by
  have hA : 0 ≤ A := by simpa using h 1 0
  have hC : 0 ≤ C := by simpa using h 0 1
  refine ⟨hA, hC, ?_⟩
  have h1 := h B (-A)
  have h2 := h C (-B)
  rcases hA.lt_or_eq with hA' | hA'
  · nlinarith
  rcases hC.lt_or_eq with hC' | hC'
  · nlinarith
  have h3 := h 1 1
  have h4 := h 1 (-1)
  subst hA' hC'
  nlinarith

lemma pd2 {A B C w1 w2 w3 ε : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : B ^ 2 ≤ A * C)
    (hw1 : 0 < w1) (hw3 : 0 < w3) (hw : w2 ^ 2 < w1 * w3) (hε : 0 < ε) :
    0 < (A + ε * w1) * (C + ε * w3) - (B + ε * w2) ^ 2 ∧
      0 < w3 * (A + ε * w1) - 2 * w2 * (B + ε * w2) + w1 * (C + ε * w3) := by
  have hk : 2 * B * w2 ≤ A * w3 + C * w1 := by
    have hs : (2 * B * w2) ^ 2 ≤ (A * w3 + C * w1) ^ 2 := by
      have e1 : B ^ 2 * w2 ^ 2 ≤ (A * C) * (w1 * w3) :=
        mul_le_mul hB hw.le (sq_nonneg _) (mul_nonneg hA hC)
      nlinarith [sq_nonneg (A * w3 - C * w1)]
    have hpos : 0 ≤ A * w3 + C * w1 := by positivity
    exact (abs_le_of_sq_le_sq' hs hpos).2
  constructor
  · nlinarith [mul_pos hε hε, mul_nonneg hε.le (by linarith : (0:ℝ) ≤ A * w3 + C * w1 - 2 * B * w2)]
  · nlinarith [mul_pos hε (by nlinarith : (0:ℝ) < w1 * w3 - w2 ^ 2)]

/-! ## Lemma R as a 2×2 statement -/

/-- `P v`. -/
def pv (v : V3) : V3 := fun i => v i - coordSum v / 3

/-- `X(v) = ‖x‖² ‖Pv‖² - (x·Pv)²`. -/
def Xq (x v : V3) : ℝ := sqNorm x * sqNorm (pv v) - inner3 x (pv v) ^ 2

/-- `xᵀPy`. -/
def bil (x y : V3) : ℝ := inner3 x y - coordSum x * coordSum y / 3

/-- The determinant form `Q(s)`. -/
def Qf (x y : V3) (s : ℝ) : ℝ :=
  9 * sqNorm x * sqNorm y * s ^ 2 -
    s * (3 * coordSum x ^ 2 * sqNorm y + 3 * coordSum y ^ 2 * sqNorm x + 9 * bil x y ^ 2) +
    coordSum x ^ 2 * coordSum y ^ 2

/-- The trace form `T(s)`. -/
def Tf (x y : V3) (s : ℝ) : ℝ :=
  3 * coordSum x ^ 2 * sqNorm y + 3 * coordSum y ^ 2 * sqNorm x + 9 * bil x y ^ 2 -
    18 * s * sqNorm x * sqNorm y

lemma X_bound (x y : V3) (e : ℝ) (he : 0 ≤ e)
    (hR : ∀ u v : V3, inner3 u x = 0 → inner3 y v = 0 →
      form3 u v ^ 2 ≤ e * (9 * sqNorm u * sqNorm v))
    (v : V3) (hv : inner3 y v = 0) : Xq x v ≤ e * sqNorm x * sqNorm v := by
  have h := hR (perpPart x (pv v)) v (inner3_perpPart' x _) hv
  have h1 : form3 (perpPart x (pv v)) v = 3 * Xq x v := by
    simp only [form3, perpPart, Xq, pv, inner3, sqNorm, coordSum]; ring
  have h2 : sqNorm (perpPart x (pv v)) = sqNorm x * Xq x v := by
    rw [sqNorm_perpPart]; rfl
  rw [h1, h2] at h
  have hx := sqNorm_nonneg x
  have hv0 := sqNorm_nonneg v
  rcases le_or_gt (Xq x v) 0 with hX | hX
  · have : 0 ≤ e * sqNorm x * sqNorm v := by positivity
    linarith
  · have h3 : Xq x v * (Xq x v - e * sqNorm x * sqNorm v) ≤ 0 := by nlinarith
    by_contra hc
    push_neg at hc
    have : 0 < Xq x v * (Xq x v - e * sqNorm x * sqNorm v) := mul_pos hX (by linarith)
    linarith

/-- Vectors of `(1, y₁, y₂)⊥`: `α v₁ + β v₂`. -/
def vv (y1 y2 α β : ℝ) : V3 := ![-(α * y1 + β * y2), α, β]

/-- The quadratic form `n_s(α, β) = s ‖x‖² ‖v‖² - X(v)`. -/
def nf (x : V3) (y1 y2 s α β : ℝ) : ℝ :=
  s * sqNorm x * sqNorm (vv y1 y2 α β) - Xq x (vv y1 y2 α β)

lemma nf_quad (x : V3) (y1 y2 s α β : ℝ) :
    nf x y1 y2 s α β = nf x y1 y2 s 1 0 * α ^ 2 +
      2 * ((nf x y1 y2 s 1 1 - nf x y1 y2 s 1 0 - nf x y1 y2 s 0 1) / 2) * α * β +
      nf x y1 y2 s 0 1 * β ^ 2 := by
  simp only [nf, vv, Xq, pv, sqNorm, inner3, coordSum, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma det_identity (x : V3) (y1 y2 s : ℝ) :
    9 * (nf x y1 y2 s 1 0 * nf x y1 y2 s 0 1 -
      ((nf x y1 y2 s 1 1 - nf x y1 y2 s 1 0 - nf x y1 y2 s 0 1) / 2) ^ 2) =
      sqNorm x * Qf x ![1, y1, y2] s := by
  simp only [nf, vv, Xq, pv, Qf, bil, sqNorm, inner3, coordSum, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma trace_identity (x : V3) (y1 y2 s : ℝ) :
    9 * ((y2 ^ 2 + 1) * nf x y1 y2 s 1 0 -
      2 * (y1 * y2) * ((nf x y1 y2 s 1 1 - nf x y1 y2 s 1 0 - nf x y1 y2 s 0 1) / 2) +
      (y1 ^ 2 + 1) * nf x y1 y2 s 0 1) = - Tf x ![1, y1, y2] s := by
  simp only [nf, vv, Xq, pv, Tf, bil, sqNorm, inner3, coordSum, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma nf_shift (x : V3) (y1 y2 e t α β : ℝ) :
    nf x y1 y2 t α β = nf x y1 y2 e α β + (t - e) * sqNorm x * sqNorm (vv y1 y2 α β) := by
  simp only [nf]; ring

/-- **Q/T signs from Lemma R.** -/
theorem QT_of_lt (x : V3) (y1 y2 e t : ℝ) (_he : 0 ≤ e) (het : e < t) (hx : 0 < sqNorm x)
    (hX : ∀ v : V3, inner3 ![1, y1, y2] v = 0 → Xq x v ≤ e * sqNorm x * sqNorm v) :
    0 < Qf x ![1, y1, y2] t ∧ Tf x ![1, y1, y2] t < 0 := by
  have hn : ∀ α β, 0 ≤ nf x y1 y2 e α β := by
    intro α β
    have := hX (vv y1 y2 α β) (by
      simp only [inner3, vv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; ring)
    simp only [nf]; linarith
  obtain ⟨hA, hC, hB⟩ := psd2 (fun α β => by rw [← nf_quad]; exact hn α β)
  set ε := (t - e) * sqNorm x with hε
  have hεpos : 0 < ε := mul_pos (by linarith) hx
  have hw : (y1 * y2) ^ 2 < (y1 ^ 2 + 1) * (y2 ^ 2 + 1) := by nlinarith [sq_nonneg y1, sq_nonneg y2]
  obtain ⟨hdet, htr⟩ := pd2 hA hC hB (by positivity : (0:ℝ) < y1 ^ 2 + 1)
    (by positivity : (0:ℝ) < y2 ^ 2 + 1) hw hεpos
  have s10 : nf x y1 y2 t 1 0 = nf x y1 y2 e 1 0 + ε * (y1 ^ 2 + 1) := by
    rw [nf_shift x y1 y2 e t]; simp only [hε, vv, sqNorm, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have s01 : nf x y1 y2 t 0 1 = nf x y1 y2 e 0 1 + ε * (y2 ^ 2 + 1) := by
    rw [nf_shift x y1 y2 e t]; simp only [hε, vv, sqNorm, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have s12 : (nf x y1 y2 t 1 1 - nf x y1 y2 t 1 0 - nf x y1 y2 t 0 1) / 2 =
      (nf x y1 y2 e 1 1 - nf x y1 y2 e 1 0 - nf x y1 y2 e 0 1) / 2 + ε * (y1 * y2) := by
    rw [nf_shift x y1 y2 e t, nf_shift x y1 y2 e t 1 0, nf_shift x y1 y2 e t 0 1]
    simp only [hε, vv, sqNorm, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have hD := det_identity x y1 y2 t
  have hT := trace_identity x y1 y2 t
  rw [s12, s10, s01] at hD hT
  constructor
  · have : 0 < sqNorm x * Qf x ![1, y1, y2] t := by rw [← hD]; nlinarith
    exact pos_of_mul_pos_right this hx.le
  · nlinarith

/-- From `Q > 0`, `T < 0`: `S(x) < t` and `S(y) < t`, i.e. `3t‖x‖² - (Σx)² > 0` etc. -/
theorem XY_of_QT (x y : V3) (t : ℝ) (ht : 0 < t) (hQ : 0 < Qf x y t) (hT : Tf x y t < 0) :
    0 < 3 * t * sqNorm x - coordSum x ^ 2 ∧ 0 < 3 * t * sqNorm y - coordSum y ^ 2 := by
  set X := 3 * t * sqNorm x - coordSum x ^ 2
  set Y := 3 * t * sqNorm y - coordSum y ^ 2
  have hBx := sqNorm_nonneg x
  have hBy := sqNorm_nonneg y
  have eQ : Qf x y t = X * Y - 9 * t * bil x y ^ 2 := by simp only [Qf, X, Y]; ring
  have eT : - Tf x y t = 3 * sqNorm y * X + 3 * sqNorm x * Y - 9 * bil x y ^ 2 := by
    simp only [Tf, X, Y]; ring
  have hXY : 0 < X * Y := by nlinarith [sq_nonneg (bil x y), mul_nonneg ht.le (sq_nonneg (bil x y))]
  have hlin : 0 < sqNorm y * X + sqNorm x * Y := by nlinarith [sq_nonneg (bil x y)]
  rcases lt_or_gt_of_ne (show X ≠ 0 by rintro h; rw [h] at hXY; simp at hXY) with hX | hX
  · have hY : Y < 0 := by
      by_contra hY; push_neg at hY; nlinarith [mul_nonneg (neg_nonneg.mpr hX.le) hY]
    nlinarith [mul_nonneg hBy (neg_nonneg.mpr hX.le), mul_nonneg hBx (neg_nonneg.mpr hY.le)]
  · have hY : 0 < Y := by
      by_contra hY; push_neg at hY; nlinarith [mul_nonneg hX.le (neg_nonneg.mpr hY)]
    exact ⟨hX, hY⟩

lemma sqv_one (p q : ℝ) : sqv ![1, p, q] = ![1, p ^ 2, q ^ 2] := by
  funext i; fin_cases i <;> simp [sqv]

/-- `R1` facts: `Q(b, a⊙a) > 0`, `T(b, a⊙a) < 0` when `e < t`. -/
lemma R1_QT (p q t : ℝ) (b : V3) (l m : ℝ) (hb : 0 < sqNorm b)
    (het : errSq ![1, p, q] b l m < t) :
    0 < Qf b ![1, p ^ 2, q ^ 2] t ∧ Tf b ![1, p ^ 2, q ^ 2] t < 0 := by
  apply QT_of_lt b _ _ _ t (errSq_nonneg _ _ _ _) het hb
  intro v hv
  apply X_bound b _ _ (errSq_nonneg _ _ _ _) _ v hv
  intro u w hu hw
  rw [← sqv_one] at hw
  exact R1_bound ![1, p, q] b u w l m hu hw

/-- `R2` facts: `Q(b⊙b, a) > 0`, `T(b⊙b, a) < 0` when `e < t`. -/
lemma R2_QT (p q t : ℝ) (b : V3) (l m : ℝ) (hb : 0 < sqNorm (sqv b))
    (het : errSq ![1, p, q] b l m < t) :
    0 < Qf (sqv b) ![1, p, q] t ∧ Tf (sqv b) ![1, p, q] t < 0 := by
  apply QT_of_lt (sqv b) _ _ _ t (errSq_nonneg _ _ _ _) het hb
  intro v hv
  apply X_bound (sqv b) _ _ (errSq_nonneg _ _ _ _) _ v hv
  intro u w hu hw
  exact R2_bound ![1, p, q] b u w l m hu hw

/-- Unfolding set for the generated constraint polynomials. -/
macro "sos_eval" : tactic => `(tactic| (simp only [Sos.peval, Sos.mev, Qf, Tf, bil, sqNorm,
  coordSum, inner3, sqv, PeraVerification.cross, Matrix.cons_val_zero, Matrix.cons_val_one,
  Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> push_cast <;> ring))

end
end PeraVerification
