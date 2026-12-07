import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.Matrix
import PeraVerification.ImprovedBound

/-!
# Rank-one test lemmas for lower bounds on the PERA error

Write `P = target`, `c = b ⊙ b`, `d = a ⊙ a` and `M = l • b aᵀ + m • c dᵀ`
(`pera a b h` is the case `l = 1`, `m = h`).

* **Lemma R** (mixed test pair). If `u ⟂ b` and `v ⟂ d`, then `uᵀ M v = 0`, so
  `(uᵀ P v)² ≤ ‖P - M‖² ‖u‖² ‖v‖²`. The same holds for `u ⟂ c`, `v ⟂ a`.
* **Lemma K** (kernel test vector). If `v ⟂ a` and `v ⟂ d`, then `M v = 0`, so
  `‖P v‖² ≤ ‖P - M‖² ‖v‖²`. On the left, `w ⟂ b`, `w ⟂ c` gives `wᵀ M = 0` and
  the same inequality for `w`.

Here `uᵀ P v = u·v - (Σu)(Σv)/3` and `‖P v‖² = ‖v‖² - (Σv)²/3`.
All statements are homogeneous polynomial inequalities, so they need no
normalisation of `a`, `b`, `u`, `v`.
-/

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix WithLp

namespace PeraVerification

noncomputable section

/-- Coordinate inner product on `ℝ³`, written out for polynomial arithmetic. -/
def inner3 (u v : V3) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Entrywise square `x ⊙ x`. -/
def sqv (x : V3) : V3 := fun i => (x i) ^ 2

/-- The relaxed family with independent coefficients `l`, `m`. -/
def relaxedPera (a b : V3) (l m : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => l * b i * a j + m * (b i) ^ 2 * (a j) ^ 2

lemma pera_eq_relaxedPera (a b : V3) (h : ℝ) : pera a b h = relaxedPera a b 1 h := by
  ext i j
  simp [pera, relaxedPera]

/-- The bilinear form of the relaxed matrix factors through four inner products. -/
lemma relaxedPera_bilinear (a b u v : V3) (l m : ℝ) :
    inner3 u (relaxedPera a b l m *ᵥ v) =
      l * inner3 u b * inner3 a v + m * inner3 u (sqv b) * inner3 (sqv a) v := by
  simp [inner3, sqv, relaxedPera, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

lemma inner3_sub (u x y : V3) : inner3 u (x - y) = inner3 u x - inner3 u y := by
  simp [inner3]
  ring

lemma inner3_target (u v : V3) :
    inner3 u (target *ᵥ v) = inner3 u v - coordSum u * coordSum v / 3 := by
  simp only [inner3, target_apply]
  dsimp [coordSum]
  ring

lemma inner3_self (v : V3) : inner3 v v = sqNorm v := by
  simp [inner3, sqNorm]
  ring

/-- Three-term Cauchy-Schwarz, via the Lagrange identity. -/
lemma inner3_sq_le (u x : V3) : inner3 u x ^ 2 ≤ sqNorm u * sqNorm x := by
  have key : sqNorm u * sqNorm x - inner3 u x ^ 2 =
      (u 0 * x 1 - u 1 * x 0) ^ 2 + (u 0 * x 2 - u 2 * x 0) ^ 2 +
        (u 1 * x 2 - u 2 * x 1) ^ 2 := by
    simp [sqNorm, inner3]
    ring
  nlinarith [sq_nonneg (u 0 * x 1 - u 1 * x 0), sq_nonneg (u 0 * x 2 - u 2 * x 0),
    sq_nonneg (u 1 * x 2 - u 2 * x 1)]

lemma sqNorm_nonneg (v : V3) : 0 ≤ sqNorm v := by
  unfold sqNorm
  positivity

/-- The Euclidean operator norm bounds every image, in squared coordinate form. -/
lemma sqNorm_mulVec_le (A : Matrix (Fin 3) (Fin 3) ℝ) (v : V3) :
    sqNorm (A *ᵥ v) ≤ ‖A‖ ^ 2 * sqNorm v := by
  have hop := Matrix.l2_opNorm_mulVec A (toLp 2 v : EuclideanSpace ℝ (Fin 3))
  have hop' : ‖(toLp 2 (A *ᵥ v) : EuclideanSpace ℝ (Fin 3))‖ ≤
      ‖A‖ * ‖(toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ := hop
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hop'
  simpa only [mul_pow, euclidean_norm_sq] using hs

/-- The operator norm bounds every bilinear value: `(uᵀ A v)² ≤ ‖A‖² ‖u‖² ‖v‖²`. -/
theorem bilinear_sq_le_opNorm (A : Matrix (Fin 3) (Fin 3) ℝ) (u v : V3) :
    inner3 u (A *ᵥ v) ^ 2 ≤ ‖A‖ ^ 2 * sqNorm u * sqNorm v := by
  have h1 := inner3_sq_le u (A *ᵥ v)
  have h2 := sqNorm_mulVec_le A v
  have hu := sqNorm_nonneg u
  calc inner3 u (A *ᵥ v) ^ 2 ≤ sqNorm u * sqNorm (A *ᵥ v) := h1
    _ ≤ sqNorm u * (‖A‖ ^ 2 * sqNorm v) := mul_le_mul_of_nonneg_left h2 hu
    _ = ‖A‖ ^ 2 * sqNorm u * sqNorm v := by ring

/-- Lemma R, relaxed coefficients, first orientation: `u ⟂ b`, `v ⟂ a ⊙ a`. -/
theorem relaxed_mixed_lower_bound (a b u v : V3) (l m : ℝ)
    (hu : inner3 u b = 0) (hv : inner3 (sqv a) v = 0) :
    (inner3 u v - coordSum u * coordSum v / 3) ^ 2 ≤
      ‖target - relaxedPera a b l m‖ ^ 2 * sqNorm u * sqNorm v := by
  have h := bilinear_sq_le_opNorm (target - relaxedPera a b l m) u v
  rw [Matrix.sub_mulVec, inner3_sub, inner3_target, relaxedPera_bilinear, hu, hv] at h
  simpa using h

/-- Lemma R, relaxed coefficients, second orientation: `u ⟂ b ⊙ b`, `v ⟂ a`. -/
theorem relaxed_mixed_lower_bound_ca (a b u v : V3) (l m : ℝ)
    (hu : inner3 u (sqv b) = 0) (hv : inner3 a v = 0) :
    (inner3 u v - coordSum u * coordSum v / 3) ^ 2 ≤
      ‖target - relaxedPera a b l m‖ ^ 2 * sqNorm u * sqNorm v := by
  have h := bilinear_sq_le_opNorm (target - relaxedPera a b l m) u v
  rw [Matrix.sub_mulVec, inner3_sub, inner3_target, relaxedPera_bilinear, hu, hv] at h
  simpa using h

/-- Lemma R for PERA itself, `u ⟂ b`, `v ⟂ a ⊙ a`. -/
theorem pera_mixed_lower_bound (a b u v : V3) (h : ℝ)
    (hu : inner3 u b = 0) (hv : inner3 (sqv a) v = 0) :
    (inner3 u v - coordSum u * coordSum v / 3) ^ 2 ≤
      ‖target - pera a b h‖ ^ 2 * sqNorm u * sqNorm v := by
  rw [pera_eq_relaxedPera]
  exact relaxed_mixed_lower_bound a b u v 1 h hu hv

/-- Lemma R for PERA itself, `u ⟂ b ⊙ b`, `v ⟂ a`. -/
theorem pera_mixed_lower_bound_ca (a b u v : V3) (h : ℝ)
    (hu : inner3 u (sqv b) = 0) (hv : inner3 a v = 0) :
    (inner3 u v - coordSum u * coordSum v / 3) ^ 2 ≤
      ‖target - pera a b h‖ ^ 2 * sqNorm u * sqNorm v := by
  rw [pera_eq_relaxedPera]
  exact relaxed_mixed_lower_bound_ca a b u v 1 h hu hv

/-- Lemma K, right kernel: `v ⟂ a` and `v ⟂ a ⊙ a` give `M v = 0`. -/
theorem relaxed_right_kernel_lower_bound (a b v : V3) (l m : ℝ)
    (ha : inner3 a v = 0) (hd : inner3 (sqv a) v = 0) :
    sqNorm v - coordSum v ^ 2 / 3 ≤ ‖target - relaxedPera a b l m‖ ^ 2 * sqNorm v := by
  have hk : relaxedPera a b l m *ᵥ v = 0 := by
    funext i
    simp [inner3, sqv, relaxedPera, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at ha hd ⊢
    linear_combination (l * b i) * ha + (m * b i ^ 2) * hd
  have h := sqNorm_mulVec_le (target - relaxedPera a b l m) v
  rw [Matrix.sub_mulVec, hk, sub_zero, target_sqNorm] at h
  exact h

/-- Lemma K, left kernel: `w ⟂ b` and `w ⟂ b ⊙ b` give `wᵀ M = 0`. -/
theorem relaxed_left_kernel_lower_bound (a b w : V3) (l m : ℝ)
    (hb : inner3 w b = 0) (hc : inner3 w (sqv b) = 0) :
    sqNorm w - coordSum w ^ 2 / 3 ≤ ‖target - relaxedPera a b l m‖ ^ 2 * sqNorm w := by
  have h := bilinear_sq_le_opNorm (target - relaxedPera a b l m) w (target *ᵥ w)
  rw [Matrix.sub_mulVec, inner3_sub, relaxedPera_bilinear, hb, hc, Matrix.mulVec_mulVec,
    target_mul_self, inner3_target, inner3_self, target_sqNorm] at h
  have hq : 0 ≤ sqNorm w - coordSum w ^ 2 / 3 := by
    have := sqNorm_nonneg (target *ᵥ w)
    rwa [target_sqNorm] at this
  have hE := sq_nonneg ‖target - relaxedPera a b l m‖
  have hw := sqNorm_nonneg w
  have h' : (sqNorm w - coordSum w ^ 2 / 3) * (sqNorm w - coordSum w ^ 2 / 3) ≤
      (‖target - relaxedPera a b l m‖ ^ 2 * sqNorm w) * (sqNorm w - coordSum w ^ 2 / 3) := by
    have e : sqNorm w - coordSum w * coordSum w / 3 - (l * 0 * inner3 a (target *ᵥ w) +
        m * 0 * inner3 (sqv a) (target *ᵥ w)) = sqNorm w - coordSum w ^ 2 / 3 := by ring
    rw [e] at h
    nlinarith [h]
  rcases hq.lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_right h' hpos
  · rw [← hzero]
    exact mul_nonneg hE hw

theorem pera_right_kernel_lower_bound (a b v : V3) (h : ℝ)
    (ha : inner3 a v = 0) (hd : inner3 (sqv a) v = 0) :
    sqNorm v - coordSum v ^ 2 / 3 ≤ ‖target - pera a b h‖ ^ 2 * sqNorm v := by
  rw [pera_eq_relaxedPera]
  exact relaxed_right_kernel_lower_bound a b v 1 h ha hd

theorem pera_left_kernel_lower_bound (a b w : V3) (h : ℝ)
    (hb : inner3 w b = 0) (hc : inner3 w (sqv b) = 0) :
    sqNorm w - coordSum w ^ 2 / 3 ≤ ‖target - pera a b h‖ ^ 2 * sqNorm w := by
  rw [pera_eq_relaxedPera]
  exact relaxed_left_kernel_lower_bound a b w 1 h hb hc


/-! ## Kernel bounds in terms of `a` and `b` alone -/

lemma inner3_eq_dot3 (x y : V3) : inner3 x y = dot3 x y := by
  simp [inner3, dot3, Fin.sum_univ_succ]
  ring

/-- If `v ⟂ d`, then `(Σv)² ‖d‖² ≤ (3‖d‖² - (Σd)²) ‖v‖²` (Cauchy-Schwarz against the
projection of `(1,1,1)` onto `d⊥`). -/
lemma coordSum_sq_le_of_orth (d v : V3) (hv : inner3 d v = 0) :
    coordSum v ^ 2 * sqNorm d ≤ (3 * sqNorm d - coordSum d ^ 2) * sqNorm v := by
  set D := sqNorm d
  set t := coordSum d
  let x : V3 := fun i => D - t * d i
  have hx : inner3 x v = D * coordSum v := by
    simp only [inner3, x, coordSum] at hv ⊢
    linear_combination (-t) * hv
  have hxx : sqNorm x = D * (3 * D - t ^ 2) := by
    simp only [sqNorm, x, D, t, coordSum]
    ring
  have hcs := inner3_sq_le x v
  rw [hx, hxx] at hcs
  have hD : 0 ≤ D := sqNorm_nonneg d
  rcases hD.lt_or_eq with hpos | hzero
  · have : D * (coordSum v ^ 2 * D) ≤ D * ((3 * D - t ^ 2) * sqNorm v) := by nlinarith
    exact le_of_mul_le_mul_left this hpos
  · have hd : ∀ i, d i = 0 := by
      intro i
      have h0 := sq_nonneg (d 0)
      have h1 := sq_nonneg (d 1)
      have h2 := sq_nonneg (d 2)
      have hz : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 0 := by rw [hzero]; rfl
      fin_cases i <;> simp <;> nlinarith
    have ht : t = 0 := by simp [t, coordSum, hd]
    rw [← hzero, ht]
    simp

/-- Lemma K with the kernel vector eliminated:
`(Σ aᵢ²)² ≤ 3 ‖P - M‖² Σ aᵢ⁴` for every `a`, `b`, `l`, `m`. -/
theorem relaxed_right_kernel_rho_bound (a b : V3) (l m : ℝ) :
    coordSum (sqv a) ^ 2 ≤ 3 * ‖target - relaxedPera a b l m‖ ^ 2 * sqNorm (sqv a) := by
  have hE := sq_nonneg ‖target - relaxedPera a b l m‖
  by_cases ha : a = 0
  · have : coordSum (sqv a) = 0 := by simp [ha, coordSum, sqv]
    rw [this]
    have := sqNorm_nonneg (sqv a)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · obtain ⟨v, hv0, hav, hdv⟩ := exists_common_orthogonal a (sqv a) ha
    rw [← inner3_eq_dot3] at hav hdv
    have hK := relaxed_right_kernel_lower_bound a b v l m hav hdv
    have hC := coordSum_sq_le_of_orth (sqv a) v hdv
    have hv := sqNorm_pos hv0
    have hD := sqNorm_nonneg (sqv a)
    have key : sqNorm v * coordSum (sqv a) ^ 2 ≤
        sqNorm v * (3 * ‖target - relaxedPera a b l m‖ ^ 2 * sqNorm (sqv a)) := by
      nlinarith [mul_le_mul_of_nonneg_right hK hD]
    exact le_of_mul_le_mul_left key hv

/-- Left-kernel analogue: `(Σ bᵢ²)² ≤ 3 ‖P - M‖² Σ bᵢ⁴`. -/
theorem relaxed_left_kernel_rho_bound (a b : V3) (l m : ℝ) :
    coordSum (sqv b) ^ 2 ≤ 3 * ‖target - relaxedPera a b l m‖ ^ 2 * sqNorm (sqv b) := by
  have hE := sq_nonneg ‖target - relaxedPera a b l m‖
  by_cases hb : b = 0
  · have : coordSum (sqv b) = 0 := by simp [hb, coordSum, sqv]
    rw [this]
    have := sqNorm_nonneg (sqv b)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · obtain ⟨w, hw0, hbw, hcw⟩ := exists_common_orthogonal b (sqv b) hb
    rw [← inner3_eq_dot3] at hbw hcw
    have hbw' : inner3 w b = 0 := by rw [← hbw]; simp [inner3]; ring
    have hcw' : inner3 w (sqv b) = 0 := by rw [← hcw]; simp [inner3]; ring
    have hK := relaxed_left_kernel_lower_bound a b w l m hbw' hcw'
    have hC := coordSum_sq_le_of_orth (sqv b) w hcw
    have hw := sqNorm_pos hw0
    have hD := sqNorm_nonneg (sqv b)
    have key : sqNorm w * coordSum (sqv b) ^ 2 ≤
        sqNorm w * (3 * ‖target - relaxedPera a b l m‖ ^ 2 * sqNorm (sqv b)) := by
      nlinarith [mul_le_mul_of_nonneg_right hK hD]
    exact le_of_mul_le_mul_left key hw


/-! ## An explicit lower bound `29/50 = 0.58 > 1/√3`

Proof outline. Put `E = ‖P - M‖` and suppose `E² < (29/50)²`.

1. The kernel bounds give `(Σaᵢ²)² ≤ 3E² Σaᵢ⁴` and `(Σbᵢ²)² ≤ 3E² Σbᵢ⁴`. With
   `3E² < 2523/2500` this forces `a` and `b` to lie close to coordinate axes:
   every coordinate other than the dominant one has `xₚ² ≤ ‖x‖²/200`.
2. Pick an index `k` that is dominant for neither `a` nor `b`, and test Lemma R with
   `u = ‖b‖² e_k - b_k b` (so `u ⟂ b`) and `v = ‖d‖² e_k - d_k d` (so `v ⟂ d`).
   Then `uᵀPv ≥ (29/50)‖b‖²‖d‖² ≥ (29/50)‖u‖‖v‖`, a contradiction.

(`a = 0` or `b = 0` gives `M = 0`; then the test vector `(1,-1,0)` shows `E ≥ 1`.)
-/

/-- Scalar pigeonhole step. -/
lemma nondominant_scalar {X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hXY : Y ≤ X) (hXZ : Z ≤ X)
    (hS : (X + Y + Z) ^ 2 ≤ (2523 / 2500 : ℝ) * (X ^ 2 + Y ^ 2 + Z ^ 2)) :
    Y ≤ (X + Y + Z) / 200 := by
  set T := X + Y + Z with hT
  have hsq : X ^ 2 + Y ^ 2 + Z ^ 2 ≤ T ^ 2 := by nlinarith [mul_nonneg hX hY, mul_nonneg hX hZ, mul_nonneg hY hZ]
  have hpair : X * Y + X * Z + Y * Z ≤ (23 / 5000 : ℝ) * T ^ 2 := by nlinarith
  have hXY' : X * Y ≤ (23 / 5000 : ℝ) * T ^ 2 := by nlinarith [mul_nonneg hX hZ, mul_nonneg hY hZ]
  have hXZ' : X * Z ≤ (23 / 5000 : ℝ) * T ^ 2 := by nlinarith [mul_nonneg hX hY, mul_nonneg hY hZ]
  have hX3 : T ≤ 3 * X := by linarith
  have hY1 : Y ≤ (69 / 5000 : ℝ) * T := by
    rcases (le_or_gt T 0) with h | h
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left hX3 hY]
  have hZ1 : Z ≤ (69 / 5000 : ℝ) * T := by
    rcases (le_or_gt T 0) with h | h
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left hX3 hZ]
  have hXbig : (4862 / 5000 : ℝ) * T ≤ X := by linarith
  rcases (le_or_gt T 0) with h | h
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hXbig hY]

/-- Scalar core of the axis test pair. -/
lemma axis_core_scalar {B D β δ σ τ g : ℝ} (hB : 0 < B) (hD : 0 < D)
    (hβ : β ^ 2 ≤ B / 200) (hδ : δ ^ 2 ≤ D / 39000)
    (hg : g ^ 2 ≤ B * D) (hσ : σ ^ 2 ≤ 3 * B) (hτ : τ ^ 2 ≤ 3 * D) :
    (29 / 50 : ℝ) * (B * D) ≤
      2 / 3 * (B * D) - B * δ ^ 2 - D * β ^ 2 + β * δ * g +
        (B * (δ * τ) + D * (β * σ) - (β * σ) * (δ * τ)) / 3 := by
  have hB0 := hB.le
  have hD0 := hD.le
  have h1 : (β * σ) ^ 2 ≤ ((49 / 400 : ℝ) * B) ^ 2 := by
    have := mul_le_mul hβ hσ (sq_nonneg σ) (by positivity)
    nlinarith
  have h2 : (δ * τ) ^ 2 ≤ ((11 / 1250 : ℝ) * D) ^ 2 := by
    have := mul_le_mul hδ hτ (sq_nonneg τ) (by positivity)
    nlinarith
  have h3 : (β * δ * g) ^ 2 ≤ ((1 / 2500 : ℝ) * (B * D)) ^ 2 := by
    have h12 := mul_le_mul hβ hδ (sq_nonneg δ) (by positivity)
    have := mul_le_mul h12 hg (sq_nonneg g) (by positivity)
    nlinarith
  obtain ⟨h1l, h1u⟩ := abs_le_of_sq_le_sq' h1 (by positivity)
  obtain ⟨h2l, h2u⟩ := abs_le_of_sq_le_sq' h2 (by positivity)
  obtain ⟨h3l, -⟩ := abs_le_of_sq_le_sq' h3 (by positivity)
  have e1 : -((49 / 400 : ℝ) * B) * D ≤ D * (β * σ) := by nlinarith
  have e2 : -((11 / 1250 : ℝ) * D) * B ≤ B * (δ * τ) := by nlinarith
  have e3 : (β * σ) * (δ * τ) ≤ ((49 / 400 : ℝ) * B) * ((11 / 1250 : ℝ) * D) := by
    have ha : |β * σ| ≤ (49 / 400 : ℝ) * B := abs_le.mpr ⟨h1l, h1u⟩
    have hb : |δ * τ| ≤ (11 / 1250 : ℝ) * D := abs_le.mpr ⟨h2l, h2u⟩
    calc (β * σ) * (δ * τ) ≤ |(β * σ) * (δ * τ)| := le_abs_self _
      _ = |β * σ| * |δ * τ| := abs_mul _ _
      _ ≤ ((49 / 400 : ℝ) * B) * ((11 / 1250 : ℝ) * D) :=
          mul_le_mul ha hb (abs_nonneg _) (by positivity)
  have e4 : B * δ ^ 2 ≤ B * (D / 39000) := mul_le_mul_of_nonneg_left hδ hB0
  have e5 : D * β ^ 2 ≤ D * (B / 200) := mul_le_mul_of_nonneg_left hβ hD0
  nlinarith [mul_pos hB hD]

/-- Some coordinate has the largest square. -/
lemma exists_dominant (x : V3) : ∃ i : Fin 3, ∀ p, x p ^ 2 ≤ x i ^ 2 := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun p => x p ^ 2) Finset.univ_nonempty
  exact ⟨i, fun p => hi p (Finset.mem_univ p)⟩

lemma exists_third : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide

/-- A vector close to a coordinate axis (in the `ρ` sense) has small non-dominant
coordinates. -/
lemma nondominant_small (x : V3) (i p : Fin 3) (hpi : p ≠ i)
    (hdom : ∀ q, x q ^ 2 ≤ x i ^ 2)
    (hrho : coordSum (sqv x) ^ 2 ≤ (2523 / 2500 : ℝ) * sqNorm (sqv x)) :
    x p ^ 2 ≤ coordSum (sqv x) / 200 := by
  have h0 := hdom 0
  have h1 := hdom 1
  have h2 := hdom 2
  have s0 := sq_nonneg (x 0)
  have s1 := sq_nonneg (x 1)
  have s2 := sq_nonneg (x 2)
  simp only [coordSum, sqNorm, sqv] at hrho ⊢
  fin_cases i <;> fin_cases p <;> simp at hpi h0 h1 h2 ⊢
  · have := nondominant_scalar (X := x 0 ^ 2) (Y := x 1 ^ 2) (Z := x 2 ^ 2) s0 s1 s2 h1 h2
      (by linarith [hrho])
    linarith
  · have := nondominant_scalar (X := x 0 ^ 2) (Y := x 2 ^ 2) (Z := x 1 ^ 2) s0 s2 s1 h2 h1
      (by linarith [hrho])
    linarith
  · have := nondominant_scalar (X := x 1 ^ 2) (Y := x 0 ^ 2) (Z := x 2 ^ 2) s1 s0 s2 h0 h2
      (by linarith [hrho])
    linarith
  · have := nondominant_scalar (X := x 1 ^ 2) (Y := x 2 ^ 2) (Z := x 0 ^ 2) s1 s2 s0 h2 h0
      (by linarith [hrho])
    linarith
  · have := nondominant_scalar (X := x 2 ^ 2) (Y := x 0 ^ 2) (Z := x 1 ^ 2) s2 s0 s1 h0 h1
      (by linarith [hrho])
    linarith
  · have := nondominant_scalar (X := x 2 ^ 2) (Y := x 1 ^ 2) (Z := x 0 ^ 2) s2 s1 s0 h1 h0
      (by linarith [hrho])
    linarith

/-- The projection of `‖x‖² e_k` onto `x⊥`, scaled: `‖x‖² e_k - x_k x`. -/
def axisVec (x : V3) (k : Fin 3) : V3 :=
  fun i => sqNorm x * (if i = k then 1 else 0) - x k * x i

lemma axisVec_orth_left (x : V3) (k : Fin 3) : inner3 (axisVec x k) x = 0 := by
  fin_cases k <;> simp [axisVec, inner3, sqNorm] <;> ring

lemma axisVec_orth_right (x : V3) (k : Fin 3) : inner3 x (axisVec x k) = 0 := by
  fin_cases k <;> simp [axisVec, inner3, sqNorm] <;> ring

lemma axisVec_sqNorm (x : V3) (k : Fin 3) :
    sqNorm (axisVec x k) = sqNorm x * (sqNorm x - x k ^ 2) := by
  fin_cases k <;> simp [axisVec, sqNorm] <;> ring

lemma axisVec_form (b d : V3) (k : Fin 3) :
    inner3 (axisVec b k) (axisVec d k) -
        coordSum (axisVec b k) * coordSum (axisVec d k) / 3 =
      2 / 3 * (sqNorm b * sqNorm d) - sqNorm b * d k ^ 2 - sqNorm d * b k ^ 2 +
        b k * d k * inner3 b d +
        (sqNorm b * (d k * coordSum d) + sqNorm d * (b k * coordSum b) -
          (b k * coordSum b) * (d k * coordSum d)) / 3 := by
  fin_cases k <;> simp [axisVec, inner3, sqNorm, coordSum] <;> ring

lemma axisVec_sqNorm_le (x : V3) (k : Fin 3) : sqNorm (axisVec x k) ≤ sqNorm x ^ 2 := by
  rw [axisVec_sqNorm]
  have := sqNorm_nonneg x
  nlinarith [sq_nonneg (x k)]

lemma coordSum_sq_le (x : V3) : coordSum x ^ 2 ≤ 3 * sqNorm x := by
  simp only [coordSum, sqNorm]
  nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]

/-- Lemma R with the axis test pair: if `b_k` and `d_k` are small, `E ≥ 29/50`. -/
theorem relaxed_axis_test (a b : V3) (l m : ℝ) (k : Fin 3)
    (hB : 0 < sqNorm b) (hD : 0 < sqNorm (sqv a))
    (hbk : b k ^ 2 ≤ sqNorm b / 200) (hdk : sqv a k ^ 2 ≤ sqNorm (sqv a) / 39000) :
    (29 / 50 : ℝ) ^ 2 ≤ ‖target - relaxedPera a b l m‖ ^ 2 := by
  have hR := relaxed_mixed_lower_bound a b (axisVec b k) (axisVec (sqv a) k) l m
    (axisVec_orth_left b k) (axisVec_orth_right (sqv a) k)
  rw [axisVec_form] at hR
  have hcore := axis_core_scalar (g := inner3 b (sqv a)) (σ := coordSum b)
    (τ := coordSum (sqv a)) hB hD hbk hdk (inner3_sq_le b (sqv a)) (coordSum_sq_le b)
    (coordSum_sq_le (sqv a))
  set t := 2 / 3 * (sqNorm b * sqNorm (sqv a)) - sqNorm b * sqv a k ^ 2 -
      sqNorm (sqv a) * b k ^ 2 + b k * sqv a k * inner3 b (sqv a) +
      (sqNorm b * (sqv a k * coordSum (sqv a)) + sqNorm (sqv a) * (b k * coordSum b) -
        b k * coordSum b * (sqv a k * coordSum (sqv a))) / 3 with ht
  set E2 := ‖target - relaxedPera a b l m‖ ^ 2
  have hE2 : 0 ≤ E2 := sq_nonneg _
  have hu := axisVec_sqNorm_le b k
  have hv := axisVec_sqNorm_le (sqv a) k
  have hu0 := sqNorm_nonneg (axisVec b k)
  have hv0 := sqNorm_nonneg (axisVec (sqv a) k)
  set X := sqNorm b * sqNorm (sqv a)
  have hX : 0 < X := mul_pos hB hD
  have huv : sqNorm (axisVec b k) * sqNorm (axisVec (sqv a) k) ≤ X ^ 2 := by
    calc sqNorm (axisVec b k) * sqNorm (axisVec (sqv a) k)
        ≤ sqNorm b ^ 2 * sqNorm (sqv a) ^ 2 := mul_le_mul hu hv hv0 (sq_nonneg _)
      _ = X ^ 2 := by ring
  have h1 : t ^ 2 ≤ E2 * X ^ 2 := by
    calc t ^ 2 ≤ E2 * sqNorm (axisVec b k) * sqNorm (axisVec (sqv a) k) := hR
      _ = E2 * (sqNorm (axisVec b k) * sqNorm (axisVec (sqv a) k)) := by ring
      _ ≤ E2 * X ^ 2 := mul_le_mul_of_nonneg_left huv hE2
  have h2 : ((29 / 50 : ℝ) * X) ^ 2 ≤ t ^ 2 := by
    have h0 : 0 ≤ (29 / 50 : ℝ) * X := by positivity
    exact pow_le_pow_left₀ h0 hcore 2
  have h3 : (29 / 50 : ℝ) ^ 2 * X ^ 2 ≤ E2 * X ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right h3 (by positivity)

lemma coordSum_sqv (x : V3) : coordSum (sqv x) = sqNorm x := by
  simp [coordSum, sqv, sqNorm]

lemma sqv_ne_zero {x : V3} (hx : x ≠ 0) : sqv x ≠ 0 := by
  intro h
  apply hx
  funext i
  have := congrFun h i
  simpa [sqv] using this

/-- **Main lower bound** (relaxed coefficients): `‖P - l b aᵀ - m (b⊙b)(a⊙a)ᵀ‖ ≥ 29/50`. -/
theorem relaxed_error_sq_ge (a b : V3) (l m : ℝ) :
    (29 / 50 : ℝ) ^ 2 ≤ ‖target - relaxedPera a b l m‖ ^ 2 := by
  by_contra hlt
  push_neg at hlt
  set E2 := ‖target - relaxedPera a b l m‖ ^ 2 with hE2def
  have hE2 : 0 ≤ E2 := sq_nonneg _
  by_cases ha : a = 0
  · have hK := relaxed_right_kernel_lower_bound a b ![1, -1, 0] l m
      (by simp [ha, inner3]) (by simp [ha, inner3, sqv])
    simp [sqNorm, coordSum] at hK
    nlinarith
  by_cases hb : b = 0
  · have hK := relaxed_left_kernel_lower_bound a b ![1, -1, 0] l m
      (by simp [hb, inner3]) (by simp [hb, inner3, sqv])
    simp [sqNorm, coordSum] at hK
    nlinarith
  have hB : 0 < sqNorm b := sqNorm_pos hb
  have hD : 0 < sqNorm (sqv a) := sqNorm_pos (sqv_ne_zero ha)
  have hC : 0 < sqNorm (sqv b) := sqNorm_pos (sqv_ne_zero hb)
  have hra := relaxed_right_kernel_rho_bound a b l m
  have hrb := relaxed_left_kernel_rho_bound a b l m
  have hra' : coordSum (sqv a) ^ 2 ≤ (2523 / 2500 : ℝ) * sqNorm (sqv a) := by
    have : 3 * E2 * sqNorm (sqv a) ≤ (2523 / 2500 : ℝ) * sqNorm (sqv a) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hD.le
    linarith
  have hrb' : coordSum (sqv b) ^ 2 ≤ (2523 / 2500 : ℝ) * sqNorm (sqv b) := by
    have : 3 * E2 * sqNorm (sqv b) ≤ (2523 / 2500 : ℝ) * sqNorm (sqv b) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hC.le
    linarith
  obtain ⟨i, hi⟩ := exists_dominant a
  obtain ⟨j, hj⟩ := exists_dominant b
  obtain ⟨k, hki, hkj⟩ := exists_third i j
  have hak := nondominant_small a i k hki hi hra'
  have hbk := nondominant_small b j k hkj hj hrb'
  rw [coordSum_sqv] at hbk
  have hdk : sqv a k ^ 2 ≤ sqNorm (sqv a) / 39000 := by
    have hak0 : 0 ≤ a k ^ 2 := sq_nonneg _
    have hsq : (a k ^ 2) ^ 2 ≤ (coordSum (sqv a) / 200) ^ 2 := pow_le_pow_left₀ hak0 hak 2
    have : sqv a k = a k ^ 2 := rfl
    rw [this]
    nlinarith
  have := relaxed_axis_test a b l m k hB hD hbk hdk
  linarith

theorem relaxed_error_ge (a b : V3) (l m : ℝ) :
    (29 / 50 : ℝ) ≤ ‖target - relaxedPera a b l m‖ :=
  (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp (relaxed_error_sq_ge a b l m)

/-- Every PERA error is at least `29/50 = 0.58`. -/
theorem pera_error_lower_bound_058 (a b : V3) (h : ℝ) :
    (29 / 50 : ℝ) ≤ ‖target - pera a b h‖ := by
  rw [pera_eq_relaxedPera]
  exact relaxed_error_ge a b 1 h

/-- The optimal PERA error is at least `0.58`. -/
theorem improved_optimal_error_lower_bound : (29 / 50 : ℝ) ≤ sInf errorSet := by
  apply le_csInf errorSet_nonempty
  rintro e ⟨a, b, h, rfl⟩
  exact pera_error_lower_bound_058 a b h

/-- The new lower constant is strictly above the earlier `1/√3`. -/
theorem previous_lower_bound_lt_new :
    1 / Real.sqrt 3 < (29 / 50 : ℝ) := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := by
    rw [Real.sq_sqrt]
    norm_num
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_iff₀ hpos]
  nlinarith

/-- Current certified interval for the optimal PERA error. -/
theorem certified_error_interval_058 :
    (29 / 50 : ℝ) ≤ sInf errorSet ∧ sInf errorSet ≤ (6511 / 10000 : ℝ) :=
  ⟨improved_optimal_error_lower_bound, improved_optimal_error_upper_bound⟩

end
end PeraVerification
