import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.Matrix
import PeraVerification.ImprovedLowerBound

/-!
# Polynomial forms of the rank-one test bounds, symmetry reductions, and an SOS template

Notation: `E = ‖P - M‖` with `P = target` and `M = relaxedPera a b l m = l b aᵀ + m c dᵀ`,
`c = b ⊙ b`, `d = a ⊙ a`. Every bound below has the shape `F ≤ E² G` with `G ≥ 0`, where
`F` and `G` are explicit polynomials in the coordinates of `a`, `b` (and free test vectors).
No normalisation of `a`, `b` is assumed anywhere.

* `R1` (`u ⟂ b`, `v ⟂ d`): `form3 u v ^ 2 ≤ 9 E² ‖u‖² ‖v‖²`, where `form3 u v = 3 uᵀ P v`.
* `R2` (`u ⟂ c`, `v ⟂ a`): the same inequality.
* `K_right` (`v = a × d`): `3‖v‖² - (Σv)² ≤ 3 E² ‖v‖²`.
* `K_left` (`w = b × c`): `3‖w‖² - (Σw)² ≤ 3 E² ‖w‖²`.

Closed-form polynomial test vectors: `perpPart x y = ‖x‖² y - (x·y) x` (orthogonal to `x`,
squared norm `‖x‖² (‖x‖²‖y‖² - (x·y)²)`) and `cross x y` (orthogonal to `x` and `y`).

Symmetries (all exact, for the relaxed family with free `l`, `m`): simultaneous coordinate
permutation, independent scaling (including sign) of `a` and `b`, and transposition `a ↔ b`.
`reduce_to_normalized` packages them: to prove `c ≤ E` everywhere it suffices to prove it for
`a = (1, a₁, a₂)` with `|a₂| ≤ |a₁| ≤ 1` and `b` with some `b_j = 1`, all `|b_k| ≤ 1`.

`sos_template` / `four_bound_template`: if `Σ λᵢ (Fᵢ - c² Gᵢ) > 0` with `λᵢ ≥ 0`, then `E² > c²`.
-/

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix WithLp

namespace PeraVerification

noncomputable section

/-! ## Basic polynomial objects -/

/-- Squared spectral error of the relaxed family. -/
def errSq (a b : V3) (l m : ℝ) : ℝ := ‖target - relaxedPera a b l m‖ ^ 2

/-- Cross product on `V3`. -/
def cross (x y : V3) : V3 :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- `‖x‖² y - (x·y) x`, the projection of `y` onto `x⊥` scaled by `‖x‖²`. -/
def perpPart (x y : V3) : V3 := fun i => sqNorm x * y i - inner3 x y * x i

/-- Three times the bilinear form of `P`: `form3 u v = 3 uᵀ P v = 3 u·v - (Σu)(Σv)`. -/
def form3 (u v : V3) : ℝ := 3 * inner3 u v - coordSum u * coordSum v

lemma inner3_comm (x y : V3) : inner3 x y = inner3 y x := by
  simp only [inner3]; ring

lemma inner3_perpPart (x y : V3) : inner3 x (perpPart x y) = 0 := by
  simp only [inner3, perpPart, sqNorm]; ring

lemma inner3_perpPart' (x y : V3) : inner3 (perpPart x y) x = 0 := by
  rw [inner3_comm]; exact inner3_perpPart x y

lemma sqNorm_perpPart (x y : V3) :
    sqNorm (perpPart x y) = sqNorm x * (sqNorm x * sqNorm y - inner3 x y ^ 2) := by
  simp only [sqNorm, perpPart, inner3]; ring

lemma sqNorm_cross (x y : V3) :
    sqNorm (cross x y) = sqNorm x * sqNorm y - inner3 x y ^ 2 := by
  simp only [sqNorm, cross, inner3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

lemma sqNorm_perpPart_eq_cross (x y : V3) :
    sqNorm (perpPart x y) = sqNorm x * sqNorm (cross x y) := by
  rw [sqNorm_perpPart, sqNorm_cross]

lemma inner3_cross_left (x y : V3) : inner3 x (cross x y) = 0 := by
  simp only [inner3, cross, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

lemma inner3_cross_right (x y : V3) : inner3 y (cross x y) = 0 := by
  simp only [inner3, cross, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

lemma form3_eq (u v : V3) :
    form3 u v = 3 * (inner3 u v - coordSum u * coordSum v / 3) := by
  simp only [form3]; ring

lemma errSq_nonneg (a b : V3) (l m : ℝ) : 0 ≤ errSq a b l m := sq_nonneg _

/-! ## The four bounds in polynomial form -/

/-- **R1**, general test vectors: `u ⟂ b`, `v ⟂ a ⊙ a`. -/
theorem R1_bound (a b u v : V3) (l m : ℝ) (hu : inner3 u b = 0) (hv : inner3 (sqv a) v = 0) :
    form3 u v ^ 2 ≤ errSq a b l m * (9 * sqNorm u * sqNorm v) := by
  have h := relaxed_mixed_lower_bound a b u v l m hu hv
  rw [form3_eq, errSq]
  nlinarith [h]

/-- **R2**, general test vectors: `u ⟂ b ⊙ b`, `v ⟂ a`. -/
theorem R2_bound (a b u v : V3) (l m : ℝ) (hu : inner3 u (sqv b) = 0) (hv : inner3 a v = 0) :
    form3 u v ^ 2 ≤ errSq a b l m * (9 * sqNorm u * sqNorm v) := by
  have h := relaxed_mixed_lower_bound_ca a b u v l m hu hv
  rw [form3_eq, errSq]
  nlinarith [h]

/-- **R1** with the closed-form test vectors `u = ‖b‖² x - (b·x) b`, `v = ‖d‖² y - (d·y) d`,
for arbitrary (e.g. polynomial in `a`, `b`) `x`, `y`. -/
theorem R1_perp (a b x y : V3) (l m : ℝ) :
    form3 (perpPart b x) (perpPart (sqv a) y) ^ 2 ≤
      errSq a b l m * (9 * (sqNorm b * (sqNorm b * sqNorm x - inner3 b x ^ 2)) *
        (sqNorm (sqv a) * (sqNorm (sqv a) * sqNorm y - inner3 (sqv a) y ^ 2))) := by
  rw [← sqNorm_perpPart, ← sqNorm_perpPart]
  exact R1_bound a b _ _ l m (inner3_perpPart' b x) (inner3_perpPart (sqv a) y)

/-- **R2** with closed-form test vectors `u = ‖c‖² x - (c·x) c`, `v = ‖a‖² y - (a·y) a`. -/
theorem R2_perp (a b x y : V3) (l m : ℝ) :
    form3 (perpPart (sqv b) x) (perpPart a y) ^ 2 ≤
      errSq a b l m * (9 * (sqNorm (sqv b) * (sqNorm (sqv b) * sqNorm x - inner3 (sqv b) x ^ 2)) *
        (sqNorm a * (sqNorm a * sqNorm y - inner3 a y ^ 2))) := by
  rw [← sqNorm_perpPart, ← sqNorm_perpPart]
  exact R2_bound a b _ _ l m (inner3_perpPart' (sqv b) x) (inner3_perpPart a y)

/-- **R1** with cross-product test vectors `u = b × x`, `v = d × y`. -/
theorem R1_cross (a b x y : V3) (l m : ℝ) :
    form3 (cross b x) (cross (sqv a) y) ^ 2 ≤
      errSq a b l m * (9 * (sqNorm b * sqNorm x - inner3 b x ^ 2) *
        (sqNorm (sqv a) * sqNorm y - inner3 (sqv a) y ^ 2)) := by
  rw [← sqNorm_cross, ← sqNorm_cross]
  refine R1_bound a b _ _ l m ?_ (inner3_cross_left _ _)
  rw [inner3_comm]; exact inner3_cross_left _ _

/-- **R2** with cross-product test vectors `u = c × x`, `v = a × y`. -/
theorem R2_cross (a b x y : V3) (l m : ℝ) :
    form3 (cross (sqv b) x) (cross a y) ^ 2 ≤
      errSq a b l m * (9 * (sqNorm (sqv b) * sqNorm x - inner3 (sqv b) x ^ 2) *
        (sqNorm a * sqNorm y - inner3 a y ^ 2)) := by
  rw [← sqNorm_cross, ← sqNorm_cross]
  refine R2_bound a b _ _ l m ?_ (inner3_cross_left _ _)
  rw [inner3_comm]; exact inner3_cross_left _ _

/-- **K_right** with `v = a × (a ⊙ a)`: `3‖v‖² - (Σv)² ≤ E² · 3‖v‖²`. -/
theorem K_right (a b : V3) (l m : ℝ) :
    3 * sqNorm (cross a (sqv a)) - coordSum (cross a (sqv a)) ^ 2 ≤
      errSq a b l m * (3 * sqNorm (cross a (sqv a))) := by
  have h := relaxed_right_kernel_lower_bound a b (cross a (sqv a)) l m
    (inner3_cross_left _ _) (inner3_cross_right _ _)
  rw [errSq]; nlinarith [h]

/-- **K_left** with `w = b × (b ⊙ b)`: `3‖w‖² - (Σw)² ≤ E² · 3‖w‖²`. -/
theorem K_left (a b : V3) (l m : ℝ) :
    3 * sqNorm (cross b (sqv b)) - coordSum (cross b (sqv b)) ^ 2 ≤
      errSq a b l m * (3 * sqNorm (cross b (sqv b))) := by
  have h := relaxed_left_kernel_lower_bound a b (cross b (sqv b)) l m
    (by rw [inner3_comm]; exact inner3_cross_left _ _)
    (by rw [inner3_comm]; exact inner3_cross_right _ _)
  rw [errSq]; nlinarith [h]

/-! ## Named `F`/`G` pairs (bound `F ≤ E² G`, `G ≥ 0`) for the four bounds -/

def kRF (a : V3) : ℝ := 3 * sqNorm (cross a (sqv a)) - coordSum (cross a (sqv a)) ^ 2
def kRG (a : V3) : ℝ := 3 * sqNorm (cross a (sqv a))
def kLF (b : V3) : ℝ := 3 * sqNorm (cross b (sqv b)) - coordSum (cross b (sqv b)) ^ 2
def kLG (b : V3) : ℝ := 3 * sqNorm (cross b (sqv b))
/-- `R1` numerator with test-vector seeds `x`, `y` (`perpPart` form). -/
def r1F (a b x y : V3) : ℝ := form3 (perpPart b x) (perpPart (sqv a) y) ^ 2
def r1G (a b x y : V3) : ℝ := 9 * (sqNorm b * (sqNorm b * sqNorm x - inner3 b x ^ 2)) *
  (sqNorm (sqv a) * (sqNorm (sqv a) * sqNorm y - inner3 (sqv a) y ^ 2))
def r2F (a b x y : V3) : ℝ := form3 (perpPart (sqv b) x) (perpPart a y) ^ 2
def r2G (a b x y : V3) : ℝ := 9 * (sqNorm (sqv b) * (sqNorm (sqv b) * sqNorm x - inner3 (sqv b) x ^ 2)) *
  (sqNorm a * (sqNorm a * sqNorm y - inner3 a y ^ 2))

lemma kRG_nonneg (a : V3) : 0 ≤ kRG a := by unfold kRG; have := sqNorm_nonneg (cross a (sqv a)); linarith
lemma kLG_nonneg (b : V3) : 0 ≤ kLG b := by unfold kLG; have := sqNorm_nonneg (cross b (sqv b)); linarith
lemma r1G_nonneg (a b x y : V3) : 0 ≤ r1G a b x y := by
  unfold r1G; rw [← sqNorm_perpPart, ← sqNorm_perpPart]
  have := sqNorm_nonneg (perpPart b x); have := sqNorm_nonneg (perpPart (sqv a) y); positivity
lemma r2G_nonneg (a b x y : V3) : 0 ≤ r2G a b x y := by
  unfold r2G; rw [← sqNorm_perpPart, ← sqNorm_perpPart]
  have := sqNorm_nonneg (perpPart (sqv b) x); have := sqNorm_nonneg (perpPart a y); positivity

/-! ## SOS / Positivstellensatz template -/

/-- Generic template. If each `Fᵢ ≤ E² Gᵢ` with `Gᵢ ≥ 0`, the multipliers `λᵢ ≥ 0`, and
`Σ λᵢ (Fᵢ - c² Gᵢ) > 0`, then `c² < E²`. -/
theorem sos_template {n : ℕ} (E2 c2 : ℝ) (F G lam : Fin n → ℝ)
    (hFG : ∀ i, F i ≤ E2 * G i) (hG : ∀ i, 0 ≤ G i) (hlam : ∀ i, 0 ≤ lam i)
    (hpos : 0 < ∑ i, lam i * (F i - c2 * G i)) : c2 < E2 := by
  by_contra hle
  push_neg at hle
  have : ∑ i, lam i * (F i - c2 * G i) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    have h1 : F i - c2 * G i ≤ (E2 - c2) * G i := by linarith [hFG i]
    have h2 : (E2 - c2) * G i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (hG i)
    exact mul_nonpos_of_nonneg_of_nonpos (hlam i) (by linarith)
  linarith

/-- Non-strict variant: `Σ λᵢ (Fᵢ - c² Gᵢ) ≥ 0` and `Σ λᵢ Gᵢ > 0` give `c² ≤ E²`. -/
theorem sos_template_weak {n : ℕ} (E2 c2 : ℝ) (F G lam : Fin n → ℝ)
    (hFG : ∀ i, F i ≤ E2 * G i) (hlam : ∀ i, 0 ≤ lam i)
    (hnn : 0 ≤ ∑ i, lam i * (F i - c2 * G i)) (hden : 0 < ∑ i, lam i * G i) : c2 ≤ E2 := by
  have key : ∑ i, lam i * (F i - c2 * G i) ≤ (E2 - c2) * ∑ i, lam i * G i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have := mul_le_mul_of_nonneg_left (hFG i) (hlam i)
    nlinarith
  by_contra hlt
  push_neg at hlt
  nlinarith

/-- The template specialised to the four bounds `K_right`, `K_left`, `R1`, `R2`
(seeds `x₁ y₁` for `R1`, `x₂ y₂` for `R2`, all arbitrary — they may depend on `a`, `b`).
To use it: provide `λᵢ ≥ 0` (e.g. squares) and prove
`0 < w₁(kRF - c² kRG) + w₂(kLF - c² kLG) + w₃(r1F - c² r1G) + w₄(r2F - c² r2G)`,
typically by `simp only [poly_unfold]` then `nlinarith [sos terms]` or `ring_nf`/`positivity`. -/
theorem four_bound_template (a b x₁ y₁ x₂ y₂ : V3) (l m c2 w₁ w₂ w₃ w₄ : ℝ)
    (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃) (h₄ : 0 ≤ w₄)
    (hpos : 0 < w₁ * (kRF a - c2 * kRG a) + w₂ * (kLF b - c2 * kLG b) +
      w₃ * (r1F a b x₁ y₁ - c2 * r1G a b x₁ y₁) + w₄ * (r2F a b x₂ y₂ - c2 * r2G a b x₂ y₂)) :
    c2 < errSq a b l m := by
  have hK1 : kRF a ≤ errSq a b l m * kRG a := K_right a b l m
  have hK2 : kLF b ≤ errSq a b l m * kLG b := K_left a b l m
  have hR1 : r1F a b x₁ y₁ ≤ errSq a b l m * r1G a b x₁ y₁ := by
    have := R1_perp a b x₁ y₁ l m; unfold r1F r1G; linarith
  have hR2 : r2F a b x₂ y₂ ≤ errSq a b l m * r2G a b x₂ y₂ := by
    have := R2_perp a b x₂ y₂ l m; unfold r2F r2G; linarith
  refine sos_template (n := 4) (errSq a b l m) c2
    ![kRF a, kLF b, r1F a b x₁ y₁, r2F a b x₂ y₂]
    ![kRG a, kLG b, r1G a b x₁ y₁, r2G a b x₂ y₂] ![w₁, w₂, w₃, w₄] ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simpa
  · intro i; fin_cases i
    · exact kRG_nonneg a
    · exact kLG_nonneg b
    · exact r1G_nonneg a b x₁ y₁
    · exact r2G_nonneg a b x₂ y₂
  · intro i; fin_cases i <;> simpa
  · simpa [Fin.sum_univ_succ, add_assoc] using hpos


/-- Non-strict four-bound template: `Σ wᵢ (Fᵢ - c² Gᵢ) ≥ 0` and `Σ wᵢ Gᵢ > 0` give `c² ≤ E²`. -/
theorem four_bound_template_weak (a b x₁ y₁ x₂ y₂ : V3) (l m c2 w₁ w₂ w₃ w₄ : ℝ)
    (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃) (h₄ : 0 ≤ w₄)
    (hnn : 0 ≤ w₁ * (kRF a - c2 * kRG a) + w₂ * (kLF b - c2 * kLG b) +
      w₃ * (r1F a b x₁ y₁ - c2 * r1G a b x₁ y₁) + w₄ * (r2F a b x₂ y₂ - c2 * r2G a b x₂ y₂))
    (hden : 0 < w₁ * kRG a + w₂ * kLG b + w₃ * r1G a b x₁ y₁ + w₄ * r2G a b x₂ y₂) :
    c2 ≤ errSq a b l m := by
  have hK1 : kRF a ≤ errSq a b l m * kRG a := K_right a b l m
  have hK2 : kLF b ≤ errSq a b l m * kLG b := K_left a b l m
  have hR1 : r1F a b x₁ y₁ ≤ errSq a b l m * r1G a b x₁ y₁ := by
    have := R1_perp a b x₁ y₁ l m; unfold r1F r1G; linarith
  have hR2 : r2F a b x₂ y₂ ≤ errSq a b l m * r2G a b x₂ y₂ := by
    have := R2_perp a b x₂ y₂ l m; unfold r2F r2G; linarith
  refine sos_template_weak (n := 4) (errSq a b l m) c2
    ![kRF a, kLF b, r1F a b x₁ y₁, r2F a b x₂ y₂]
    ![kRG a, kLG b, r1G a b x₁ y₁, r2G a b x₂ y₂] ![w₁, w₂, w₃, w₄] ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simpa
  · intro i; fin_cases i <;> simpa
  · simpa [Fin.sum_univ_succ, add_assoc] using hnn
  · simpa [Fin.sum_univ_succ, add_assoc] using hden

/-- Smoke test of the mechanical route: at `a = e₀`, `b = e₁`, the `R1` bound with seeds
`x = (1,0,-1)`, `y = (0,1,-1)` gives `E² ≥ 1/4 > 1/5`, by `norm_num` on unfolded definitions. -/
example (l m : ℝ) : (1 / 5 : ℝ) < errSq ![1, 0, 0] ![0, 1, 0] l m := by
  apply four_bound_template ![1, 0, 0] ![0, 1, 0] ![1, 0, -1] ![0, 1, -1] 0 0 l m (1 / 5)
    0 0 1 0 le_rfl le_rfl zero_le_one le_rfl
  norm_num [kRF, kRG, kLF, kLG, r1F, r1G, r2F, r2G, form3, perpPart, inner3, sqNorm,
    coordSum, sqv, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

/-- From `c² < E²` (or `≤`) and `0 ≤ c` to the norm statement. -/
lemma le_norm_of_sq_le (a b : V3) (l m c : ℝ) (hc : 0 ≤ c) (h : c ^ 2 ≤ errSq a b l m) :
    c ≤ ‖target - relaxedPera a b l m‖ :=
  (sq_le_sq₀ hc (norm_nonneg _)).mp h

/-- Simp set that unfolds every named quantity to coordinates `a 0, a 1, a 2, b 0, …`. -/
lemma kRF_unfold (a : V3) : kRF a =
    3 * ((a 1 * a 2 ^ 2 - a 2 * a 1 ^ 2) ^ 2 + (a 2 * a 0 ^ 2 - a 0 * a 2 ^ 2) ^ 2 +
      (a 0 * a 1 ^ 2 - a 1 * a 0 ^ 2) ^ 2) -
    ((a 1 * a 2 ^ 2 - a 2 * a 1 ^ 2) + (a 2 * a 0 ^ 2 - a 0 * a 2 ^ 2) +
      (a 0 * a 1 ^ 2 - a 1 * a 0 ^ 2)) ^ 2 := by
  simp [kRF, cross, sqv, sqNorm, coordSum]

/-! ## Symmetry reductions -/

/-- Scaling (and sign) of `a` and `b` is absorbed into `l`, `m`. -/
lemma relaxedPera_smul (a b : V3) (s t l m : ℝ) :
    relaxedPera (s • a) (t • b) l m = relaxedPera a b (l * s * t) (m * s ^ 2 * t ^ 2) := by
  ext i j; simp only [relaxedPera, Pi.smul_apply, smul_eq_mul]; ring

/-- Transposition swaps the roles of `a` and `b`. -/
lemma relaxedPera_transpose (a b : V3) (l m : ℝ) :
    (relaxedPera a b l m)ᵀ = relaxedPera b a l m := by
  ext i j; simp only [transpose_apply, relaxedPera]; ring

/-- Error symmetry `a ↔ b` (transpose invariance of the spectral norm). -/
theorem error_swap (a b : V3) (l m : ℝ) :
    ‖target - relaxedPera a b l m‖ = ‖target - relaxedPera b a l m‖ := by
  have h := Matrix.l2_opNorm_conjTranspose (target - relaxedPera a b l m)
  rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, target_transpose,
    relaxedPera_transpose] at h
  exact h.symm

/-- Permuting coordinates of `a` and `b` simultaneously conjugates `M` by a permutation. -/
lemma relaxedPera_perm (a b : V3) (l m : ℝ) (σ : Equiv.Perm (Fin 3)) :
    relaxedPera (a ∘ σ) (b ∘ σ) l m = (relaxedPera a b l m).submatrix σ σ := by
  ext i j; simp [relaxedPera]

lemma target_submatrix (σ : Equiv.Perm (Fin 3)) : target.submatrix σ σ = target := by
  ext i j; simp [target, σ.injective.eq_iff]

lemma sqNorm_comp_perm (v : V3) (σ : Equiv.Perm (Fin 3)) : sqNorm (v ∘ σ) = sqNorm v := by
  have h : ∀ w : V3, sqNorm w = ∑ i, w i ^ 2 := fun w => by
    simp [sqNorm, Fin.sum_univ_succ, add_assoc]
  rw [h, h]
  exact Equiv.sum_comp σ (fun i => v i ^ 2)

lemma norm_submatrix_le (A : Matrix (Fin 3) (Fin 3) ℝ) (σ : Equiv.Perm (Fin 3)) :
    ‖A.submatrix σ σ‖ ≤ ‖A‖ := by
  rw [l2_opNorm_def (A.submatrix σ σ)]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have key : ∀ v : V3, ‖(toLp 2 ((A.submatrix σ σ) *ᵥ v) : EuclideanSpace ℝ (Fin 3))‖ ≤
      ‖A‖ * ‖(toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ := by
    intro v
    have hs : sqNorm ((A.submatrix σ σ) *ᵥ v) ≤ ‖A‖ ^ 2 * sqNorm v := by
      rw [Matrix.submatrix_mulVec_equiv, sqNorm_comp_perm]
      have := sqNorm_mulVec_le A (v ∘ σ.symm)
      rwa [sqNorm_comp_perm] at this
    rw [← euclidean_norm_sq, ← euclidean_norm_sq, ← mul_pow] at hs
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) two_ne_zero).mp hs
  exact key (ofLp x)

lemma norm_submatrix (A : Matrix (Fin 3) (Fin 3) ℝ) (σ : Equiv.Perm (Fin 3)) :
    ‖A.submatrix σ σ‖ = ‖A‖ := by
  apply le_antisymm (norm_submatrix_le A σ)
  have h := norm_submatrix_le (A.submatrix σ σ) σ.symm
  rwa [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at h

/-- Error invariance under a simultaneous coordinate permutation. -/
theorem error_perm (a b : V3) (l m : ℝ) (σ : Equiv.Perm (Fin 3)) :
    ‖target - relaxedPera (a ∘ σ) (b ∘ σ) l m‖ = ‖target - relaxedPera a b l m‖ := by
  have e : target - (relaxedPera a b l m).submatrix σ σ =
      (target - relaxedPera a b l m).submatrix σ σ := by
    ext i j
    simp [target, σ.injective.eq_iff]
  rw [relaxedPera_perm, e, norm_submatrix]

/-- Error invariance under scaling: for any `s t`, the error at `(s a, t b)` with `(l, m)`
equals the error at `(a, b)` with rescaled coefficients. -/
theorem error_smul (a b : V3) (s t l m : ℝ) :
    ‖target - relaxedPera (s • a) (t • b) l m‖ =
      ‖target - relaxedPera a b (l * s * t) (m * s ^ 2 * t ^ 2)‖ := by
  rw [relaxedPera_smul]

/-- The normalised domain used by the box certificates. -/
def Normalized (a b : V3) : Prop :=
  a 0 = 1 ∧ |a 2| ≤ |a 1| ∧ |a 1| ≤ 1 ∧ ∃ j, b j = 1 ∧ ∀ k, |b k| ≤ 1

lemma exists_sorting_perm (a : V3) :
    ∃ σ : Equiv.Perm (Fin 3), |a (σ 2)| ≤ |a (σ 1)| ∧ |a (σ 1)| ≤ |a (σ 0)| := by
  rcases le_total |a 1| |a 0| with h01 | h01 <;>
  rcases le_total |a 2| |a 0| with h02 | h02 <;>
  rcases le_total |a 2| |a 1| with h12 | h12
  · exact ⟨1, by simpa using ⟨h12, h01⟩⟩
  · exact ⟨Equiv.swap 1 2, by simp [Equiv.swap_apply_of_ne_of_ne]; exact ⟨h12, h02⟩⟩
  · exact ⟨1, by simpa using ⟨h12, h01⟩⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 0 2, by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]; exact ⟨h01, h02⟩⟩
  · exact ⟨Equiv.swap 0 1, by simp [Equiv.swap_apply_of_ne_of_ne]; exact ⟨h02, h01⟩⟩
  · exact ⟨Equiv.swap 1 2, by simp [Equiv.swap_apply_of_ne_of_ne]; exact ⟨h12, h02⟩⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]; exact ⟨h02, h12⟩⟩
  · exact ⟨Equiv.swap 0 2, by simp [Equiv.swap_apply_of_ne_of_ne]; exact ⟨h01, h12⟩⟩

/-- `M = 0` gives error at least 1. -/
lemma one_le_error_of_zero (a b : V3) (l m : ℝ) (h : a = 0 ∨ b = 0) :
    1 ≤ ‖target - relaxedPera a b l m‖ := by
  have hE := sq_nonneg ‖target - relaxedPera a b l m‖
  have hsq : 1 ≤ ‖target - relaxedPera a b l m‖ ^ 2 := by
    rcases h with ha | hb
    · have hK := relaxed_right_kernel_lower_bound a b ![1, -1, 0] l m
        (by simp [ha, inner3]) (by simp [ha, inner3, sqv])
      simp [sqNorm, coordSum] at hK
      nlinarith
    · have hK := relaxed_left_kernel_lower_bound a b ![1, -1, 0] l m
        (by simp [hb, inner3]) (by simp [hb, inner3, sqv])
      simp [sqNorm, coordSum] at hK
      nlinarith
  exact (one_le_sq_iff_one_le_abs _).mp hsq |>.trans_eq (abs_of_nonneg (norm_nonneg _))

/-- **Reduction to the normalised domain.** For `c ≤ 1`, a lower bound `c ≤ E` on the
normalised domain `a = (1, a₁, a₂)`, `|a₂| ≤ |a₁| ≤ 1`, `b_j = 1`, `|b_k| ≤ 1` (for all
`l`, `m`) gives the same bound for every `a`, `b`, `l`, `m`. -/
theorem reduce_to_normalized (c : ℝ) (hc : c ≤ 1)
    (H : ∀ a b : V3, Normalized a b → ∀ l m : ℝ, c ≤ ‖target - relaxedPera a b l m‖) :
    ∀ (a b : V3) (l m : ℝ), c ≤ ‖target - relaxedPera a b l m‖ := by
  intro a b l m
  by_cases h0 : a = 0 ∨ b = 0
  · exact hc.trans (one_le_error_of_zero a b l m h0)
  push_neg at h0
  obtain ⟨ha, hb⟩ := h0
  obtain ⟨σ, hσ2, hσ1⟩ := exists_sorting_perm a
  set a' : V3 := a ∘ σ
  set b' : V3 := b ∘ σ
  obtain ⟨j, hj⟩ := exists_dominant b'
  have ha0 : a' 0 ≠ 0 := by
    intro h
    apply ha
    have h1 : a (σ 1) = 0 := by
      have : |a (σ 1)| ≤ 0 := hσ1.trans (by simp [a'] at h; simp [h])
      exact abs_nonpos_iff.mp this
    have h2 : a (σ 2) = 0 := by
      have : |a (σ 2)| ≤ 0 := hσ2.trans (by simp [h1])
      exact abs_nonpos_iff.mp this
    have hz : a' = 0 := by
      funext i; fin_cases i
      · exact h
      · exact h1
      · exact h2
    funext i
    have := congrFun hz (σ.symm i)
    simpa [a'] using this
  have hbj : b' j ≠ 0 := by
    intro h
    apply hb
    funext i
    have := hj (σ.symm i)
    rw [h] at this
    have h' : b' (σ.symm i) = 0 := by nlinarith [sq_nonneg (b' (σ.symm i))]
    simpa [b'] using h'
  set s := a' 0
  set t := b' j
  have hnorm : Normalized (s⁻¹ • a') (t⁻¹ • b') := by
    refine ⟨?_, ?_, ?_, j, ?_, ?_⟩
    · simp [s, ha0]
    · simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left hσ2 (abs_nonneg _)
    · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv]
      rw [inv_mul_le_iff₀ (abs_pos.mpr ha0), mul_one]
      exact hσ1
    · simp [t, hbj]
    · intro k
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv]
      rw [inv_mul_le_iff₀ (abs_pos.mpr hbj), mul_one]
      exact sq_le_sq.mp (hj k)
  have key := H _ _ hnorm (l * s * t) (m * s ^ 2 * t ^ 2)
  have ea : s • (s⁻¹ • a') = a' := by rw [smul_smul, mul_inv_cancel₀ ha0, one_smul]
  have eb : t • (t⁻¹ • b') = b' := by rw [smul_smul, mul_inv_cancel₀ hbj, one_smul]
  rw [← error_smul, ea, eb] at key
  rw [← error_perm a b l m σ]
  exact key

/-- Final packaging for PERA itself. -/
theorem pera_bound_of_normalized (c : ℝ) (hc : c ≤ 1)
    (H : ∀ a b : V3, Normalized a b → ∀ l m : ℝ, c ≤ ‖target - relaxedPera a b l m‖) :
    c ≤ sInf errorSet := by
  apply le_csInf errorSet_nonempty
  rintro e ⟨a, b, h, rfl⟩
  rw [pera_eq_relaxedPera]
  exact reduce_to_normalized c hc H a b 1 h

/-- Squared-form packaging: `c² ≤ E²` on the normalised domain gives `c ≤ E*`. -/
theorem pera_bound_of_normalized_sq (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 1)
    (H : ∀ a b : V3, Normalized a b → ∀ l m : ℝ, c ^ 2 ≤ errSq a b l m) :
    c ≤ sInf errorSet :=
  pera_bound_of_normalized c hc fun a b hn l m => le_norm_of_sq_le a b l m c hc0 (H a b hn l m)

end
end PeraVerification
