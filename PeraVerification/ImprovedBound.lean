import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.Matrix
import PeraVerification.Usefulness

/-!
# An improved explicit upper bound on the optimal PERA error

The witness uses `a = Π b`, where `Π` swaps the first two coordinates, with

* `b = (14/25, 171/100, -13/50)`, so `a = (171/100, 14/25, -13/50)`,
* `h = -1571/5000`.

Its spectral error is below `6511/10000`. The certificate is an exact
`L D Lᵀ` decomposition of the quadratic form
`(6511/10000)^2 ‖v‖^2 - ‖(target - improvedPera) v‖^2` with positive pivots.
Numerically the optimum over the whole family is about `0.6510726`; this file
only proves the rational upper bound.
-/

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix WithLp

namespace PeraVerification

noncomputable section

def improvedPera : Matrix (Fin 3) (Fin 3) ℝ :=
  pera ![(171 / 100 : ℝ), 14 / 25, -13 / 50] ![(14 / 25 : ℝ), 171 / 100, -13 / 50]
    (-1571 / 5000)

private lemma improved_error_apply (v : V3) :
    (target - improvedPera) *ᵥ v =
      ![(-65921183 / 23437500000 : ℝ) * v 0 + (-451196299 / 732421875 : ℝ) * v 1 + (-1060971647 / 5859375000 : ℝ) * v 2,
        (-856364950247 / 1500000000000 : ℝ) * v 0 + (-65921183 / 23437500000 : ℝ) * v 1 + (65015368777 / 375000000000 : ℝ) * v 2,
        (65015368777 / 375000000000 : ℝ) * v 0 + (-1060971647 / 5859375000 : ℝ) * v 1 + (56297107993 / 93750000000 : ℝ) * v 2] := by
  funext i
  fin_cases i <;> simp [target, improvedPera, pera, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Matrix.sub_apply] <;> ring

private lemma improved_error_sq_bound (v : V3) :
    sqNorm ((target - improvedPera) *ᵥ v) ≤ (6511 / 10000 : ℝ) ^ 2 * sqNorm v := by
  rw [improved_error_apply]
  simp only [sqNorm]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have key :
      (6511 / 10000 : ℝ) ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
          (((-65921183 / 23437500000 : ℝ) * v 0 + (-451196299 / 732421875 : ℝ) * v 1 + (-1060971647 / 5859375000 : ℝ) * v 2) ^ 2 +
            ((-856364950247 / 1500000000000 : ℝ) * v 0 + (-65921183 / 23437500000 : ℝ) * v 1 + (65015368777 / 375000000000 : ℝ) * v 2) ^ 2 +
            ((65015368777 / 375000000000 : ℝ) * v 0 + (-1060971647 / 5859375000 : ℝ) * v 1 + (56297107993 / 93750000000 : ℝ) * v 2) ^ 2) =
        (50944841355268164533461 / 750000000000000000000000 : ℝ) * (v 0 + (21041159363702202728256 / 50944841355268164533461 : ℝ) * v 1 + (-4229905414498975687404 / 50944841355268164533461 : ℝ) * v 2) ^ 2 +
          (791433200565694591058017631 / 15283452406580449360038300000000 : ℝ) * (v 1 + (73347576041280028781867648 / 791433200565694591058017631 : ℝ) * v 2) ^ 2 +
          (42277456373519622602758174231 / 3165732802262778364232070524000000 : ℝ) * v 2 ^ 2 := by
    ring
  have hnonneg :
      0 ≤ (50944841355268164533461 / 750000000000000000000000 : ℝ) * (v 0 + (21041159363702202728256 / 50944841355268164533461 : ℝ) * v 1 + (-4229905414498975687404 / 50944841355268164533461 : ℝ) * v 2) ^ 2 +
          (791433200565694591058017631 / 15283452406580449360038300000000 : ℝ) * (v 1 + (73347576041280028781867648 / 791433200565694591058017631 : ℝ) * v 2) ^ 2 +
          (42277456373519622602758174231 / 3165732802262778364232070524000000 : ℝ) * v 2 ^ 2 := by
    positivity
  linarith

/-- The explicit rational witness has spectral error at most `0.6511`. -/
theorem improved_pera_operator_norm_le :
    ‖target - improvedPera‖ ≤ (6511 / 10000 : ℝ) := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_
  intro x
  let v : V3 := ofLp x
  have hs := improved_error_sq_bound v
  have hx : ‖x‖ ^ 2 = sqNorm v := by
    simpa [v] using euclidean_norm_sq v
  have hnorm :
      ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (target - improvedPera) x‖ ^ 2 =
        sqNorm ((target - improvedPera) *ᵥ v) := by
    rw [← euclidean_norm_sq ((target - improvedPera) *ᵥ v)]
    rfl
  have hsq :
      ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (target - improvedPera) x‖ ^ 2 ≤
        ((6511 / 10000 : ℝ) * ‖x‖) ^ 2 := by
    rw [hnorm, mul_pow, hx]
    exact hs
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp hsq

/-- The best achievable PERA error on the target is at most `0.6511`. -/
theorem improved_optimal_error_upper_bound : sInf errorSet ≤ (6511 / 10000 : ℝ) := by
  have hb : BddBelow errorSet := by
    refine ⟨0, ?_⟩
    rintro e ⟨a, b, h, rfl⟩
    exact norm_nonneg _
  have hm : ‖target - improvedPera‖ ∈ errorSet :=
    ⟨![(171 / 100 : ℝ), 14 / 25, -13 / 50], ![(14 / 25 : ℝ), 171 / 100, -13 / 50],
      -1571 / 5000, rfl⟩
  exact le_trans (csInf_le hb hm) improved_pera_operator_norm_le

/-- The new constant is strictly below the earlier bound `√(2/3)`. -/
theorem improved_bound_lt_previous_bound :
    (6511 / 10000 : ℝ) < Real.sqrt (2 / 3 : ℝ) := by
  have hs : (Real.sqrt (2 / 3 : ℝ)) ^ 2 = 2 / 3 := by
    rw [Real.sq_sqrt]
    norm_num
  nlinarith [Real.sqrt_nonneg (2 / 3 : ℝ)]

/-- The new constant is strictly above the proved lower bound `1/√3`. -/
theorem lower_bound_lt_improved_bound :
    1 / Real.sqrt 3 < (6511 / 10000 : ℝ) := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := by
    rw [Real.sq_sqrt]
    norm_num
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_iff₀ hpos]
  nlinarith

theorem improved_error_interval :
    1 / Real.sqrt 3 ≤ sInf errorSet ∧ sInf errorSet ≤ (6511 / 10000 : ℝ) :=
  ⟨optimal_error_lower_bound, improved_optimal_error_upper_bound⟩

end
end PeraVerification
