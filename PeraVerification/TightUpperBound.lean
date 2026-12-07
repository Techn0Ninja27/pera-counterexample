import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.Matrix
import PeraVerification.Usefulness

/-!
# A tight explicit upper bound on the optimal PERA error

The witness uses `a = Π b`, where `Π` swaps the first two coordinates, with

* `b = (279/500, 3411/2000, -523/2000)`, so `a = (3411/2000, 279/500, -523/2000)`,
* `h = -127/400`.

Its exact spectral error is about `0.651073618049658`, within `1e-6` of the numerical
optimum `0.6510726493…`. The certificate is an exact `L D Lᵀ` decomposition of
`(651075/1000000)^2 ‖v‖^2 - ‖(target - tightPera) v‖^2` with positive pivots,
so `sInf errorSet ≤ 0.651075`.
-/

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix WithLp

namespace PeraVerification

noncomputable section

def tightPera : Matrix (Fin 3) (Fin 3) ℝ :=
  pera ![(3411 / 2000 : ℝ), 279 / 500, -523 / 2000] ![(279 / 500 : ℝ), 3411 / 2000, -523 / 2000]
    (-127 / 400)

private lemma tight_error_apply (v : V3) :
    (target - tightPera) *ᵥ v =
      ![(3058950398741 / 1200000000000000 : ℝ) * v 0 + (-46043736691939 / 75000000000000 : ℝ) * v 1 + (-216787435291291 / 1200000000000000 : ℝ) * v 2,
        (-10671122476352179 / 19200000000000000 : ℝ) * v 0 + (3058950398741 / 1200000000000000 : ℝ) * v 1 + (3375502444665629 / 19200000000000000 : ℝ) * v 2,
        (3375502444665629 / 19200000000000000 : ℝ) * v 0 + (-216787435291291 / 1200000000000000 : ℝ) * v 1 + (11515566501373421 / 19200000000000000 : ℝ) * v 2] := by
  funext i
  fin_cases i <;> simp [target, tightPera, pera, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Matrix.sub_apply] <;> ring

private lemma tight_error_sq_bound (v : V3) :
    sqNorm ((target - tightPera) *ᵥ v) ≤ (651075 / 1000000 : ℝ) ^ 2 * sqNorm v := by
  rw [tight_error_apply]
  simp only [sqNorm]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have key :
      (651075 / 1000000 : ℝ) ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
          (((3058950398741 / 1200000000000000 : ℝ) * v 0 + (-46043736691939 / 75000000000000 : ℝ) * v 1 + (-216787435291291 / 1200000000000000 : ℝ) * v 2) ^ 2 +
            ((-10671122476352179 / 19200000000000000 : ℝ) * v 0 + (3058950398741 / 1200000000000000 : ℝ) * v 1 + (3375502444665629 / 19200000000000000 : ℝ) * v 2) ^ 2 +
            ((3375502444665629 / 19200000000000000 : ℝ) * v 0 + (-216787435291291 / 1200000000000000 : ℝ) * v 1 + (11515566501373421 / 19200000000000000 : ℝ) * v 2) ^ 2) =
        (5166122218816159998804497567597 / 61440000000000000000000000000000 : ℝ) * (v 0 + (2134574404989891386817332896592 / 5166122218816159998804497567597 : ℝ) * v 1 + (-446776419311024103303839690947 / 5166122218816159998804497567597 : ℝ) * v 2) ^ 2 +
          (1430907642318270620496937563276723443 / 206644888752646399952179902703880000000000 : ℝ) * (v 1 + (37823244336924628023847807514953213 / 420855188917138417793216930375506895 : ℝ) * v 2) ^ 2 +
          (12490251366806607504151146995576743133631 / 6733683022674214684691470886008110320000000000 : ℝ) * v 2 ^ 2 := by
    ring
  have hnonneg :
      0 ≤ (5166122218816159998804497567597 / 61440000000000000000000000000000 : ℝ) * (v 0 + (2134574404989891386817332896592 / 5166122218816159998804497567597 : ℝ) * v 1 + (-446776419311024103303839690947 / 5166122218816159998804497567597 : ℝ) * v 2) ^ 2 +
          (1430907642318270620496937563276723443 / 206644888752646399952179902703880000000000 : ℝ) * (v 1 + (37823244336924628023847807514953213 / 420855188917138417793216930375506895 : ℝ) * v 2) ^ 2 +
          (12490251366806607504151146995576743133631 / 6733683022674214684691470886008110320000000000 : ℝ) * v 2 ^ 2 := by
    positivity
  linarith

/-- The explicit rational witness has spectral error at most `0.651075`. -/
theorem tight_pera_operator_norm_le :
    ‖target - tightPera‖ ≤ (651075 / 1000000 : ℝ) := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_
  intro x
  let v : V3 := ofLp x
  have hs := tight_error_sq_bound v
  have hx : ‖x‖ ^ 2 = sqNorm v := by
    simpa [v] using euclidean_norm_sq v
  have hnorm :
      ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (target - tightPera) x‖ ^ 2 =
        sqNorm ((target - tightPera) *ᵥ v) := by
    rw [← euclidean_norm_sq ((target - tightPera) *ᵥ v)]
    rfl
  have hsq :
      ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (target - tightPera) x‖ ^ 2 ≤
        ((651075 / 1000000 : ℝ) * ‖x‖) ^ 2 := by
    rw [hnorm, mul_pow, hx]
    exact hs
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp hsq

/-- The best achievable PERA error on the target is at most `0.651075`. -/
theorem tight_optimal_error_upper_bound : sInf errorSet ≤ (651075 / 1000000 : ℝ) := by
  have hb : BddBelow errorSet := by
    refine ⟨0, ?_⟩
    rintro e ⟨a, b, h, rfl⟩
    exact norm_nonneg _
  have hm : ‖target - tightPera‖ ∈ errorSet :=
    ⟨![(3411 / 2000 : ℝ), 279 / 500, -523 / 2000], ![(279 / 500 : ℝ), 3411 / 2000, -523 / 2000],
      -127 / 400, rfl⟩
  exact le_trans (csInf_le hb hm) tight_pera_operator_norm_le

/-- The new constant improves on the earlier explicit bound `0.6511`. -/
theorem tight_bound_lt_improved : (651075 / 1000000 : ℝ) < (6511 / 10000 : ℝ) := by
  norm_num

end
end PeraVerification
