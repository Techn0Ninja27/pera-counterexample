import PeraVerification.SosBound
import PeraVerification.TightUpperBound
import PeraVerification.SosCertA4238
import PeraVerification.SosCertB14238
import PeraVerification.SosCertB24238

/-!
# `E* ≥ √(2119/5000) ≈ 0.6509992` from the degree-10 SOS certificate set

Same case split as `SosBound` with `t = c² = 2119/5000` (`certA4238`, `certB14238`, and the
degree-10 `certB24238`). The numerical optimum is `E* ≈ 0.6510726`; the Lean-proved upper
bound is `0.651075` (`TightUpperBound`).
-/

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

namespace PeraVerification

noncomputable section

open Sos

/-! ## Region A: `a` away from the coordinate axes -/

theorem regionA_4238 (p q : ℝ) (b : V3) (hb : b ≠ 0) (hp : p ^ 2 ≤ 1) (hq : q ^ 2 ≤ 1)
    (hr : 7 / 50 ≤ p ^ 2 + q ^ 2) (l m : ℝ) : 2119 / 5000 ≤ errSq ![1, p, q] b l m := by
  by_contra hlt
  push_neg at hlt
  set t : ℝ := 2119 / 5000
  have hB : 0 < sqNorm b := sqNorm_pos hb
  have hC : 0 < sqNorm (sqv b) := sqNorm_pos (sqv_ne_zero hb)
  obtain ⟨hQ1, hT1⟩ := R1_QT p q t b l m hB hlt
  obtain ⟨hQ2, hT2⟩ := R2_QT p q t b l m hC hlt
  have hY1 := (XY_of_QT _ _ t (by norm_num) hQ1 hT1).2
  have hY2 := (XY_of_QT _ _ t (by norm_num) hQ2 hT2).2
  have hK := K_right ![1, p, q] b l m
  have hv := sqNorm_nonneg (cross ![1, p, q] (sqv ![1, p, q]))
  have hK' : 3 * (1 - t) * sqNorm (cross ![1, p, q] (sqv ![1, p, q])) -
      coordSum (cross ![1, p, q] (sqv ![1, p, q])) ^ 2 ≤ 0 := by nlinarith
  apply rows_contra (p := p) (q := q) (r := 0) (s := 0)
    certA4238_rows certA4238_E certA4238_rows_ok certA4238_final_ok
  simp only [certA4238_rows, RowsNeg, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : peval p q 0 0 certA4238_S_lamK = 5000 * (3 * (1 - t) *
        sqNorm (cross ![1, p, q] (sqv ![1, p, q])) -
        coordSum (cross ![1, p, q] (sqv ![1, p, q])) ^ 2) := by
      simp only [certA4238_S_lamK, t]; sos_eval
    rw [e]; linarith
  · have e : peval p q 0 0 certA4238_S_lam1 =
        5000 * (-(3 * t * sqNorm ![1, p, q] - coordSum ![1, p, q] ^ 2)) := by
      simp only [certA4238_S_lam1, t]; sos_eval
    rw [e]; linarith
  · have e : peval p q 0 0 certA4238_S_lam2 =
        5000 * (-(3 * t * sqNorm ![1, p ^ 2, q ^ 2] - coordSum ![1, p ^ 2, q ^ 2] ^ 2)) := by
      simp only [certA4238_S_lam2, t]; sos_eval
    rw [e]; linarith
  · have e : peval p q 0 0 certA4238_S_sg0 = 50 * (-(p ^ 2 + q ^ 2 - 7 / 50)) := by
      simp only [certA4238_S_sg0]; sos_eval
    rw [e]; linarith
  · have e : peval p q 0 0 certA4238_S_sg1 = -(1 - p ^ 2) := by simp only [certA4238_S_sg1]; sos_eval
    rw [e]; linarith
  · have e : peval p q 0 0 certA4238_S_sg2 = -(1 - q ^ 2) := by simp only [certA4238_S_sg2]; sos_eval
    rw [e]; linarith
  · have e : peval p q 0 0 certA4238_S_sg01 = 50 * (-((p ^ 2 + q ^ 2 - 7 / 50) * (1 - p ^ 2))) := by
      simp only [certA4238_S_sg01]; sos_eval
    rw [e]; nlinarith
  · have e : peval p q 0 0 certA4238_S_sg02 = 50 * (-((p ^ 2 + q ^ 2 - 7 / 50) * (1 - q ^ 2))) := by
      simp only [certA4238_S_sg02]; sos_eval
    rw [e]; nlinarith
  · have e : peval p q 0 0 certA4238_S_sigma0 = -1 := by simp only [certA4238_S_sigma0]; sos_eval
    rw [e]; norm_num

/-! ## Region B: both `a` and `b` near coordinate axes -/

theorem regionB1_4238 (p q r s : ℝ) (ha : p ^ 2 + q ^ 2 ≤ 7 / 50) (hb : r ^ 2 + s ^ 2 ≤ 7 / 50)
    (l m : ℝ) : 2119 / 5000 ≤ errSq ![1, p, q] ![1, r, s] l m := by
  by_contra hlt
  push_neg at hlt
  set t : ℝ := 2119 / 5000
  have hB : 0 < sqNorm ![1, r, s] := by simp [sqNorm]; positivity
  have hC : 0 < sqNorm (sqv ![1, r, s]) := by simp [sqNorm, sqv]; positivity
  obtain ⟨hQ1, -⟩ := R1_QT p q t _ l m hB hlt
  obtain ⟨hQ2, -⟩ := R2_QT p q t _ l m hC hlt
  apply rows_contra (p := p) (q := q) (r := r) (s := s)
    certB14238_rows certB14238_E certB14238_rows_ok certB14238_final_ok
  simp only [certB14238_rows, RowsNeg, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : peval p q r s certB14238_S_lamQ1 = 25000000 * (-Qf ![1, r, s] ![1, p ^ 2, q ^ 2] t) := by
      simp only [certB14238_S_lamQ1, t]; sos_eval
    rw [e]; linarith
  · have e : peval p q r s certB14238_S_lamQ2 = 25000000 * (-Qf (sqv ![1, r, s]) ![1, p, q] t) := by
      simp only [certB14238_S_lamQ2, t]; sos_eval
    rw [e]; linarith
  · have e : peval p q r s certB14238_S_sga = 50 * (-(7 / 50 - (p ^ 2 + q ^ 2))) := by
      simp only [certB14238_S_sga]; sos_eval
    rw [e]; linarith
  · have e : peval p q r s certB14238_S_sgb = 50 * (-(7 / 50 - (r ^ 2 + s ^ 2))) := by
      simp only [certB14238_S_sgb]; sos_eval
    rw [e]; linarith
  · have e : peval p q r s certB14238_S_sgab =
        2500 * (-((7 / 50 - (p ^ 2 + q ^ 2)) * (7 / 50 - (r ^ 2 + s ^ 2)))) := by
      simp only [certB14238_S_sgab]; sos_eval
    rw [e]; nlinarith
  · have e : peval p q r s certB14238_S_sigma0 = -1 := by simp only [certB14238_S_sigma0]; sos_eval
    rw [e]; norm_num

theorem regionB2_4238 (p q r s : ℝ) (ha : p ^ 2 + q ^ 2 ≤ 7 / 50) (hb : r ^ 2 + s ^ 2 ≤ 7 / 50)
    (l m : ℝ) : 2119 / 5000 ≤ errSq ![1, p, q] ![r, 1, s] l m := by
  by_contra hlt
  push_neg at hlt
  set t : ℝ := 2119 / 5000
  have hB : 0 < sqNorm ![r, 1, s] := by simp [sqNorm]; positivity
  have hC : 0 < sqNorm (sqv ![r, 1, s]) := by simp [sqNorm, sqv]; positivity
  obtain ⟨hQ1, hT1⟩ := R1_QT p q t _ l m hB hlt
  obtain ⟨hQ2, hT2⟩ := R2_QT p q t _ l m hC hlt
  apply rows_contra (p := p) (q := q) (r := r) (s := s)
    certB24238_rows certB24238_E certB24238_rows_ok certB24238_final_ok
  simp only [certB24238_rows, RowsNeg, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : peval p q r s certB24238_S_lamQ1 = 25000000 * (-Qf ![r, 1, s] ![1, p ^ 2, q ^ 2] t) := by
      simp only [certB24238_S_lamQ1, t]; sos_eval
    rw [e]; linarith
  · have e : peval p q r s certB24238_S_lamQ2 = 25000000 * (-Qf (sqv ![r, 1, s]) ![1, p, q] t) := by
      simp only [certB24238_S_lamQ2, t]; sos_eval
    rw [e]; linarith
  · have e : peval p q r s certB24238_S_lT1 = 2500 * Tf ![r, 1, s] ![1, p ^ 2, q ^ 2] t := by
      simp only [certB24238_S_lT1, t]; sos_eval
    rw [e]; linarith
  · have e : peval p q r s certB24238_S_lT2 = 2500 * Tf (sqv ![r, 1, s]) ![1, p, q] t := by
      simp only [certB24238_S_lT2, t]; sos_eval
    rw [e]; linarith
  · have e : peval p q r s certB24238_S_sga = 50 * (-(7 / 50 - (p ^ 2 + q ^ 2))) := by
      simp only [certB24238_S_sga]; sos_eval
    rw [e]; linarith
  · have e : peval p q r s certB24238_S_sgb = 50 * (-(7 / 50 - (r ^ 2 + s ^ 2))) := by
      simp only [certB24238_S_sgb]; sos_eval
    rw [e]; linarith
  · have e : peval p q r s certB24238_S_sgab =
        2500 * (-((7 / 50 - (p ^ 2 + q ^ 2)) * (7 / 50 - (r ^ 2 + s ^ 2)))) := by
      simp only [certB24238_S_sgab]; sos_eval
    rw [e]; nlinarith
  · have e : peval p q r s certB24238_S_sigma0 = -1 := by simp only [certB24238_S_sigma0]; sos_eval
    rw [e]; norm_num

/-! ## Assembling the case split -/

theorem sos_normalized_4238 (a b : V3) (hn : Normalized a b) (l m : ℝ) :
    2119 / 5000 ≤ errSq a b l m := by
  obtain ⟨ha0, h21, h1, j, hbj, hbk⟩ := hn
  have ha : a = ![1, a 1, a 2] := by funext i; fin_cases i <;> simp [ha0]
  set p := a 1
  set q := a 2
  have hp : p ^ 2 ≤ 1 := sq_le_one_of_abs h1
  have hq : q ^ 2 ≤ 1 := sq_le_one_of_abs (h21.trans h1)
  have hb0 : b ≠ 0 := by intro h; rw [h] at hbj; simp at hbj
  have ha0' : a ≠ 0 := by intro h; rw [h] at ha0; simp at ha0
  have hb0' := sq_le_one_of_abs (hbk 0)
  have hb1' := sq_le_one_of_abs (hbk 1)
  have hb2' := sq_le_one_of_abs (hbk 2)
  rcases le_or_gt (7 / 50) (p ^ 2 + q ^ 2) with hA | hA
  · rw [ha]; exact regionA_4238 p q b hb0 hp hq hA l m
  fin_cases j
  · -- `b = (1, r, s)`
    have hb : b = ![1, b 1, b 2] := by
      simp at hbj; funext i; fin_cases i <;> simp [hbj]
    rcases le_or_gt (7 / 50) (b 1 ^ 2 + b 2 ^ 2) with hB | hB
    · rw [errSq_swap, hb]; exact regionA_4238 _ _ a ha0' hb1' hb2' hB l m
    · rw [ha, hb]; exact regionB1_4238 p q _ _ hA.le hB.le l m
  · -- `b = (r, 1, s)`
    have hb : b = ![b 0, 1, b 2] := by
      simp at hbj; funext i; fin_cases i <;> simp [hbj]
    rcases le_or_gt (7 / 50) (b 0 ^ 2 + b 2 ^ 2) with hB | hB
    · rw [errSq_swap, ← errSq_perm b a l m (Equiv.swap 0 1)]
      have e : b ∘ (Equiv.swap 0 1) = ![1, b 0, b 2] := by
        rw [hb]; funext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
      rw [e]
      exact regionA_4238 _ _ _ (fun h => ha0' (by
        funext i; have := congrFun h ((Equiv.swap 0 1) i); simpa using this)) hb0' hb2' hB l m
    · rw [ha, hb]; exact regionB2_4238 p q _ _ hA.le hB.le l m
  · -- `b = (r, s, 1)`
    have hb : b = ![b 0, b 1, 1] := by
      simp at hbj; funext i; fin_cases i <;> simp [hbj]
    rcases le_or_gt (7 / 50) (b 0 ^ 2 + b 1 ^ 2) with hB | hB
    · rw [errSq_swap, ← errSq_perm b a l m (Equiv.swap 0 2)]
      have e : b ∘ (Equiv.swap 0 2) = ![1, b 1, b 0] := by
        rw [hb]; funext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
      rw [e]
      exact regionA_4238 _ _ _ (fun h => ha0' (by
        funext i; have := congrFun h ((Equiv.swap 0 2) i); simpa using this)) hb1' hb0'
        (by linarith) l m
    · rw [← errSq_perm a b l m (Equiv.swap 1 2)]
      have ea : a ∘ (Equiv.swap 1 2) = ![1, q, p] := by
        rw [ha]; funext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
      have eb : b ∘ (Equiv.swap 1 2) = ![b 0, 1, b 1] := by
        rw [hb]; funext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
      rw [ea, eb]
      exact regionB2_4238 q p _ _ (by linarith) hB.le l m

/-- **Main theorem (degree-10 certificates).** `E* ≥ √(2119/5000) ≈ 0.6509992`. -/
theorem sos_optimal_error_lower_bound_4238 : Real.sqrt (2119 / 5000) ≤ sInf errorSet :=
  pera_bound_of_normalized_sq _ (Real.sqrt_nonneg _)
    (by rw [Real.sqrt_le_one]; norm_num) fun a b hn l m => by
      rw [Real.sq_sqrt (by norm_num)]
      exact sos_normalized_4238 a b hn l m

/-- Rational corollary: `E* ≥ 0.650999`. -/
theorem optimal_error_lower_bound_0650999 : (650999 / 1000000 : ℝ) ≤ sInf errorSet := by
  refine le_trans ?_ sos_optimal_error_lower_bound_4238
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- Lean-proved enclosure of the optimal PERA error. -/
theorem certified_error_interval_sos :
    (650999 / 1000000 : ℝ) ≤ sInf errorSet ∧ sInf errorSet ≤ (651075 / 1000000 : ℝ) :=
  ⟨optimal_error_lower_bound_0650999, tight_optimal_error_upper_bound⟩

end
end PeraVerification
