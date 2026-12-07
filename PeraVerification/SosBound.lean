import PeraVerification.SosReduction
import PeraVerification.SosCertA
import PeraVerification.SosCertB1
import PeraVerification.SosCertB2

/-!
# `E* ≥ 13/20 = 0.65` from three SOS certificates (no box tree)

See `SosReduction` for the derivation of the constraint signs; this file runs the case split.
Region A (`a` away from the axes): `certA`; region B1/B2 (both near axes): `certB1`, `certB2`.
-/

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

namespace PeraVerification

noncomputable section

open Sos

/-! ## Region A: `a` away from the coordinate axes -/

theorem regionA (p q : ℝ) (b : V3) (hb : b ≠ 0) (hp : p ^ 2 ≤ 1) (hq : q ^ 2 ≤ 1)
    (hr : 7 / 50 ≤ p ^ 2 + q ^ 2) (l m : ℝ) : 169 / 400 ≤ errSq ![1, p, q] b l m := by
  by_contra hlt
  push_neg at hlt
  set t : ℝ := 169 / 400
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
    certA_rows certA_E certA_rows_ok certA_final_ok
  simp only [certA_rows, RowsNeg, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : peval p q 0 0 certA_S_lamK = 400 * (3 * (1 - t) *
        sqNorm (cross ![1, p, q] (sqv ![1, p, q])) -
        coordSum (cross ![1, p, q] (sqv ![1, p, q])) ^ 2) := by
      simp only [certA_S_lamK, t]; sos_eval
    rw [e]; linarith
  · have e : peval p q 0 0 certA_S_lam1 =
        400 * (-(3 * t * sqNorm ![1, p, q] - coordSum ![1, p, q] ^ 2)) := by
      simp only [certA_S_lam1, t]; sos_eval
    rw [e]; linarith
  · have e : peval p q 0 0 certA_S_lam2 =
        400 * (-(3 * t * sqNorm ![1, p ^ 2, q ^ 2] - coordSum ![1, p ^ 2, q ^ 2] ^ 2)) := by
      simp only [certA_S_lam2, t]; sos_eval
    rw [e]; linarith
  · have e : peval p q 0 0 certA_S_sg0 = 50 * (-(p ^ 2 + q ^ 2 - 7 / 50)) := by
      simp only [certA_S_sg0]; sos_eval
    rw [e]; linarith
  · have e : peval p q 0 0 certA_S_sg1 = -(1 - p ^ 2) := by simp only [certA_S_sg1]; sos_eval
    rw [e]; linarith
  · have e : peval p q 0 0 certA_S_sg2 = -(1 - q ^ 2) := by simp only [certA_S_sg2]; sos_eval
    rw [e]; linarith
  · have e : peval p q 0 0 certA_S_sg01 = 50 * (-((p ^ 2 + q ^ 2 - 7 / 50) * (1 - p ^ 2))) := by
      simp only [certA_S_sg01]; sos_eval
    rw [e]; nlinarith
  · have e : peval p q 0 0 certA_S_sg02 = 50 * (-((p ^ 2 + q ^ 2 - 7 / 50) * (1 - q ^ 2))) := by
      simp only [certA_S_sg02]; sos_eval
    rw [e]; nlinarith
  · have e : peval p q 0 0 certA_S_sigma0 = -1 := by simp only [certA_S_sigma0]; sos_eval
    rw [e]; norm_num

/-! ## Region B: both `a` and `b` near coordinate axes -/

theorem regionB1 (p q r s : ℝ) (ha : p ^ 2 + q ^ 2 ≤ 7 / 50) (hb : r ^ 2 + s ^ 2 ≤ 7 / 50)
    (l m : ℝ) : 169 / 400 ≤ errSq ![1, p, q] ![1, r, s] l m := by
  by_contra hlt
  push_neg at hlt
  set t : ℝ := 169 / 400
  have hB : 0 < sqNorm ![1, r, s] := by simp [sqNorm]; positivity
  have hC : 0 < sqNorm (sqv ![1, r, s]) := by simp [sqNorm, sqv]; positivity
  obtain ⟨hQ1, -⟩ := R1_QT p q t _ l m hB hlt
  obtain ⟨hQ2, -⟩ := R2_QT p q t _ l m hC hlt
  apply rows_contra (p := p) (q := q) (r := r) (s := s)
    certB1_rows certB1_E certB1_rows_ok certB1_final_ok
  simp only [certB1_rows, RowsNeg, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : peval p q r s certB1_S_lamQ1 = 160000 * (-Qf ![1, r, s] ![1, p ^ 2, q ^ 2] t) := by
      simp only [certB1_S_lamQ1, t]; sos_eval
    rw [e]; linarith
  · have e : peval p q r s certB1_S_lamQ2 = 160000 * (-Qf (sqv ![1, r, s]) ![1, p, q] t) := by
      simp only [certB1_S_lamQ2, t]; sos_eval
    rw [e]; linarith
  · have e : peval p q r s certB1_S_sga = 50 * (-(7 / 50 - (p ^ 2 + q ^ 2))) := by
      simp only [certB1_S_sga]; sos_eval
    rw [e]; linarith
  · have e : peval p q r s certB1_S_sgb = 50 * (-(7 / 50 - (r ^ 2 + s ^ 2))) := by
      simp only [certB1_S_sgb]; sos_eval
    rw [e]; linarith
  · have e : peval p q r s certB1_S_sgab =
        2500 * (-((7 / 50 - (p ^ 2 + q ^ 2)) * (7 / 50 - (r ^ 2 + s ^ 2)))) := by
      simp only [certB1_S_sgab]; sos_eval
    rw [e]; nlinarith
  · have e : peval p q r s certB1_S_sigma0 = -1 := by simp only [certB1_S_sigma0]; sos_eval
    rw [e]; norm_num

theorem regionB2 (p q r s : ℝ) (ha : p ^ 2 + q ^ 2 ≤ 7 / 50) (hb : r ^ 2 + s ^ 2 ≤ 7 / 50)
    (l m : ℝ) : 169 / 400 ≤ errSq ![1, p, q] ![r, 1, s] l m := by
  by_contra hlt
  push_neg at hlt
  set t : ℝ := 169 / 400
  have hB : 0 < sqNorm ![r, 1, s] := by simp [sqNorm]; positivity
  have hC : 0 < sqNorm (sqv ![r, 1, s]) := by simp [sqNorm, sqv]; positivity
  obtain ⟨hQ1, hT1⟩ := R1_QT p q t _ l m hB hlt
  obtain ⟨hQ2, hT2⟩ := R2_QT p q t _ l m hC hlt
  apply rows_contra (p := p) (q := q) (r := r) (s := s)
    certB2_rows certB2_E certB2_rows_ok certB2_final_ok
  simp only [certB2_rows, RowsNeg, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : peval p q r s certB2_S_lamQ1 = 160000 * (-Qf ![r, 1, s] ![1, p ^ 2, q ^ 2] t) := by
      simp only [certB2_S_lamQ1, t]; sos_eval
    rw [e]; linarith
  · have e : peval p q r s certB2_S_lamQ2 = 160000 * (-Qf (sqv ![r, 1, s]) ![1, p, q] t) := by
      simp only [certB2_S_lamQ2, t]; sos_eval
    rw [e]; linarith
  · have e : peval p q r s certB2_S_lT1 = 200 * Tf ![r, 1, s] ![1, p ^ 2, q ^ 2] t := by
      simp only [certB2_S_lT1, t]; sos_eval
    rw [e]; linarith
  · have e : peval p q r s certB2_S_lT2 = 200 * Tf (sqv ![r, 1, s]) ![1, p, q] t := by
      simp only [certB2_S_lT2, t]; sos_eval
    rw [e]; linarith
  · have e : peval p q r s certB2_S_sga = 50 * (-(7 / 50 - (p ^ 2 + q ^ 2))) := by
      simp only [certB2_S_sga]; sos_eval
    rw [e]; linarith
  · have e : peval p q r s certB2_S_sgb = 50 * (-(7 / 50 - (r ^ 2 + s ^ 2))) := by
      simp only [certB2_S_sgb]; sos_eval
    rw [e]; linarith
  · have e : peval p q r s certB2_S_sgab =
        2500 * (-((7 / 50 - (p ^ 2 + q ^ 2)) * (7 / 50 - (r ^ 2 + s ^ 2)))) := by
      simp only [certB2_S_sgab]; sos_eval
    rw [e]; nlinarith
  · have e : peval p q r s certB2_S_sigma0 = -1 := by simp only [certB2_S_sigma0]; sos_eval
    rw [e]; norm_num

/-! ## Assembling the case split -/

lemma errSq_swap (a b : V3) (l m : ℝ) : errSq a b l m = errSq b a l m := by
  simp only [errSq, error_swap a b l m]

lemma errSq_perm (a b : V3) (l m : ℝ) (σ : Equiv.Perm (Fin 3)) :
    errSq (a ∘ σ) (b ∘ σ) l m = errSq a b l m := by
  simp only [errSq, error_perm]

lemma vec_eta (x : V3) : x = ![x 0, x 1, x 2] := by
  funext i; fin_cases i <;> rfl

lemma sq_le_one_of_abs {x : ℝ} (h : |x| ≤ 1) : x ^ 2 ≤ 1 := by
  have := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2; simpa using this

theorem sos_normalized (a b : V3) (hn : Normalized a b) (l m : ℝ) :
    169 / 400 ≤ errSq a b l m := by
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
  · rw [ha]; exact regionA p q b hb0 hp hq hA l m
  fin_cases j
  · -- `b = (1, r, s)`
    have hb : b = ![1, b 1, b 2] := by
      simp at hbj; funext i; fin_cases i <;> simp [hbj]
    rcases le_or_gt (7 / 50) (b 1 ^ 2 + b 2 ^ 2) with hB | hB
    · rw [errSq_swap, hb]; exact regionA _ _ a ha0' hb1' hb2' hB l m
    · rw [ha, hb]; exact regionB1 p q _ _ hA.le hB.le l m
  · -- `b = (r, 1, s)`
    have hb : b = ![b 0, 1, b 2] := by
      simp at hbj; funext i; fin_cases i <;> simp [hbj]
    rcases le_or_gt (7 / 50) (b 0 ^ 2 + b 2 ^ 2) with hB | hB
    · rw [errSq_swap, ← errSq_perm b a l m (Equiv.swap 0 1)]
      have e : b ∘ (Equiv.swap 0 1) = ![1, b 0, b 2] := by
        rw [hb]; funext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
      rw [e]
      exact regionA _ _ _ (fun h => ha0' (by
        funext i; have := congrFun h ((Equiv.swap 0 1) i); simpa using this)) hb0' hb2' hB l m
    · rw [ha, hb]; exact regionB2 p q _ _ hA.le hB.le l m
  · -- `b = (r, s, 1)`
    have hb : b = ![b 0, b 1, 1] := by
      simp at hbj; funext i; fin_cases i <;> simp [hbj]
    rcases le_or_gt (7 / 50) (b 0 ^ 2 + b 1 ^ 2) with hB | hB
    · rw [errSq_swap, ← errSq_perm b a l m (Equiv.swap 0 2)]
      have e : b ∘ (Equiv.swap 0 2) = ![1, b 1, b 0] := by
        rw [hb]; funext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
      rw [e]
      exact regionA _ _ _ (fun h => ha0' (by
        funext i; have := congrFun h ((Equiv.swap 0 2) i); simpa using this)) hb1' hb0'
        (by linarith) l m
    · rw [← errSq_perm a b l m (Equiv.swap 1 2)]
      have ea : a ∘ (Equiv.swap 1 2) = ![1, q, p] := by
        rw [ha]; funext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
      have eb : b ∘ (Equiv.swap 1 2) = ![b 0, 1, b 1] := by
        rw [hb]; funext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
      rw [ea, eb]
      exact regionB2 q p _ _ (by linarith) hB.le l m

/-- **Main theorem.** Every PERA error is at least `13/20 = 0.65`; hence `E* ≥ 0.65`. -/
theorem sos_optimal_error_lower_bound : (13 / 20 : ℝ) ≤ sInf errorSet :=
  pera_bound_of_normalized_sq (13 / 20) (by norm_num) (by norm_num) fun a b hn l m => by
    have := sos_normalized a b hn l m
    norm_num at this ⊢
    linarith

/-- Every PERA error is at least `0.65`. -/
theorem pera_error_lower_bound_065 (a b : V3) (h : ℝ) : (13 / 20 : ℝ) ≤ ‖target - pera a b h‖ :=
  sos_optimal_error_lower_bound.trans (csInf_le ⟨0, fun _ ⟨_, _, _, he⟩ => he ▸ norm_nonneg _⟩
    ⟨a, b, h, rfl⟩)

end
end PeraVerification
