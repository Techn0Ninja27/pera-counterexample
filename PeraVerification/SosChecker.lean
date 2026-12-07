import Mathlib.Tactic

/-!
# A kernel-evaluable checker for polynomial SOS identities

Sparse polynomials in four variables `p q r s` with integer coefficients are lists of
`(exponent vector, coefficient)`. The checker only uses `Nat`/`Int` arithmetic (GMP-accelerated
in the kernel), structural recursion and `Bool`, so `decide +kernel` evaluates it inside the
kernel itself (no compiled code, no extra trust assumptions).

Soundness does not depend on sortedness: every operation preserves the real evaluation exactly
(`peval_merge`, `peval_mulP`, …); sortedness of the input only matters for the check to succeed.

A certificate is a list of rows `(S_k, σ_k, π_k)`. Each multiplier `σ_k` is shown nonnegative
by splitting it into chunks `Σ_j c_j L_j²` (`c_j : ℕ`) whose expansions are checked separately
(`checkChunk`), `checkProd` verifies `π_k = S_k σ_k`, and `checkFinal` verifies `Σ_k π_k = E > 0`.
`rows_contra`: if every `S_k ≤ 0` at a real point, this is a contradiction. Each check is a
separate small kernel computation, which keeps kernel memory bounded.
-/

namespace PeraVerification.Sos

abbrev Mono := Nat × Nat × Nat × Nat
abbrev Poly := List (Mono × Int)

def mlt (a b : Mono) : Bool :=
  Nat.blt a.1 b.1 || (Nat.beq a.1 b.1 && (Nat.blt a.2.1 b.2.1 || (Nat.beq a.2.1 b.2.1 &&
    (Nat.blt a.2.2.1 b.2.2.1 || (Nat.beq a.2.2.1 b.2.2.1 && Nat.blt a.2.2.2 b.2.2.2)))))

def meq (a b : Mono) : Bool :=
  Nat.beq a.1 b.1 && Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2.1 b.2.2.1 && Nat.beq a.2.2.2 b.2.2.2

def madd (a b : Mono) : Mono := (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

def mergeGo (x : Mono × Int) (xs : Poly) (rec : Poly → Poly) : Poly → Poly
  | [] => x :: xs
  | y :: ys => cond (mlt x.1 y.1) (x :: rec (y :: ys))
      (cond (meq x.1 y.1) ((x.1, x.2 + y.2) :: rec ys) (y :: mergeGo x xs rec ys))

/-- Merge (sum) of two polynomials. -/
def merge : Poly → Poly → Poly
  | [], ys => ys
  | x :: xs, ys => mergeGo x xs (merge xs) ys

def mulTerm (x : Mono × Int) : Poly → Poly
  | [] => []
  | y :: ys => (madd x.1 y.1, x.2 * y.2) :: mulTerm x ys

def mulP : Poly → Poly → Poly
  | [], _ => []
  | x :: xs, ys => merge (mulTerm x ys) (mulP xs ys)

def scaleP (c : Int) : Poly → Poly
  | [] => []
  | y :: ys => (y.1, c * y.2) :: scaleP c ys

def negP : Poly → Poly
  | [] => []
  | y :: ys => (y.1, -y.2) :: negP ys

def allZero : Poly → Bool
  | [] => true
  | y :: ys => Int.beq' y.2 0 && allZero ys
where
  /-- Kernel-friendly integer equality. -/
  Int.beq' : Int → Int → Bool
    | .ofNat m, .ofNat n => Nat.beq m n
    | .negSucc m, .negSucc n => Nat.beq m n
    | _, _ => false

/-- Semantic equality test: `P - Q` has only zero coefficients. -/
def eqP (P Q : Poly) : Bool := allZero (merge P (negP Q))

def sigmaP : List (Nat × Poly) → Poly
  | [] => []
  | c :: rest => merge (scaleP (c.1 : Int) (mulP c.2 c.2)) (sigmaP rest)

/-- A block of squares `Σ_j c_j L_j²` together with its claimed expansion `part`. -/
structure Chunk where
  sq : List (Nat × Poly)
  part : Poly

def checkChunk (C : Chunk) : Bool := eqP (sigmaP C.sq) C.part

/-- One certificate row: constraint `S`, SOS multiplier `sig`, and the claimed product `prod`. -/
structure Row where
  S : Poly
  sig : Poly
  prod : Poly

def checkProd (R : Row) : Bool := eqP (mulP R.S R.sig) R.prod

def sumPolys : List Poly → Poly
  | [] => []
  | P :: Ps => merge P (sumPolys Ps)

def rowProds : List Row → List Poly
  | [] => []
  | R :: Rs => R.prod :: rowProds Rs

def checkFinal (rows : List Row) (E : Nat) : Bool :=
  Nat.blt 0 E && eqP (sumPolys (rowProds rows)) [((0, 0, 0, 0), (E : Int))]

/-! ## Semantics -/

section
variable (p q r s : ℝ)

def mev (m : Mono) : ℝ := p ^ m.1 * q ^ m.2.1 * r ^ m.2.2.1 * s ^ m.2.2.2

def peval : Poly → ℝ
  | [] => 0
  | x :: xs => (x.2 : ℝ) * mev p q r s x.1 + peval xs

def sigVal : List (Nat × Poly) → ℝ
  | [] => 0
  | c :: rest => (c.1 : ℝ) * peval p q r s c.2 ^ 2 + sigVal rest

variable {p q r s}

lemma mev_madd (a b : Mono) : mev p q r s (madd a b) = mev p q r s a * mev p q r s b := by
  simp only [mev, madd, pow_add]; ring

lemma meq_eq {a b : Mono} (h : meq a b = true) : a = b := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [meq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
    Nat.eq_of_beq_eq_true h4]

lemma peval_mergeGo (x : Mono × Int) (xs : Poly) (rec : Poly → Poly)
    (hrec : ∀ zs, peval p q r s (rec zs) = peval p q r s xs + peval p q r s zs) :
    ∀ ys, peval p q r s (mergeGo x xs rec ys) = peval p q r s (x :: xs) + peval p q r s ys := by
  intro ys
  induction ys with
  | nil => simp [mergeGo, peval]
  | cons y ys ih =>
    simp only [mergeGo]
    cases h1 : mlt x.1 y.1
    · cases h2 : meq x.1 y.1
      · simp only [cond_false, peval, ih]; ring
      · have he := meq_eq h2
        simp only [cond_false, cond_true, peval, hrec, he]; push_cast; ring
    · simp only [cond_true, peval, hrec]; ring

lemma peval_merge : ∀ xs ys : Poly,
    peval p q r s (merge xs ys) = peval p q r s xs + peval p q r s ys
  | [], ys => by simp [merge, peval]
  | x :: xs, ys => by
    simp only [merge]
    exact peval_mergeGo x xs (merge xs) (fun zs => peval_merge xs zs) ys

lemma peval_mulTerm (x : Mono × Int) : ∀ ys : Poly,
    peval p q r s (mulTerm x ys) = (x.2 : ℝ) * mev p q r s x.1 * peval p q r s ys
  | [] => by simp [mulTerm, peval]
  | y :: ys => by
    simp only [mulTerm, peval, peval_mulTerm x ys, mev_madd]; push_cast; ring

lemma peval_mulP : ∀ xs ys : Poly,
    peval p q r s (mulP xs ys) = peval p q r s xs * peval p q r s ys
  | [], ys => by simp [mulP, peval]
  | x :: xs, ys => by
    simp only [mulP, peval_merge, peval_mulTerm, peval_mulP xs ys, peval]; ring

lemma peval_scaleP (c : Int) : ∀ ys : Poly,
    peval p q r s (scaleP c ys) = (c : ℝ) * peval p q r s ys
  | [] => by simp [scaleP, peval]
  | y :: ys => by simp only [scaleP, peval, peval_scaleP c ys]; push_cast; ring

lemma peval_negP : ∀ ys : Poly, peval p q r s (negP ys) = - peval p q r s ys
  | [] => by simp [negP, peval]
  | y :: ys => by simp only [negP, peval, peval_negP ys]; push_cast; ring

lemma allZero_beq {a : Int} (h : allZero.Int.beq' a 0 = true) : a = 0 := by
  cases a with
  | ofNat n =>
    simp only [allZero.Int.beq'] at h
    rw [Nat.eq_of_beq_eq_true h]; rfl
  | negSucc n => simp [allZero.Int.beq'] at h

lemma peval_allZero : ∀ ys : Poly, allZero ys = true → peval p q r s ys = 0
  | [], _ => by simp [peval]
  | y :: ys, h => by
    simp only [allZero, Bool.and_eq_true] at h
    simp only [peval, allZero_beq h.1, peval_allZero ys h.2]; simp

lemma peval_of_eqP {P Q : Poly} (h : eqP P Q = true) : peval p q r s P = peval p q r s Q := by
  have := peval_allZero (p := p) (q := q) (r := r) (s := s) _ h
  rw [peval_merge, peval_negP] at this
  linarith

lemma peval_sigmaP : ∀ l : List (Nat × Poly), peval p q r s (sigmaP l) = sigVal p q r s l
  | [] => by simp [sigmaP, peval, sigVal]
  | c :: rest => by
    simp only [sigmaP, peval_merge, peval_scaleP, peval_mulP, peval_sigmaP rest, sigVal]
    push_cast; ring

lemma sigVal_nonneg : ∀ l : List (Nat × Poly), 0 ≤ sigVal p q r s l
  | [] => by simp [sigVal]
  | c :: rest => by
    simp only [sigVal]
    have := sigVal_nonneg rest
    have : (0 : ℝ) ≤ (c.1 : ℝ) * peval p q r s c.2 ^ 2 := by positivity
    linarith

/-- Pointwise nonnegativity of a polynomial. -/
def NonnegP (P : Poly) : Prop := ∀ p q r s : ℝ, 0 ≤ peval p q r s P

lemma nonneg_chunk {C : Chunk} (h : checkChunk C = true) : NonnegP C.part := by
  intro p q r s
  rw [← peval_of_eqP h, peval_sigmaP]
  exact sigVal_nonneg _

lemma nonneg_nil : NonnegP [] := fun p q r s => by simp [peval]

lemma nonneg_merge {P Q : Poly} (h1 : NonnegP P) (h2 : NonnegP Q) : NonnegP (merge P Q) :=
  fun p q r s => by rw [peval_merge]; linarith [h1 p q r s, h2 p q r s]

lemma nonneg_of_eqP {P Q : Poly} (h : eqP P Q = true) (hP : NonnegP P) : NonnegP Q :=
  fun p q r s => by rw [← peval_of_eqP h]; exact hP p q r s

/-- All rows have a verified product and a nonnegative multiplier. -/
def RowsOK : List Row → Prop
  | [] => True
  | R :: Rs => (checkProd R = true ∧ NonnegP R.sig) ∧ RowsOK Rs

/-- All constraints are `≤ 0` at the point. -/
def RowsNeg (p q r s : ℝ) : List Row → Prop
  | [] => True
  | R :: Rs => peval p q r s R.S ≤ 0 ∧ RowsNeg p q r s Rs

lemma peval_sum_le : ∀ rows : List Row, RowsOK rows → RowsNeg p q r s rows →
    peval p q r s (sumPolys (rowProds rows)) ≤ 0
  | [], _, _ => by simp [sumPolys, rowProds, peval]
  | R :: Rs, ⟨⟨hp, hn⟩, hok⟩, ⟨hS, hneg⟩ => by
    simp only [rowProds, sumPolys, peval_merge]
    have h1 : peval p q r s R.prod = peval p q r s R.S * peval p q r s R.sig := by
      rw [← peval_of_eqP hp, peval_mulP]
    have h2 := hn p q r s
    have h3 := peval_sum_le Rs hok hneg
    rw [h1]
    nlinarith

/-- **Soundness.** If all rows check, the final identity `Σ S_k σ_k = E > 0` checks, and every
constraint is `≤ 0` at a real point, we have a contradiction. -/
theorem rows_contra (rows : List Row) (E : Nat) (hok : RowsOK rows)
    (hfin : checkFinal rows E = true) (hneg : RowsNeg p q r s rows) : False := by
  simp only [checkFinal, Bool.and_eq_true, Nat.blt_eq] at hfin
  have hE := peval_of_eqP (p := p) (q := q) (r := r) (s := s) hfin.2
  have hle := peval_sum_le rows hok hneg
  simp only [peval, mev] at hE
  have : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hfin.1
  push_cast at hE
  linarith

end

end PeraVerification.Sos
