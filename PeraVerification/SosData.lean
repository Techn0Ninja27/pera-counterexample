import Lean
import PeraVerification.SosChecker

/-!
# Fast loading of large SOS certificate data

Elaborating a list literal with tens of thousands of numerals through the term elaborator is
slow. The commands `sos_poly NAME := "…"` and `sos_chunk NAME := "…"` instead parse a
whitespace-separated token string and build the `Poly` / `Chunk` expression directly (raw `Nat` literals, `Int.ofNat`/`Int.negSucc`,
`Prod.mk`, `List.cons`), then adds it as an ordinary definition. The kernel type-checks this
definition like any other, so this command is not part of the trusted base: every theorem about
`NAME` is checked by the kernel against the definition's actual value.

Token format: a polynomial is `<#entries> (e₀ e₁ e₂ e₃ coeff)*`; a chunk is `<#squares>`, then
per square `<c> <polynomial>`, then the expansion `<polynomial>`.
-/

namespace PeraVerification.Sos

open Lean Elab Command

private def natTy : Expr := mkConst ``Nat
private def intTy : Expr := mkConst ``Int
private def prodTy (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [levelZero, levelZero]) a b
private def prodMk (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [levelZero, levelZero]) a b x y
private def monoTy : Expr := prodTy natTy (prodTy natTy (prodTy natTy natTy))
private def entryTy : Expr := prodTy monoTy intTy
private def polyTy : Expr := mkApp (mkConst ``List [levelZero]) entryTy
private def sqTy : Expr := prodTy natTy polyTy

private def listE (ty : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [levelZero]) ty x acc)
    (mkApp (mkConst ``List.nil [levelZero]) ty)

private def intE : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

private def monoE (e0 e1 e2 e3 : Nat) : Expr :=
  prodMk natTy (prodTy natTy (prodTy natTy natTy)) (mkRawNatLit e0)
    (prodMk natTy (prodTy natTy natTy) (mkRawNatLit e1)
      (prodMk natTy natTy (mkRawNatLit e2) (mkRawNatLit e3)))

structure Reader where
  toks : Array String
  pos : Nat := 0

private def Reader.next (r : Reader) : Except String (String × Reader) :=
  if h : r.pos < r.toks.size then .ok (r.toks[r.pos], { r with pos := r.pos + 1 })
  else .error "unexpected end of data"

private def Reader.nat (r : Reader) : Except String (Nat × Reader) := do
  let (t, r) ← r.next
  match t.toNat? with
  | some n => pure (n, r)
  | none => throw s!"bad nat {t}"

private def Reader.int (r : Reader) : Except String (Int × Reader) := do
  let (t, r) ← r.next
  match t.toInt? with
  | some n => pure (n, r)
  | none => throw s!"bad int {t}"

private def Reader.poly (r0 : Reader) : Except String (Expr × Reader) := do
  let (n, r1) ← r0.nat
  let mut r := r1
  let mut acc : Array Expr := #[]
  for _ in [0:n] do
    let (e0, r') ← r.nat; let (e1, r') ← r'.nat; let (e2, r') ← r'.nat; let (e3, r') ← r'.nat
    let (c, r') ← r'.int
    acc := acc.push (prodMk monoTy intTy (monoE e0 e1 e2 e3) (intE c))
    r := r'
  pure (listE entryTy acc, r)

private def tokens (s : String) : Array String :=
  ((s.split Char.isWhitespace).filter (· ≠ "")).toArray

private def addDef (name : Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .defnDecl {
    name, levelParams := [], type, value, hints := .abbrev, safety := .safe }

/-- `sos_poly NAME := "n (e₀ e₁ e₂ e₃ c)*"` defines `NAME : Poly`. -/
elab "sos_poly " id:ident " := " s:str : command => do
  let ns ← getCurrNamespace
  match (({ toks := tokens s.getString } : Reader).poly) with
  | .error e => throwError e
  | .ok (P, r) =>
    if r.pos != r.toks.size then throwError "trailing data"
    addDef (ns ++ id.getId) polyTy P

/-- `sos_chunk NAME := "k (c poly)^k poly"` defines `NAME : Chunk` (squares, then expansion). -/
elab "sos_chunk " id:ident " := " s:str : command => do
  let ns ← getCurrNamespace
  let res : Except String Expr := do
    let r0 : Reader := { toks := tokens s.getString }
    let (k, r1) ← r0.nat
    let mut r := r1
    let mut sqs : Array Expr := #[]
    for _ in [0:k] do
      let (c, r') ← r.nat
      let (L, r') ← r'.poly
      sqs := sqs.push (prodMk natTy polyTy (mkRawNatLit c) L)
      r := r'
    let (part, r') ← r.poly
    if r'.pos != r'.toks.size then throw "trailing data"
    pure (mkApp2 (mkConst ``PeraVerification.Sos.Chunk.mk) (listE sqTy sqs) part)
  match res with
  | .error e => throwError e
  | .ok v => addDef (ns ++ id.getId) (mkConst ``PeraVerification.Sos.Chunk) v

end PeraVerification.Sos
