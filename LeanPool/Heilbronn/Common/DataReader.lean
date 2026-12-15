/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public meta import Lean

/-!
# Elaborating weighted certificate literals

The certificate blocks contain the upstream decimal rows split into string literals.
Integer weights and indices become raw literals. The kernel checks each certificate
against the geometric statement that uses it.

The literal constructors are adapted from the upstream text reader, which is based on
`SquaresInCircles/Eight/Certificates/Readers.lean` in
<https://github.com/vltanh/lean4-squares-in-circles>.
-/

public meta section

open Lean Elab Term

namespace Heilbronn.DataReader

/-- The integer `z` as a constructor applied to a raw natural-number literal. -/
def intLit (z : Int) : Expr :=
  if 0 ≤ z then mkApp (Lean.mkConst ``Int.ofNat) (mkRawNatLit z.toNat)
  else mkApp (Lean.mkConst ``Int.negSucc) (mkRawNatLit (z.natAbs - 1))

/-- The list `[x₀, …, xₙ]` of elements of type `ty`. -/
def listLit (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (Lean.mkConst ``List.cons [.zero]) ty x acc)
    (mkApp (Lean.mkConst ``List.nil [.zero]) ty)

/-- The pair `(a, b)` of types `α` and `β`. -/
def pairLit (α β a b : Expr) : Expr :=
  mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) α β a b

/-- The integers of one line, separated by spaces. -/
def parseLine (file : String) (n : Nat) (line : String) : TermElabM (List Int) :=
  ((line.splitOn " ").filter (· ≠ "")).mapM fun s =>
    match s.toInt? with
    | some z => pure z
    | none => throwError "{file}, line {n + 1}: not an integer: {s}"

/-- Parse the decimal rows of a certificate without elaborating each integer as a numeral. -/
private def readRows (pieces : Array (TSyntax `str)) : TermElabM (List (List Int)) := do
  let text := String.join (pieces.toList.map (·.getString))
  let lines := (text.splitOn "\n").filter (fun line => !line.trimAscii.isEmpty)
  lines.zipIdx.mapM fun (line, index) => parseLine "certificate" index line

/-- Build weighted lists of indices with one coefficient and its indices in each row. -/
syntax (name := termRows) "term_rows% " "[" str,* "]" : term

/-- Elaborate decimal certificate rows into weights paired with natural-number indices. -/
@[term_elab termRows] def elabTermRows : TermElab := fun stx _ => do
  let `(term_rows% [$pieces:str,*]) := stx | throwUnsupportedSyntax
  let rows ← readRows pieces.getElems
  let natTy := Lean.mkConst ``Nat
  let intTy := Lean.mkConst ``Int
  let idxTy := mkApp (Lean.mkConst ``List [.zero]) natTy
  let rowTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) intTy idxTy
  let items ← rows.mapM fun r => do
    let some w := r.head? | throwError "term_rows%: empty row"
    if r.tail.any (· < 0) then throwError "term_rows%: negative index"
    return pairLit intTy idxTy (intLit w) (listLit natTy (r.tail.map (mkRawNatLit ∘ Int.toNat)))
  return listLit rowTy items

end Heilbronn.DataReader
