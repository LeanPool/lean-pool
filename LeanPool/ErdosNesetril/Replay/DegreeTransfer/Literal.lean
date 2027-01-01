/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public meta import Lean.Elab.Term

/-! Read the two columns independently. Each literal elaborates to ordinary
    data constructors and references to declarations from the catalogue
    or the tables of checked moves. No proof is generated here. -/
open Lean Elab
namespace DegreeLiteral
public meta section

private def digits (s : String) : Bool := !s.isEmpty && s.toList.all Char.isDigit

private def key (s : String) : Term.TermElabM Expr := do
  unless s.length == 5 && digits s do throwError "invalid catalogue index {s}"
  return mkConst (Name.str `EN.Certificate.SharedKeys ("v" ++ s))

private def move (s : String) : Term.TermElabM Expr := do
  let [page, pos] := s.splitOn "." | throwError "invalid move {s}"
  let label := (page.take 1).toString
  let index := (page.drop 1).toString
  unless digits index && digits pos do throwError "invalid move {s}"
  if label == "B" then
    return mkConst (Name.str (Name.str `EN.Certificate.ReplayDegreeMaskMoves ("Rows" ++ index))
      ("maskMove" ++ pos))
  unless label == "P" || label == "R" do throwError "unknown move table {s}"
  let entry := (if label == "P" then "m" else "r") ++ pos
  return mkConst (Name.str (Name.str `EN.Certificate.DegreeTransfer page) entry)

private def terms (s : String) : Term.TermElabM Expr := do
  let a := mkConst `EN.Certificate.PatternKey
  let b := mkConst `Int
  let pair := mkApp2 (mkConst `Prod [.zero,.zero]) a b
  let mut l := mkApp (mkConst `List.nil [.zero]) pair
  for term in (s.splitOn ";").reverse do
    let [idx, wt] := term.splitOn " " | throwError "invalid term {term}"
    let some n := wt.toInt? | throwError "invalid weight {wt}"
    let val := match n with
      | .ofNat k => mkApp (mkConst `Int.ofNat) (mkRawNatLit k)
      | .negSucc k => mkApp (mkConst `Int.negSucc) (mkRawNatLit k)
    let k := mkApp (mkConst `EN.Certificate.VerifiedReplayKey.key) (← key idx)
    let x := mkApp4 (mkConst `Prod.mk [.zero,.zero]) a b k val
    l := mkApp3 (mkConst `List.cons [.zero]) pair x l
  return mkApp2 (mkConst `Array.mk [.zero]) pair l

private def witnesses (s : String) : Term.TermElabM Expr := do
  let a := mkConst `EN.Certificate.VerifiedReplayKey
  let b := mkConst `EN.Certificate.CheckedMaskMove
  let pair := mkApp2 (mkConst `Prod [.zero,.zero]) a b
  let mut l := mkApp (mkConst `List.nil [.zero]) pair
  for term in (s.splitOn ";").reverse do
    let [idx, which] := term.splitOn " " | throwError "invalid witness {term}"
    let x := mkApp4 (mkConst `Prod.mk [.zero,.zero]) a b (← key idx) (← move which)
    l := mkApp3 (mkConst `List.cons [.zero]) pair x l
  return l

/-- Elaborate a degree-transfer row as pairs of pattern keys and integer coefficients. -/
elab "degreeTerms% " s:str : term => terms s.getString

/-- Elaborate the checked relabeling witnesses for a degree-transfer row. -/
elab "degreeWitnesses% " s:str : term => witnesses s.getString
end
end DegreeLiteral
