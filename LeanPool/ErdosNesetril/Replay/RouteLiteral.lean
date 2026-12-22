/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public meta import Lean

/-! Scan the stored routes with the certificate predicate and verify the selected cells. -/

/- Construct ordinary route arrays from decimal indices and binary move lists.
   Each entry is still checked by the original route theorem. -/
open Lean Elab
namespace ENReplay.RouteLiteral
public meta section

private def build (n : Nat) (digits : Array Expr) (s : String) : Term.TermElabM Expr := do
  let size := mkRawNatLit n
  let index := mkApp (mkConst `Fin) size
  let route := mkApp (mkConst `EN.Certificate.VerifiedFlagAction.Route) size
  let mut rs := mkApp (mkConst `List.nil [.zero]) route
  for token in (s.splitOn ";").reverse do
    let [r, moves] := token.splitOn ":" | throwError "malformed route"
    let some rid := r.toNat? | throwError "invalid representative index"
    let mut steps := mkApp (mkConst `List.nil [.zero]) index
    for digit in moves.toList.reverse do
      let i := if digit == '0' then 0 else if digit == '1' then 1 else 2
      let some x := digits[i]? | throwError "invalid route digit {digit}"
      steps := mkApp3 (mkConst `List.cons [.zero]) index x steps
    let item := mkApp3 (mkConst `EN.Certificate.VerifiedFlagAction.Route.mk) size (mkRawNatLit
      rid) steps
    rs := mkApp3 (mkConst `List.cons [.zero]) route item rs
  return mkApp2 (mkConst `Array.mk [.zero]) route rs

/-- Elaborate flag-action routes with one available move. -/
elab "singleRoutes% " s:str : term => do
  let zero ← Term.elabTerm (← `((0 : Fin 1))) none
  build 1 #[zero] s.getString

/-- Elaborate flag-action routes with two available moves. -/
elab "doubleRoutes% " s:str : term => do
  let zero ← Term.elabTerm (← `((0 : Fin 2))) none
  let one ← Term.elabTerm (← `((1 : Fin 2))) none
  build 2 #[zero, one] s.getString

end
end ENReplay.RouteLiteral
