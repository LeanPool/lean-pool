/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public meta import Lean

/-! Elaborate packed rows as ordinary Lean lists of integers. -/

/- Exact integer data only. All matrix proofs are checked as before. -/
open Lean Elab
public meta section
/-- Elaborate a space-separated row of exact integer matrix entries. -/
elab "integerRow% " s:str : term => do
  let mut xs := mkApp (mkConst `List.nil [.zero]) (mkConst `Int)
  for token in (s.getString.splitOn " ").reverse do
    let some z := token.toInt? | throwError "expected a signed decimal integer"
    let e := match z with
      | .ofNat n => mkApp (mkConst `Int.ofNat) (mkRawNatLit n)
      | .negSucc n => mkApp (mkConst `Int.negSucc) (mkRawNatLit n)
    xs := mkApp3 (mkConst `List.cons [.zero]) (mkConst `Int) e xs
  return xs
end
