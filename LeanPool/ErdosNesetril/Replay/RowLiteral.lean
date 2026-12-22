/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public meta import Lean

/-! Elaborate rational pattern rows as explicit Lean values. -/

/- The gluing table and the witnesses both use the verified key at the
   specified index. These elaborators construct ordinary Lean arrays.
   The existing gluing checks still verify each upper-triangular cell. -/
open Lean Elab
namespace ENReplay.RowLiteral
public meta section

private def nil (t : Expr) : Expr := mkApp (mkConst `List.nil [.zero]) t

private def cons (t x xs : Expr) : Expr :=
  mkApp3 (mkConst `List.cons [.zero]) t x xs

private def listType (t : Expr) : Expr := mkApp (mkConst `List [.zero]) t

private def array (t xs : Expr) : Expr := mkApp2 (mkConst `Array.mk [.zero]) t xs

private def product (t u : Expr) : Expr := mkApp2 (mkConst `Prod [.zero,.zero]) t u

private def pair (t u x y : Expr) : Expr := mkApp4 (mkConst `Prod.mk [.zero,.zero]) t u x y

private def cells (s : String) (ty : Expr) (cell : List String → Option Expr) :
    Term.TermElabM Expr := do
  let mut xs := nil ty
  for line in (s.splitOn ";").reverse do
    let some x := cell (if line.isEmpty then [] else line.splitOn " ") |
      throwError "invalid gluing row cell {line}"
    xs := cons ty x xs
  return array ty xs

private def key (s : String) : Option Expr := do
  guard (s.length == 6 && s.startsWith "v" && (s.drop 1).toString.toNat?.isSome)
  return mkConst (`EN.Certificate.SharedKeys ++ Name.mkSimple s)

private def permType := mkConst `EN.Certificate.ReplayPermutation

/-- Elaborate a gluing row of verified keys paired with empty witnesses. -/
elab "replayRowKeys% " s:str : term => do
  let t := mkConst `EN.Certificate.PatternKey
  let u := product (mkConst `Nat) permType
  let ty := product (listType t) (listType u)
  cells s.getString ty fun ws => do
    let mut ks := nil t
    for w in ws.reverse do
      ks := cons t (mkApp (mkConst `EN.Certificate.VerifiedReplayKey.key) (← key w)) ks
    return pair (listType t) (listType u) ks (nil u)

private def digits (s : String) : Option Expr := do
  let t := mkConst `Nat
  let mut xs := nil t
  for c in s.toList.reverse do
    guard ('0' ≤ c && c ≤ '6')
    xs := cons t (mkRawNatLit (c.toNat - 48)) xs
  return array t xs

private def move (ws : List String) : Option Expr := do
  let [x] := ws | none
  if x.startsWith "m" then
    guard (x.drop 1).toString.toNat?.isSome
    return mkConst (`EN.Certificate.RowMoves000325 ++ Name.mkSimple x)
  guard ((x.startsWith "EN.Certificate.ReplayGluingRows.Block" && x.contains ".MaskMoves.Part") ||
    x.startsWith "EN.Certificate.RowMoves326337.m")
  return mkConst x.toName

private def perm (ws : List String) : Option Expr := do
  let [x,y] := ws | none
  return mkApp2 (mkConst `EN.Certificate.ReplayPermutation.mk) (← digits x) (← digits y)

private def witnesses (s : String) (u : Expr) (decode : List String → Option Expr) :
    Term.TermElabM Expr := do
  let t := mkConst `EN.Certificate.VerifiedReplayKey
  let p := product t u
  cells s (listType p) fun ws => do
    let mut ys := nil p
    for w in ws.reverse do
      let v :: rest := w.splitOn "/" | none
      ys := cons p (pair t u (← key v) (← decode rest)) ys
    return ys

/-- Elaborate the checked mask moves used in a gluing row. -/
elab "replayRowMoves% " s:str : term =>
  witnesses s.getString (mkConst `EN.Certificate.CheckedMaskMove) move

/-- Elaborate the explicit permutations used in a gluing row. -/
elab "replayRowPerms% " s:str : term =>
  witnesses s.getString permType perm

end
end ENReplay.RowLiteral
