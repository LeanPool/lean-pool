/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public meta import Lean

/-! Elaborate exact rational replay data as ordinary Lean values. -/

/- Write reduced rational data directly. The kernel checks nonzero
   denominators and coprimality of the two numerals at construction.
   General inputs retain mkRat and its normalization. -/
open Lean Elab
namespace ReplayLiteral
public meta section

private def natList (xs : List Nat) : Expr :=
  xs.foldr (fun x l => mkApp3 (mkConst `List.cons [.zero]) (mkConst `Nat) (mkRawNatLit x) l)
    (mkApp (mkConst `List.nil [.zero]) (mkConst `Nat))

private def ratExpr (n : Int) (d : Nat) : Expr :=
  let val := match n with
    | .ofNat k => mkApp (mkConst `Int.ofNat) (mkRawNatLit k)
    | .negSucc k => mkApp (mkConst `Int.negSucc) (mkRawNatLit k)
  if d != 0 && n.natAbs.gcd d == 1 then
    let nz := mkApp (mkConst `Nat.succ_ne_zero) (mkRawNatLit (d - 1))
    let cop := mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Nat) (mkRawNatLit 1)
    mkApp4 (mkConst `Rat.mk') val (mkRawNatLit d) nz cop
  else
    mkApp2 (mkConst `mkRat) val (mkRawNatLit d)

private def decode (s : String) (pattern : Bool) : Option Expr := do
  let fields := s.splitOn " "
  let n ← (← fields[0]?).toInt?
  let d ← (← fields[1]?).toNat?
  guard (d != 0)
  let ns ← (fields.drop 2).mapM String.toNat?
  let pair := mkConst `Prod.mk [.zero, .zero]
  if pattern then
    let a :: b :: c :: e :: leaves := ns | none
    guard (leaves.length == a)
    let array := mkApp2 (mkConst `Array.mk [.zero]) (mkConst `Nat) (natList leaves)
    let key := mkApp5 (mkConst `EN.Certificate.PatternKey.mk)
      (mkRawNatLit a) (mkRawNatLit b) (mkRawNatLit c) (mkRawNatLit e) array
    return mkApp4 pair (mkConst `EN.Certificate.PatternKey) (mkConst `Rat) key (ratExpr n d)
  else
    let [i] := ns | none
    return mkApp4 pair (mkConst `Nat) (mkConst `Rat) (mkRawNatLit i) (ratExpr n d)


/- Short forms of the same closed data. A negative denominator field -e
   denotes 2^e. A size-seven key omits its seven zero leaves. Smaller keys
   use the full base-eight order code and recover exactly 'active' digits. -/
private def zeroSeven : Expr :=
  mkApp2 (mkConst `Array.mk [.zero]) (mkConst `Nat) (natList [0,0,0,0,0,0,0])

private def unpackKey (x : Nat) : Option Expr := do
  let seven := x < 2147483648
  let hi := if seven then x else x / 2097152
  let a := if seven then 7 else hi / 2147483648
  guard (2 ≤ a && a ≤ 7)
  let mask := hi / 1024 % 2097152
  let fst := hi / 32 % 32
  let snd := hi % 32
  let leaves ← if seven then pure zeroSeven else do
    guard (a < 7)
    let mut u := x % 2097152
    let mut ds := []
    for _ in [:a] do
      ds := (u % 8) :: ds
      u := u / 8
    guard (u == 0)
    pure (mkApp2 (mkConst `Array.mk [.zero]) (mkConst `Nat) (natList ds))
  return mkApp5 (mkConst `EN.Certificate.PatternKey.mk)
    (mkRawNatLit a) (mkRawNatLit mask) (mkRawNatLit fst) (mkRawNatLit snd) leaves

private def unpack (s : String) (pattern : Bool) : Option Expr := do
  let [ns, ds, xs] := s.splitOn " " | none
  let n ← ns.toInt?
  let raw ← ds.toInt?
  guard (raw != 0 && raw ≥ -4096)
  let d := if raw < 0 then 2 ^ raw.natAbs else raw.natAbs
  let x ← xs.toNat?
  let k ← if pattern then unpackKey x else pure (mkRawNatLit x)
  let t := mkConst (if pattern then `EN.Certificate.PatternKey else `Nat)
  return mkApp4 (mkConst `Prod.mk [.zero, .zero]) t (mkConst `Rat) k (ratExpr n d)

private def rows (s : String) (pattern : Bool) (compact : Bool := false) : Term.TermElabM Expr := do
  let key := mkConst (if pattern then `EN.Certificate.PatternKey else `Nat)
  let pair := mkApp2 (mkConst `Prod [.zero,.zero]) key (mkConst `Rat)
  let mut l := mkApp (mkConst `List.nil [.zero]) pair
  for line in (s.splitOn ";").reverse do
    let some x := (if compact then unpack line pattern else decode line pattern)
      | throwError "invalid rational row {line}"
    l := mkApp3 (mkConst `List.cons [.zero]) pair x l
  return l

/-- Elaborate rational rows with explicit pattern keys. -/
elab "patternRows% " s:str : term => rows s.getString true

/-- Elaborate rational rows with natural-number indices. -/
elab "indexRows% " s:str : term => rows s.getString false

/-- Elaborate compact rational rows with explicit pattern keys. -/
elab "packedPatterns% " s:str : term => rows s.getString true true

/-- Elaborate compact rational rows with natural-number indices. -/
elab "packedIndices% " s:str : term => rows s.getString false true
end
end ReplayLiteral

open Lean Elab
namespace ReplayLiteral
public meta section

private def keyList (xs : List String) : Option Expr := do
  let ty := mkConst `EN.Certificate.PatternKey
  let mut l := mkApp (mkConst `List.nil [.zero]) ty
  for x in xs.reverse do
    guard (x.startsWith "v" && (x.drop 1).toString.toNat?.isSome)
    let k := mkConst (`EN.Certificate.SharedKeys ++ Name.mkSimple x)
    let p := mkApp (mkConst `EN.Certificate.VerifiedReplayKey.key) k
    l := mkApp3 (mkConst `List.cons [.zero]) ty p l
  return l

/-- Elaborate rows of pattern keys from verified shared-key references. -/
elab "keyRows% " s:str : term => do
  let ty := mkApp (mkConst `List [.zero]) (mkConst `EN.Certificate.PatternKey)
  let mut l := mkApp (mkConst `List.nil [.zero]) ty
  for line in (s.getString.splitOn ";").reverse do
    let some r := keyList (line.splitOn " ") | throwError "invalid shared-key row {line}"
    l := mkApp3 (mkConst `List.cons [.zero]) ty r l
  return l
end
end ReplayLiteral
