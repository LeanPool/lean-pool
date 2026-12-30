/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import Lean
public meta import Lean
public meta import LeanPool.TernaryGoldbachCompletion.FastHex
public import LeanPool.TernaryGoldbachCompletion.ScaledData

/-! # ScaledLiteral

Part of the certified ternary Goldbach development. -/

@[expose] public section

open Lean Meta Elab Term
namespace ScaledGrid

private meta def numeralI (s : String) : Option Expr := do
  match ← s.toInt? with
  | .ofNat n => return mkApp (Lean.mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => return mkApp (Lean.mkConst ``Int.negSucc) (mkRawNatLit n)

private meta def numeralN (s : String) : Option Expr := do return mkRawNatLit (←s.toNat?)

private meta def boundLiteral (l h : String) : Option Expr := do
  return mkApp2 (Lean.mkConst ``Bounds.mk) (←numeralI l) (←numeralI h)

private meta def entryLiteral (row : String) : Option Expr := do
  let [x, l, h] := row.splitOn "," | none
  return mkApp2 (Lean.mkConst ``Entry.mk) (←numeralI x) (←boundLiteral l h)

private meta def nodeLiteral (row : String) : Option Expr := do
  let [tag, il, ih, a, b, l, h] := row.splitOn "," | none
  let op ← match tag with
    | "lit" => pure (Lean.mkConst ``Op.lit) | "pi" => pure (Lean.mkConst ``Op.pi)
    | "add" => pure (Lean.mkConst ``Op.add) | "neg" => pure (Lean.mkConst ``Op.neg)
    | "mul" => pure (Lean.mkConst ``Op.mul) | "inv" => pure (Lean.mkConst ``Op.inv)
    | "min" => pure (Lean.mkConst ``Op.min) | "max" => pure (Lean.mkConst ``Op.max)
    | "sqrt" => pure (Lean.mkConst ``Op.sqrt)
    | "exp" => do pure (mkApp2 (Lean.mkConst ``Op.exp) (←numeralN il) (←numeralN ih))
    | "log" => do pure (mkApp2 (Lean.mkConst ``Op.log) (←numeralN il) (←numeralN ih))
    | "atan" => do pure (mkApp2 (Lean.mkConst ``Op.atan) (←numeralN il) (←numeralN ih))
    | _ => none
  return mkApp4 (Lean.mkConst ``Node.mk) op (←numeralN a) (←numeralN b) (←boundLiteral l h)

private meta def records (type : Name) (parse : String → Option Expr) (s : TSyntax `str) :
  TermElabM Expr := do
  let fields := s.getString.splitOn ";"
  let some rows := fields.mapM parse | throwErrorAt s "Invalid numerical record"
  let ty := Lean.mkConst type
  return mkApp2 (Lean.mkConst ``Array.mk [.zero]) ty (← mkListLit ty rows)

/-- Read a table of arithmetic nodes from semicolon-delimited fixed-point records. -/
elab "scaledNodes% " s:str : term => records ``Node nodeLiteral s
/-- Read a table of argument and enclosure pairs from fixed-point records. -/
elab "scaledEntries% " s:str : term => records ``Entry entryLiteral s
/-- Read the entries in a list of string pages as one table. -/
macro "scaledEntriesPages% " "[" pages:term,+ "]" : term => do
  `(scaledEntries% $(← SmallGoldbach.joinStringPages pages.getElems))
/-- Read a table of natural indices from semicolon-delimited records. -/
elab "scaledIds% " s:str : term => records ``Nat numeralN s

/-- Read an exact natural numeral from a string that can contain Lean string gaps. -/
elab "scaledNat% " s:str : term => do
  let some n := numeralN s.getString | throwErrorAt s "Invalid natural numeral"
  return n

/-- Read a table of signed integers from semicolon-delimited records. -/
elab "scaledIntegers% " s:str : term => records ``Int numeralI s

end ScaledGrid
