/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import LeanPool.DistinctDistances.S4RowBuilder

/-!
# Data terms for the `1/40` certificate

The certificate data of Theorem S4 (grid points, bands, chord conditions and the weighted row
tags of each case) is written in the generated Lean files as string literals. The term
elaborators of this file turn such a string into a term:

* `s4_qtree% "n d …"`: an `LTree ℚ` of the rationals `n/d` (one pair per line);
* `s4_ntree3% "a b c …"`: an `LTree (Nat × Nat × Nat)` (one triple per line);
* `s4_ctree% "n₁ d₁ n₂ d₂ n₃ d₃ …"`: an `LTree (ℚ × ℚ × ℚ)` (one triple per line);
* `s4_rows% "z tag args …"`: a balanced `WTree Tag` of weighted row tags (one per line).

Large tables supply a list of named string chunks in row order instead of a single literal.
The elaborators only build terms; the kernel checks every use of the data. `LTree` stores
the entry of index `i` at the path of the binary digits of `i`, lowest digit first, so that
`LTree.get` is a short kernel computation.
-/

@[expose] public section

namespace Esgk.S4

open Lean Elab Term Meta

/-- A binary tree with values at the leaves. -/
inductive LTree (α : Type) where
  | leaf (a : α)
  | node (l r : LTree α)

/-- The entry of index `k`: the lowest binary digit of `k` picks the subtree. -/
noncomputable def LTree.get {α : Type} (t : LTree α) : Nat → α :=
  LTree.rec (motive := fun _ ↦ Nat → α) (fun a _ ↦ a)
    (fun _ _ fl fr k ↦ bif Nat.beq (k % 2) 0 then fl (k / 2) else fr (k / 2)) t

meta section

/-- Source text for a generated certificate table. -/
declare_syntax_cat certificateText

/-- A table supplied as a single string literal. -/
syntax str : certificateText

/-- A table supplied as an ordered list of names of string literals. -/
syntax "[" ident,+ "]" : certificateText

/-- Read a table literal or join its named literal chunks in row order. -/
def readCertificateText (source : TSyntax `certificateText) : TermElabM String := do
  match source with
  | `(certificateText| $literal:str) => return literal.getString
  | `(certificateText| [$[$chunks:ident],*]) => withoutExporting do
      -- The elaborated table contains the parsed rows, so the string chunks can stay private.
      let parts ← chunks.mapM fun chunk ↦ withRef chunk do
        let name ← realizeGlobalConstNoOverloadWithInfo chunk
        let .lit (.strVal text) := (← getConstInfoDefn name).value.consumeMData
          | throwError "expected a certificate string literal"
        return text
      return String.intercalate "\n" parts.toList
  | _ => throwUnsupportedSyntax

/-- A natural-number literal for a certificate entry. -/
def naturalExpression (n : Nat) : Expr := mkRawNatLit n

/-- The rational constructor term `mkRat n d` for a nonnegative entry. -/
def rationalExpression (n d : Nat) : Expr :=
  mkApp2 (Lean.mkConst ``mkRat) (mkApp (Lean.mkConst ``Int.ofNat) (naturalExpression n))
    (naturalExpression d)

/-- Split one certificate line into its nonempty space-delimited fields. -/
def splitWords (line : String) : List String :=
  (line.splitOn " ").filter (· ≠ "")

/-- Read the nonempty rows of a certificate and keep their literal line numbers. -/
def certificateRows (text : String) : TermElabM (List (Nat × List String)) := do
  let rows := (text.splitOn "\n").zipIdx.filterMap fun (line, index) ↦
    match splitWords line with
    | [] => none
    | fields => some (index + 1, fields)
  if rows.isEmpty then throwError "empty certificate table"
  return rows

/-- Read a natural field with a diagnostic pointing to the input row. -/
def parseNatural (row : Nat) (field : String) : TermElabM Nat := do
  let some value := field.toNat? | throwError "certificate row {row}: invalid natural '{field}'"
  return value

/-- Read exactly the declared number of natural-number fields. -/
def parseFields (row count : Nat) (fields : List String) : TermElabM (Array Nat) := do
  unless fields.length == count do
    throwError "certificate row {row}: expected {count} fields, got {fields.length}"
  fields.toArray.mapM (parseNatural row)

/-- Build a rational literal with a nonzero denominator. -/
def checkedRational (row numerator denominator : Nat) : TermElabM Expr := do
  if denominator == 0 then throwError "certificate row {row}: zero denominator"
  return rationalExpression numerator denominator

/-- The tree with `xs[i]` at the path of the binary digits of `i` (lowest first); `xs` is
padded to a power of two with its last entry. -/
def lowBitExpressionTree (ty : Expr) (xs : Array Expr) : Expr :=
  let leafE (a : Expr) : Expr := mkApp2 (Lean.mkConst ``LTree.leaf) ty a
  let rec /-- Split a power-of-two array by successive low index bits. -/
      go (ys : Array Expr) : Expr :=
    if ys.size ≤ 1 then leafE ys[0]!
    else
      let ev := (Array.range (ys.size / 2)).map (fun i ↦ ys[2 * i]!)
      let od := (Array.range (ys.size / 2)).map (fun i ↦ ys[2 * i + 1]!)
      mkApp3 (Lean.mkConst ``LTree.node) ty (go ev) (go od)
    termination_by ys.size
    decreasing_by all_goals simp only [Array.size_map, Array.size_range]; omega
  Id.run do
    let mut ys := xs
    let mut sz := 1
    while sz < ys.size do sz := 2 * sz
    while ys.size < sz do ys := ys.push ys[ys.size - 1]!
    return go ys

/-- The constructor term for a pair with the supplied component types. -/
def productExpression (α β : Expr) (a b : Expr) : Expr :=
  mkApp4 (Lean.mkConst ``Prod.mk [Level.zero, Level.zero]) α β a b

/-- The product type of two certificate component types. -/
def productType (α β : Expr) : Expr := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) α β

/-- Elaborate rational pairs into a low-bit-indexed tree. -/
elab "s4_qtree% " s:certificateText : term => do
  let xs ← (← certificateRows (← readCertificateText s)).toArray.mapM fun (row, words) ↦ do
    let fields ← parseFields row 2 words
    checkedRational row fields[0]! fields[1]!
  return lowBitExpressionTree (Lean.mkConst ``Rat) xs

/-- Elaborate triples of natural numbers into a low-bit-indexed tree. -/
elab "s4_ntree3% " s:certificateText : term => do
  let nat := Lean.mkConst ``Nat
  let xs ← (← certificateRows (← readCertificateText s)).toArray.mapM fun (row, words) ↦ do
    let fields ← parseFields row 3 words
    return productExpression nat (productType nat nat) (naturalExpression fields[0]!)
      (productExpression nat nat (naturalExpression fields[1]!) (naturalExpression fields[2]!))
  return lowBitExpressionTree (productType nat (productType nat nat)) xs

/-- Elaborate triples of rational numbers into a low-bit-indexed tree. -/
elab "s4_ctree% " s:certificateText : term => do
  let q := Lean.mkConst ``Rat
  let xs ← (← certificateRows (← readCertificateText s)).toArray.mapM fun (row, words) ↦ do
    let fields ← parseFields row 6 words
    let first ← checkedRational row fields[0]! fields[1]!
    let second ← checkedRational row fields[2]! fields[3]!
    let third ← checkedRational row fields[4]! fields[5]!
    return productExpression q (productType q q) first (productExpression q q second third)
  return lowBitExpressionTree (productType q (productType q q)) xs

/-- The constructor and the number of arguments of a tag name. -/
def tagConstructor : String → Option (Name × Nat)
  | "amono" => some (``Tag.amono, 2)
  | "xmono" => some (``Tag.xmono, 2)
  | "xpos" => some (``Tag.xpos, 1)
  | "xleq" => some (``Tag.xleq, 1)
  | "a2lo" => some (``Tag.a2lo, 1)
  | "mlo" => some (``Tag.mlo, 0)
  | "layer" => some (``Tag.layer, 2)
  | "pa" => some (``Tag.pa, 4)
  | "pb" => some (``Tag.pb, 4)
  | "pc" => some (``Tag.pc, 4)
  | "aa" => some (``Tag.aa, 5)
  | "jj" => some (``Tag.jj, 5)
  | "ab1" => some (``Tag.ab1, 2)
  | "ab2" => some (``Tag.ab2, 1)
  | "ab3" => some (``Tag.ab3, 3)
  | "ab4" => some (``Tag.ab4, 3)
  | "ab6u" => some (``Tag.ab6u, 2)
  | "ab6v" => some (``Tag.ab6v, 3)
  | "caselo" => some (``Tag.caselo, 0)
  | "casehi" => some (``Tag.casehi, 0)
  | _ => none

/-- Combine a nonempty array interval into a balanced constructor tree. -/
def balancedExpressionTree (node : Expr → Expr → Expr) (xs : Array Expr) (lo hi : Nat) :
    Expr :=
  if hi - lo ≤ 1 then xs[lo]!
  else
    let m := (lo + hi) / 2
    node (balancedExpressionTree node xs lo m) (balancedExpressionTree node xs m hi)
termination_by hi - lo
decreasing_by all_goals omega

/-- Elaborate weighted geometric row tags into a balanced certificate tree. -/
elab "s4_rows% " s:certificateText : term => do
  let tagT := Lean.mkConst ``Tag
  let mut leaves : Array Expr := #[]
  for (row, words) in ← certificateRows (← readCertificateText s) do
    let weight :: name :: args := words
      | throwError "certificate row {row}: expected a weight and tag"
    let some (constructor, count) := tagConstructor name
      | throwError "certificate row {row}: unknown tag '{name}'"
    let terms := (← parseFields row count args).map naturalExpression
    let tag := mkAppN (Lean.mkConst constructor) terms
    let weight ← parseNatural row weight
    leaves := leaves.push
      (mkApp3 (Lean.mkConst ``FarkasPackedCheck.WTree.leaf) tagT
        (naturalExpression weight) tag)
  return balancedExpressionTree (mkApp3 (Lean.mkConst ``FarkasPackedCheck.WTree.node) tagT)
    leaves 0 leaves.size

end

end Esgk.S4
