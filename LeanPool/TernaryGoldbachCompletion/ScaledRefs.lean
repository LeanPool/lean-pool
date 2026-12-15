/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.ScaledData

/-! # ScaledRefs

Part of the certified ternary Goldbach development. -/

@[expose] public section

namespace ScaledGrid
/-- The fixed-point template operation vocabulary with parameterized inputs. -/
inductive Tag where
  | literal (x : Int) | input (j : Nat) | pi | add | neg | mul | inv | min | max | sqrt | atan |
    exp | log
  deriving Inhabited, DecidableEq

/-- Instantiate an input tag with its fixed-point literal. -/
def Tag.fill (f : Nat → Int) : Tag → Tag
  | .input j => .literal (f j)
  | k => k

/-- Forget lookup references and recover the template tag for the operation. -/
def Op.tag (x : Int) : Op → Tag
  | .lit => .literal x | .pi => .pi | .add => .add | .neg => .neg | .mul => .mul | .inv => .inv
  | .min => .min | .max => .max | .sqrt => .sqrt | .atan .. => .atan | .exp .. => .exp | .log ..
    => .log

/-- Whether this template tag consumes a left operand. -/
def Tag.leftUsed : Tag → Bool
  | .literal .. | .input .. | .pi => false
  | _ => true

/-- Whether this template tag consumes a right operand. -/
def Tag.rightUsed : Tag → Bool
  | .add | .mul | .min | .max => true
  | _ => false

/-- An operation tag and its two template operand indices. -/
structure Step where
  /-- The operation tag stored in the template step. -/
  tag : Tag
  /-- The template index of the left operand. -/
  left : Nat
  /-- The template index of the right operand. -/
  right : Nat
  deriving Inhabited

/-- A template operand points to the corresponding earlier node in the global arithmetic pool.
-/
def WireOK (ids : Nat → Nat) (localRef globalRef loc glob : Nat) :=
  localRef < loc ∧ globalRef < glob ∧ ids localRef = globalRef

/-- Check the mapping from a template operand to its expected pool reference. -/
def wire (ids : Nat → Nat) (localRef globalRef loc glob : Nat) :=
  decide (localRef < loc ∧ globalRef < glob ∧ ids localRef = globalRef)

/-- Check that the selected pool node instantiates the given template step and its operands. -/
def binding (pool : Nat → Node) (size : Nat) (f : Nat → Int) (tape : Nat → Step) (ids : Nat → Nat)
  (j : Nat) :=
  let g := ids j
  let n := pool g
  let s := tape j
  decide (g < size ∧ s.tag.fill f = n.op.tag n.b.lo) &&
    (!s.tag.leftUsed || wire ids s.left n.left j g) &&
    (!s.tag.rightUsed || wire ids s.right n.right j g)

/-- The lower and upper numerical lookup indices referenced by a unary operation. -/
def entryRefs (ne na : Nat) : Op → Bool
  | .log l h | .exp l h => decide (l < ne ∧ h < ne)
  | .atan l h => decide (l < na ∧ h < na)
  | _ => true

end ScaledGrid
