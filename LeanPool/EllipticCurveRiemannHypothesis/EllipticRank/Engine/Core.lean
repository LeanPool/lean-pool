/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Engine.Syntax
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RSumMore

/-! # Internal objects of an alphabet -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth

/-- The internal alphabets, `Hy Alphabet`. -/
abbrev AlphabetH := Hy Alphabet
variable (s : AlphabetH)
/-- The internal object of tags of `s`. -/
@[internal] def tags : NSA.Obj.{1} := ★(s.Tag)
/-- The tags of `s`, as a type. -/
abbrev Tag : Type 1 := tags s
/-- The internal object of targets of `s`. -/
@[internal] def targets : NSA.Obj.{1} := ★(s.Target)
/-- The targets of `s`, as a type. -/
abbrev Target : Type 1 := targets s
/-- The internal object of owners of `s`. -/
@[internal] def owners : NSA.Obj.{1} := ★(s.Owner)
/-- The owners of `s`, as a type. -/
abbrev Owner : Type 1 := owners s
/-- The internal object of stores of `s`. -/
@[internal] def stores : NSA.Obj.{1} := ★(s.Store)
/-- The stores of `s`, as a type. -/
abbrev Store : Type 1 := stores s
/-- The internal object of keys of `s`. -/
@[internal] def keys : NSA.Obj.{1} := ★(s.Key)
/-- The keys of `s`, as a type. -/
abbrev Key : Type 1 := keys s
/-- The internal object of claims of `s`. -/
@[internal] def claims : NSA.Obj.{1} := ★(s.Claim)
/-- The claims of `s`, as a type. -/
abbrev Claim : Type 1 := claims s
/-- The internal object of sockets of `s`. -/
@[internal] def sockets : NSA.Obj.{1} := ★(s.Socket)

/-- Self-embedding of memory; for renaming variables. -/
abbrev Socket : Type 1 := sockets s
/-- The internal object of operations of `s`. -/
@[internal] def ops : NSA.Obj.{1} := ★(s.Op)
/-- The operations of `s`, as a type. -/
abbrev Op : Type 1 := ops s

/-- A system of constraints (claims on expressions). -/
abbrev Guard : Type 1 := HFinset (claims s)
/-- Finite sets of owners of `s`. -/
abbrev Board : Type 1 := HFinset (owners s)

variable {s}

/-- The internal object of coefficients of the tag `k` at the target `a`. -/
@[internal] def coefs (k : Tag s) (a : Target s) : NSA.Obj.{0} := ★(s.Coef k a)
/-- The coefficients of tag `k` at target `a`, as a type. -/
abbrev Coef (k : Tag s) (a : Target s) : Type := coefs k a

/-- The internal object of sensors at the target `a`. -/
@[internal] def sensors (a : Target s) : NSA.Obj.{1} := ★(s.Sensor a)
/-- The sensors at the target `a`, as a type. -/
abbrev Sensor (a : Target s) : Type 1 := sensors a

/-- The internal object of expressions at the target `a`. -/
@[internal] def exprs (a : Target s) : NSA.Obj.{1} := ★(s.Expr a)

/-- A linear expression in variables indexed by keys. -/
abbrev Expr (a : Target s) : Type 1 := exprs a

/-- The internal object of wire maps from target `a` to target `b`. -/
@[internal] def maps (a b : Target s) : NSA.Obj.{1} := ★(s.WireMap a b)
/-- The wire maps from `a` to `b`, as a type. -/
abbrev WireMap (a b : Target s) : Type 1 := maps a b

open Lean in
local macro "liftAdd" t:term : command => do
  `(instance : Zero $t := ⟨★(0)⟩
    instance : Add $t := ⟨fun x y => ★(x+y)⟩
    instance : Neg $t := ⟨fun x => ★(-x)⟩
    instance : Sub $t := ⟨fun x y => ★(x-y)⟩
    instance : AddCommGroup $t where
      nsmul := nsmulRec
      zsmul := zsmulRec
      sub_eq_add_neg := by standardize; exact sub_eq_add_neg
      zero_add := by standardize; exact zero_add
      add_zero := by standardize; exact add_zero
      add_assoc := by standardize; exact add_assoc
      add_comm := by standardize; exact add_comm
      neg_add_cancel := by standardize; exact neg_add_cancel)

section
variable (k : Tag s) (a b : Target s)
liftAdd (Coef k a)
liftAdd (Expr a)
liftAdd (Op s)
liftAdd (WireMap a b)
end

end OAI.NumberTheory.EllipticRank.Engine
