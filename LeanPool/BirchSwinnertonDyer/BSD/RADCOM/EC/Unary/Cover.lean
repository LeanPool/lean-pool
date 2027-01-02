/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Defs

/-! # Covering inputs for unary line theory -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open AG AG.Space Function

/-- Multiplication on points. -/
class UnaryCover : Prop where
  surjective (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F]
      {n : ℤ} (hn : n ≠ 0) : Surjective ((n • ·) : E.Point F → E.Point F)
  card (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F]
      {n : ℤ} (hn : (n:F) ≠ 0) (a : E.Point F) :
      (Nat.card {x : E.Point F // n • x = a} : ℤ) = n^2
  finite (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F]
      {n : ℤ} (hn : n ≠ 0) (a : E.Point F) : Finite {x : E.Point F // n • x = a}
  infinite (E : Curve) (F : Type) [Field F] [IsAlgClosed F] [E.Smooth F] :
      Infinite (E.Point F)

variable {E : Curve} {F : Type} [Field F] [IsAlgClosed F] [E.Smooth F]

/-- Stable evaluating sets. -/
class UnaryStable : Prop where
  stable {E : Curve} {F : Type} [Field F] [IsAlgClosed F] [E.Smooth F]
    {L : Line (E.X F)} {d : ℤ} {a : E.Point F} (h : L.HasDiv d a)
    (hd : 0 < d) (K : AddSubgroup (E.Point F)) (ι : Type)
    (hι : (Nat.card ι : ℤ) * Nat.card K = d) :
    ∃ x : ι → E.Point F,
      Injective (fun i : ι × K => x i.1 + i.2.val) ∧
      Bijective (fun s : L.sects => fun i : ι × K =>
        s.val (R := .of F F) (x i.1 + i.2.val).toProj)

end OAI.NumberTheory.BSD.RADCOM
