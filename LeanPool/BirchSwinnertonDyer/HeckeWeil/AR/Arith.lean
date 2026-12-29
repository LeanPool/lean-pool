/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Flags
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Cost
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Register

/-!
# Bundled AR register with arithmetic geometry
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

/-- Specialization of an object to a local window of length parameter t. -/
def specialize {X : Type*} [Flags X] {Y : Type*}
    (R : X → Y) (U : Obj X) (t : ℝ) : Y :=
  R (dil t (ind U))

universe u v

/-- Arithmetic data with flag presentation of generic. See `ArithReg`
for passage to `Register`. -/
structure Arith {ι : Type v} (ν : ι → ℝ) where
  X : Type u
  Y : ι → Type u
  [flags : Flags X]
  [localBT : ∀ i, WBT (Y i)]
  R : ∀ i, X → Y i
  h : X → WithTop ℝ
  arith : Arithmetic ν R h
attribute [instance] Arith.flags Arith.localBT

variable {ι : Type*} {ν : ι → ℝ}

abbrev Arith.L (a : Arith ν) := Obj a.X
abbrev Arith.ht (a : Arith ν) (U : a.L) := a.h (ind U)
abbrev Arith.spec (a : Arith ν) (i : ι) : a.L → ℝ → a.Y i := specialize (a.R i)

end OAI.NumberTheory.HeckeWeil.AR
