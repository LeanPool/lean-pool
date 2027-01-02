/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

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
  /-- The type of objects in the arithmetic data. -/
  X : Type u
  /-- The family of local lattice types indexed by `ι`. -/
  Y : ι → Type u
  [flags : Flags X]
  [localBT : ∀ i, WBT (Y i)]
  /-- The map from `X` to the local type `Y i` for each index. -/
  R : ∀ i, X → Y i
  /-- The height function on `X`, with values in `WithTop ℝ`. -/
  h : X → WithTop ℝ
  arith : Arithmetic ν R h
attribute [instance] Arith.flags Arith.localBT

variable {ι : Type*} {ν : ι → ℝ}

/-- The lattice `Obj a.X` underlying the register `a`. -/
abbrev Arith.L (a : Arith ν) := Obj a.X
/-- The height in `a` of the embedded image `ind U` of a lattice element `U`. -/
abbrev Arith.ht (a : Arith ν) (U : a.L) := a.h (ind U)
/-- The specialization of the `i`-th map `a.R i`, as a function of a lattice element and a real
number. -/
abbrev Arith.spec (a : Arith ν) (i : ι) : a.L → ℝ → a.Y i := specialize (a.R i)

end OAI.NumberTheory.HeckeWeil.AR
