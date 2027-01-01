/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Integer Walsh coefficients on a subspace, tested using forms of
the ambient vector space. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
noncomputable section

/-- A binary linear functional on the ambient vector space. -/
abbrev Form (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] := V →ₗ[ZMod 2] ZMod 2

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- The integer weight at a point multiplied by its character sign. -/
def twist (d : V → ℤ) (a : Form V) (v : V) : ℤ :=
  if a v = 0 then d v else -d v

open Classical in
/-- The unnormalized Walsh coefficient on a subspace using an ambient form. -/
def coeff (d : V → ℤ) (U : Submodule (ZMod 2) V) (a : Form V) : ℤ :=
  ∑ v : V, if v ∈ U then twist d a v else 0

/-- Every subspace of U of dimension at most k has nonnegative Walsh coefficients. -/
def Local (d : V → ℤ) (U : Submodule (ZMod 2) V) (k : ℕ) : Prop :=
  ∀ T : Submodule (ZMod 2) V, T ≤ U → Module.finrank (ZMod 2) T ≤ k →
    ∀ a : Form V, 0 ≤ coeff d T a

end
end ThreeWeight.General.IntegralWalsh
