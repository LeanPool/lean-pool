/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.Proofs.RingProperties.P94.Def
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.GroupTheory.OreLocalization.OreSet

/-! # Database of Ring Theory property 000069 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000069, Ore domain. -/
@[dart_property]
def P69 : RingProperty where
  toPred R := IsDomain R ∧ Nonempty (OreLocalization.OreSet (nonZeroDivisors R))
  well_defined {_R _S} _ _ φ h := ⟨φ.isDomain_iff.mp h.1, (P94.well_defined φ h.2)⟩

end DartLean
