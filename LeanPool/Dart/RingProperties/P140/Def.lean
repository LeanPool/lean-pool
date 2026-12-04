/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.Proofs.RingProperties.P139.Def

/-! # Database of Ring Theory property 000140 -/

@[expose] public section

namespace DartLean

universe u

/-- DaRT property 000140, Nagata. -/
@[dart_property]
def P140 : SymmetricRingProperty.{u} := .ofCommRingProperty
  (fun R ↦ P139 R ∧ P64.left R)
  (fun φ ⟨h₁, h₂⟩ ↦ ⟨P139.well_defined φ h₁, P64.well_defined φ h₂⟩)

end DartLean
