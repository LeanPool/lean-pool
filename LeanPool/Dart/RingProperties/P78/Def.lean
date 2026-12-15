/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P80.Def
public import LeanPool.Dart.Proofs.RingProperties.P103.Def

/-! # Database of Ring Theory property 000078 -/

@[expose] public section

namespace DartLean

/-- DaRT property 000078, pseudo-Frobenius. -/
@[dart_property]
def P78 : RingProperty where
  toPred R := P80.left R ∧ P103.left R
  well_defined φ h := ⟨P80.well_defined φ h.1, P103.well_defined φ h.2⟩

end DartLean
