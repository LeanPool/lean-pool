/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P54.Def
public import LeanPool.Dart.RingProperties.P160.Def

/-! # Database of Ring Theory logic entry 000499 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000499`: "ring is discrete valuation ring ===> ring is not field".

Note the unusual shape: DART's conclusion is `ring_deduced("lacks", 0, 54)`, i.e. a *negated*
conclusion, so the Lean statement is `P160 R → ¬ P54 R` rather than the usual
`P160 R → P54 R`.

`P160` bundles `IsMulCommutative R`, `IsDomain R` and `IsDiscreteValuationRing R`; `P54` is
`IsField R`. Mathlib's `IsDiscreteValuationRing.not_isField` is an exact match once the
`CommRing R` instance is extracted from the `IsMulCommutative` witness that
`SymmetricRingProperty.ofCommRingProperty` carries.

This holds in our encoding because Mathlib's `IsDiscreteValuationRing` requires the maximal ideal
    to be
nonzero (a field is excluded by fiat, not by accident), which is the standard convention and
matches DART's. -/
@[dart_ring_theorem]
theorem T499 : P160 R → ¬ P54 R := by
  dsimp [P160, P54]
  rintro ⟨hcomm, hdom, hdvr⟩ hfield
  let : CommRing R := IsMulCommutative.instCommRing
  exact IsDiscreteValuationRing.not_isField R hfield

end DartLean
