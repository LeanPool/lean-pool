/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P8.Def
public import LeanPool.Dart.Proofs.RingProperties.P145.Def

/-! # Database of Ring Theory logic entry 000372 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000372`: *"ring is Goldman domain `===>` ring is commutative AND ring is domain."*

All three properties are `SymmetricRingProperty`s, so no sidedness is involved.

**Proof.** Both conclusions are literally part of `P145`'s definition: DART marks
`PROP_000145` (Goldman domain) `commutative_only`, so `P145` is built with
`SymmetricRingProperty.ofCommRingProperty` and its predicate is
`∃ _ : IsMulCommutative R, ∃ _ : IsDomain R, ∃ u ≠ 0, IsLocalization.Away u (FractionRing R)`.
Discarding the localization datum leaves exactly `P1 R ∧ P8 R`. -/
@[dart_ring_theorem]
theorem T372 : P145 R → P1 R ∧ P8 R := by
  dsimp [P145, P1, P8]
  rintro ⟨hcomm, hdom, u, hu, hloc⟩
  exact ⟨hcomm, hdom⟩

end DartLean
