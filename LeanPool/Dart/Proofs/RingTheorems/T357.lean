/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P136.Def

/-! # Database of Ring Theory logic entry 000357 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000357`: *"ring is excellent `<==>` ring is quasi-excellent AND ring is universally
catenary."*  All three properties are `commutative_only` `SymmetricRingProperty`s, so no sidedness
is involved.

This is definitional in DART — `PROP_000136` (excellent) is *defined* there as `PROP_000135`
(quasi-excellent) together with `PROP_000132` (universally catenary) — and it is definitional
here too: `P136`'s conjuncts are literally `IsGrothendieckRing`/`IsJ2` (which is what `P135` is)
and `IsUniversallyCatenaryRing` (which is what `P132` is).  As in `T356`, the only content of the
proof is redistributing the existential `IsMulCommutative` witness that `ofCommRingProperty` wraps
around each side. -/
@[dart_ring_theorem]
theorem T357 : P136 R ↔ P135 R ∧ P132 R := by
  dsimp only [P136, P135, P132, SymmetricRingProperty.coe_apply]
  exact ⟨fun ⟨hc, hgj, huc⟩ ↦ ⟨⟨hc, hgj⟩, ⟨hc, huc⟩⟩,
    fun ⟨⟨hc, hgj⟩, ⟨_, huc⟩⟩ ↦ ⟨hc, hgj, huc⟩⟩

end DartLean
