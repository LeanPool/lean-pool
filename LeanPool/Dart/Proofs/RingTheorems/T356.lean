/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P135.Def

/-! # Database of Ring Theory logic entry 000356 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART's `LOG_000356`: "ring is quasi-excellent `<==>` ring is Grothendieck AND ring is J-2"
(`PROP_000135` ↔ `PROP_000133` ∧ `PROP_000134`, `variety = 1`, side code `0` throughout).

This is definitional in DART, and it is definitional here too: `P135` is
`SymmetricRingProperty.ofCommRingProperty (fun R ↦ IsGrothendieckRing R ∧ IsJ2 R)`, whose two
conjuncts are *literally* the predicates behind `P133` (`IsGrothendieckRing`) and `P134`
(`IsJ2`). The only content of the proof is redistributing the existential `IsMulCommutative`
witness that `ofCommRingProperty` wraps around each side (`IsMulCommutative` is a `Prop`, so the
two copies produced by splitting are propositionally — indeed definitionally — the same witness).

`T357` (excellent ↔ quasi-excellent ∧ universally catenary) is definitional in exactly the same
way, now that `P136` reuses `P132`'s `IsUniversallyCatenaryRing` rather than re-deriving a
catenary notion of its own. -/
@[dart_ring_theorem]
theorem T356 : P135 R ↔ P133 R ∧ P134 R := by
  dsimp [P135, P133, P134]
  exact ⟨fun ⟨hc, hg, hj⟩ ↦ ⟨⟨hc, hg⟩, ⟨hc, hj⟩⟩, fun ⟨⟨hc, hg⟩, ⟨_, hj⟩⟩ ↦ ⟨hc, hg, hj⟩⟩

end DartLean
