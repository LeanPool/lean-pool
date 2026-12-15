/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P135.Def

/-! # Database of Ring Theory property 000136 -/

@[expose] public section

namespace DartLean

universe u

/-- `PROP_000136` — **excellent**: `R` is quasi-excellent (`PROP_000135`) and universally
catenary (`PROP_000132`).

Both halves are spelled with exactly the pieces the properties they name use — `IsGrothendieckRing`
from `P133` and `IsJ2` from `P134` (which is what `P135` is), and `IsUniversallyCatenaryRing`
from `P132` — so `P136 R` unfolds to exactly `P135 R ∧ P132 R` modulo the shared
`IsMulCommutative` witness, and `LOG_000357` is definitional here just as it is in DART
(see `T357`).

`P131` builds the catenary notion on `Order.LTSeries`/`CovBy`.

`well_defined` is the three component transports `DartLean.IsGrothendieckRing.of_ringEquiv'`,
`IsJ2.of_ringEquiv` and `IsUniversallyCatenaryRing.of_ringEquiv`.

DART marks this property `commutative_only` and `symmetric`. -/
@[dart_property]
def P136 : SymmetricRingProperty.{u} := .ofCommRingProperty
  (fun R ↦ (IsGrothendieckRing R ∧ IsJ2 R) ∧ IsUniversallyCatenaryRing R)
  (fun φ h ↦ ⟨⟨DartLean.IsGrothendieckRing.of_ringEquiv' φ h.1.1, h.1.2.of_ringEquiv φ⟩,
    h.2.of_ringEquiv φ⟩)

/-- Excellent implies quasi-excellent — the first conjunct of `P136 R` is literally
`P135 R`. -/
theorem P136_imp_P135 {R : Type u} [Ring R] (h : P136 R) : P135 R :=
  ⟨h.1, h.2.1.1, h.2.1.2⟩

section

universe v w

/-- `P136` is invariant under `ULift`: combine the three components' universe transports
(`IsGrothendieckRing.of_ringEquiv'`, `P134_mp`/`P134_mpr`, `P132_mp`/`P132_mpr`). -/
theorem P136.ulift_iff : RingPropertyULifts.{v, w} P136 P136 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, ⟨hG, hJ⟩, hC⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, ⟨hG.of_ringEquiv' ULift.ringEquiv, P134_mp hJ⟩, P132_mp hC⟩
  · rintro ⟨hcomm, ⟨hG, hJ⟩, hC⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, ⟨hG.of_ringEquiv' ULift.ringEquiv.symm, P134_mpr hJ⟩, P132_mpr hC⟩

end

end DartLean
