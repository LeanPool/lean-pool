/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.Proofs.Completion.AdicCompletion
public import LeanPool.Dart.RingProperties.P111.Def -- `isMulCommutative_ulift_iff`

/-! The transport of an adic completion along a ring isomorphism
(`adicCompletionCongr` / `maximalAdicCompletionCongr`), which this property's `well_defined`
obligation needs, lives in `DartLean/Slop/Completion/AdicCompletion.lean`; it is shared with `P119`
(analytically normal) and `P133` (Grothendieck). (Not `P129` any more — local complete
intersection was switched to wrap mathlib PR #46236's numeric
`IsCompleteIntersectionLocalRing`, which needs no completion transport of its own.) -/

@[expose] public section

universe u

namespace DartLean



/-- DART `PROP_000120` ("analytically unramified"): *a local ring whose completion is reduced*.

"Completion" is the `maximalIdeal`-adic completion `AdicCompletion (IsLocalRing.maximalIdeal R) R`,
Mathlib's inverse limit `lim R/mⁿ`. "Reduced" is Mathlib's `IsReduced`.

`commutative_only`/`symmetric` are both `true` in DART, so this is a
`SymmetricRingProperty.ofCommRingProperty`.

**Deviation from the usual definition.** In the literature "analytically
unramified" is normally only defined for *Noetherian* local rings, and DART's own definition ("a
local ring whose completion is reduced") does not say Noetherian. We follow DART literally and do
*not* require `IsNoetherianRing`. This matters: for a non-Noetherian local ring `m` need not be
finitely generated, and then `AdicCompletion m R` need not itself be `m̂`-adically complete
(Mathlib's `AdicCompletion` is always Hausdorff but only complete when `m` is f.g.,
cf. `AdicCompletion.isAdicComplete_of_fg`); the predicate still makes perfect sense, it is just a
priori a different condition from the classical one. On Noetherian local rings — the only place
DART actually asserts this property — the two agree. -/
@[dart_property]
def P120 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ ∃ _ : IsLocalRing R, IsReduced (AdicCompletion (IsLocalRing.maximalIdeal R) R))
  (fun φ ⟨hloc, hred⟩ ↦ by
    have hlocS : IsLocalRing _ := φ.isLocalRing
    refine ⟨hlocS, ?_⟩
    exact isReduced_of_injective (maximalAdicCompletionCongr φ).symm.toRingHom
      (maximalAdicCompletionCongr φ).symm.injective)

section

universe v w

theorem P120_transfer {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    (φ : R ≃+* S)
    (hred : IsReduced (AdicCompletion (IsLocalRing.maximalIdeal R) R)) :
    IsReduced (AdicCompletion (IsLocalRing.maximalIdeal S) S) := by
  set e : AdicCompletion (IsLocalRing.maximalIdeal R) R ≃+*
      AdicCompletion (IsLocalRing.maximalIdeal S) S := maximalAdicCompletionCongr φ with he
  exact isReduced_of_injective e.symm.toRingHom e.symm.injective

theorem P120.ulift_iff : RingPropertyULifts.{v, w} P120 P120 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hloc, hred⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hlocR : IsLocalRing R := ULift.ringEquiv.isLocalRing
    exact ⟨hcommR, hlocR, P120_transfer ULift.ringEquiv hred⟩
  · rintro ⟨hcomm, hloc, hred⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hlocU : IsLocalRing (ULift.{w} R) := ULift.ringEquiv.symm.isLocalRing
    exact ⟨hcommU, hlocU, P120_transfer ULift.ringEquiv.symm hred⟩

end

end DartLean
