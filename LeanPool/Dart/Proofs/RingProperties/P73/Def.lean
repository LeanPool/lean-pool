/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.Proofs.Annihilators.Singular

/-! # Database of Ring Theory property 000073 -/

@[expose] public section

namespace DartLean

/-- `PROP_000073`, "nonsingular": DART states it as "the right singular ideal is zero".

The *singular ideal* of `R` is `Z(_R R) = {x : R | l(x) is essential}`, where
`l(x) = {y | y * x = 0}` is the left annihilator of `x` — a *left* ideal, since
`Ideal R = Submodule R R` is Mathlib's lattice of left ideals and the left module structure is
`y • x = y * x`. Saying that the singular ideal is zero is exactly `IsLeftNonsingular R`, i.e.
`∀ x, IsEssential (l(x)) → x = 0`; the bundled singular ideal itself is `singularIdeal R`, and
`isLeftNonsingular_iff_singularIdeal_eq_bot` identifies the two readings. Everything comes from
`DartLean/Slop/Annihilators/Singular.lean`.

Per this project's left-handed convention this is formalized on the **left**. DART
records `symmetric = false` for this property (left nonsingular and right nonsingular genuinely
differ for some rings), so this is a plain `RingProperty` and `.left`/`.right` must be tracked
separately per ring. -/
@[dart_property]
def P73 : RingProperty where
  toPred R := IsLeftNonsingular R
  well_defined {R S} _ _ φ h y hy := by
    -- `l(φ.symm y)` is essential too, so `φ.symm y = 0` by hypothesis.
    have key : φ.symm y = 0 := h _ ((isEssential_leftAnnihilator_congr φ.symm y).mpr hy)
    have := congrArg φ key
    rwa [φ.apply_symm_apply, map_zero] at this

section

universe v w

/-- Heterogeneous one-directional version of `isEssential_leftAnnihilator_congr` (that lemma is
pinned to a single ambient universe, but its proof — via `IsEssential.orderIso` and
`RingEquiv.idealComapOrderIso`, both already heterogeneous — does not need that). -/
private theorem P73.essential_congr_mp {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (x : R) (h : IsEssential (leftAnnihilator {φ x})) : IsEssential (leftAnnihilator {x}) := by
  have h' := h.orderIso φ.idealComapOrderIso
  rwa [comap_leftAnnihilator, Set.image_singleton, φ.symm_apply_apply] at h'

private theorem P73.essential_congr' {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (x : R) : IsEssential (leftAnnihilator {φ x}) ↔ IsEssential (leftAnnihilator {x}) :=
  ⟨P73.essential_congr_mp φ x, fun h =>
    P73.essential_congr_mp φ.symm (φ x) (by rwa [φ.symm_apply_apply])⟩

/-- The `P73.well_defined` argument, restated heterogeneously. -/
theorem P73.transfer {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsLeftNonsingular R) : IsLeftNonsingular S := fun y hy => by
  have key : φ.symm y = 0 := h _ ((P73.essential_congr' φ.symm y).mpr hy)
  have := congrArg φ key
  rwa [φ.apply_symm_apply, map_zero] at this

/-- `P73` (left nonsingular) is invariant under `ULift`. -/
theorem P73.ulift_iff : RingPropertyULifts.{v, w} P73 P73 := fun {R : Type v} [Ring R] =>
  ⟨P73.transfer ULift.ringEquiv, P73.transfer ULift.ringEquiv.symm⟩

end

end DartLean
