/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.Proofs.Injectivity.Essential
public import Mathlib.RingTheory.Ideal.Maps

/-! # Database of Ring Theory property 000110 -/

@[expose] public section

namespace DartLean

/-- `PROP_000110`, "CS" (short for "Complements are Summands", also known as an extending
module / CS ring): DART states it as "every nonzero right ideal is essential in a direct
summand of `R_R`".

A direct summand of `R` as a module over itself is an ideal `D` admitting a complement `D'`
(`IsCompl D D'`, i.e. `D ⊓ D' = ⊥` and `D ⊔ D' = ⊤`), and essentiality is `IsEssentialIn` from
`DartLean/Slop/Injectivity/Essential.lean` (which bundles the `I ≤ D` clause). Dropping the `I ≠
    ⊥` restriction
would not change the property — `⊥` is essential in the summand `⊥` — and that unrestricted form
is exactly the shared `IsCSRing`, which is why `P92` and `P109` can state their CS conjunct with
it (see `T157`).

Per this project's left-handed convention we use Mathlib's `Ideal R`
(`= Submodule R R`, the lattice of *left* ideals) rather than flipping to `Rᵐᵒᵖ`; DART records
`symmetric = false` for this property, so this is a plain `RingProperty` and the two sides
genuinely differ for some rings. -/
@[dart_property]
def P110 : RingProperty where
  toPred R := ∀ I : Ideal R, I ≠ ⊥ →
    ∃ D : Ideal R, (∃ D' : Ideal R, IsCompl D D') ∧ IsEssentialIn I D
  well_defined {R S} _ _ φ h I hI := by
    have e := φ.idealComapOrderIso
    have hbot : ∀ J : Ideal S, e J = ⊥ ↔ J = ⊥ := by
      intro J
      rw [show (⊥ : Ideal R) = e ⊥ from (map_bot e).symm, e.injective.eq_iff]
    obtain ⟨D₀, ⟨D₀', hcompl⟩, hID, hess⟩ := h (e I) (fun hc => hI ((hbot I).mp hc))
    refine ⟨e.symm D₀, ⟨e.symm D₀', e.symm.isCompl hcompl⟩, e.le_symm_apply.mpr hID, ?_⟩
    intro K hKD hK
    have hKD' : e K ≤ D₀ := by
      have := e.le_iff_le.mpr hKD
      rwa [e.apply_symm_apply] at this
    have hne := hess (e K) hKD' (fun hc => hK ((hbot K).mp hc))
    exact fun hcon => hne (by rw [← map_inf]; exact (hbot (I ⊓ K)).mpr hcon)

section

universe v w

theorem P110_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P110 : RingProperty).left R) : (P110 : RingProperty).left S := by
  change ∀ I : Ideal S, I ≠ ⊥ → ∃ D : Ideal S, (∃ D' : Ideal S, IsCompl D D') ∧ IsEssentialIn I D
  have h : ∀ I : Ideal R, I ≠ ⊥ →
      ∃ D : Ideal R, (∃ D' : Ideal R, IsCompl D D') ∧ IsEssentialIn I D := h
  intro I hI
  have e := φ.idealComapOrderIso
  have hbot : ∀ J : Ideal S, e J = ⊥ ↔ J = ⊥ := by
    intro J
    rw [show (⊥ : Ideal R) = e ⊥ from (map_bot e).symm, e.injective.eq_iff]
  obtain ⟨D₀, ⟨D₀', hcompl⟩, hID, hess⟩ := h (e I) (fun hc => hI ((hbot I).mp hc))
  refine ⟨e.symm D₀, ⟨e.symm D₀', e.symm.isCompl hcompl⟩, e.le_symm_apply.mpr hID, ?_⟩
  intro K hKD hK
  have hKD' : e K ≤ D₀ := by
    have := e.le_iff_le.mpr hKD
    rwa [e.apply_symm_apply] at this
  have hne := hess (e K) hKD' (fun hc => hK ((hbot K).mp hc))
  exact fun hcon => hne (by rw [← map_inf]; exact (hbot (I ⊓ K)).mpr hcon)

/-- `P110` ("CS") is invariant under `ULift`. -/
theorem P110.ulift_iff : RingPropertyULifts.{v, w} P110 P110 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P110_transfer ULift.ringEquiv h, fun h => P110_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
