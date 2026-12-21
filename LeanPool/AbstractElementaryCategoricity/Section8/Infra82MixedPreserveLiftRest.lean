/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedMark
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedPreserveLiftMark
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedPreserveLiftList

/-!
Tied freeness of a joint that has either a nonempty mark or a nonempty extra list,
along mixed-level marked arrows. An empty list is the mark. A nonempty list is a
separate tip.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- REPAIR OF STUB DECOMPOSITION (Dec 8; not of the paper): returns an eligible subclass `T` of `R`
instead of a threshold, so that Lemma 7.2's closure refinement (mixed form, via
`infra_82_mixed_preserve_lift_list`) can be absorbed; see HOLES-NOTES. -/
theorem infra_82_mixed_preserve_lift_rest {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hT : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ →
        M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          (Nonempty ι ∨ Nonempty M₁.bIdx) →
          ∀ (σ : M₁.bIdx ≃ M₂.bIdx) (α : MarkedArrow K S W P M₁ M₂),
            α.markMap = σ → (∀ i, α.onY.mapOcc (t₁ i) = t₂ i) →
            AEC.General.IsTiedFreeMixed f₁.onX
              (asTuple M₁.incl M₁.incl_arrow (seqJoint M₁.b t₁))
              (asTuple N₁.incl N₁.incl_arrow
                (seqJoint N₁.b (fun i => f₁.onY.mapOcc (t₁ i))))
              (Equiv.sumCongr f₁.markMap (Equiv.refl ι)) ∧
            AEC.General.IsTiedFreeMixed f₂.onX
              (asTuple M₂.incl M₂.incl_arrow (seqJoint M₂.b t₂))
              (asTuple N₂.incl N₂.incl_arrow
                (seqJoint N₂.b (fun i => f₂.onY.mapOcc (t₂ i))))
              (Equiv.sumCongr f₂.markMap (Equiv.refl ι)) := by
  obtain ⟨θMark, hMark⟩ := infra_82_mixed_mark W P hpack harr hiso hTA R hR
  obtain ⟨TL, hEL, hList⟩ :=
    infra_82_mixed_preserve_lift_list W P hpack harr hiso hTA R hR
  refine ⟨eligibleTail TL θMark, EligibleSubclass.tail hEL θMark, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ hMT hMeq hNT hNeq hlt ι t₁ t₂ hι hpos σ α hασ hαt
  have hMR : M₁.μ ∈ R := hEL.1 hMT.1
  have hNR : N₁.μ ∈ R := hEL.1 hNT.1
  have hθ : θMark ≤ M₁.μ := hMT.2
  by_cases hιE : IsEmpty ι
  · have hB : Nonempty M₁.bIdx := by
      cases hpos with
      | inl hιN => exact hιN.elim fun a => hιE.elim a
      | inr hB => exact hB
    have hFree1 := hMark M₁ N₁ f₁ hMR hθ hNR hlt
    have hM2 : M₂.μ ∈ R := hMeq ▸ hMR
    have hN2 : N₂.μ ∈ R := hNeq ▸ hNR
    have hlt2 : M₂.μ < N₂.μ := hMeq ▸ hNeq ▸ hlt
    have hθ2 : θMark ≤ M₂.μ := hMeq ▸ hθ
    have hFree2 := hMark M₂ N₂ f₂ hM2 hθ2 hN2 hlt2
    exact ⟨
      infra_82_mixed_preserve_lift_mark W P hpack harr hiso R hR M₁ N₁ f₁ hMR hFree1
        t₁ hι hιE,
      infra_82_mixed_preserve_lift_mark W P hpack harr hiso R hR M₂ N₂ f₂ hM2 hFree2
        t₂ (hMeq ▸ hι) ⟨fun a => hιE.elim a⟩⟩
  · exact hList M₁ M₂ N₁ N₂ f₁ f₂ hMT.1 hMeq hNT.1 hNeq hlt t₁ t₂ hι (not_isEmpty_iff.mp hιE)
      σ α hασ hαt

end
end AEC
