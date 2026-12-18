/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma82StepsSupport

/-!
# Hole tip `infra_82_mixed_preserve_test`

English (Lemma 8.2 proof): "The pair isomorphism test applies at the large level."

The test is the right-to-left half of the pointed pair-isomorphism criterion. Proposition 7.5(2)
supplies it on an eligible subclass, not on every level past a threshold.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_mixed_preserve_test {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (hiso : P.CommutesWithIso)
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hE : EligibleSubclass R T,
      ∀ (N₁ N₂ : MarkedPair K S W P),
        N₁.μ ∈ T → N₁.μ = N₂.μ →
        ∀ (e : SystemArrow K S (W.asSystem N₁.hμ N₁.X) (W.asSystem N₂.hμ N₂.X))
          (he : W.permitted (X := N₁.X) (Y := N₂.X) e),
          (∀ v, Function.Bijective (e.onVertex v)) →
          ∀ (σ : N₁.bIdx ≃ N₂.bIdx) {ι : Type u}
            (s₁ : ι → Occurrence K S (W.asSystem N₁.hμ N₁.Y))
            (s₂ : ι → Occurrence K S (W.asSystem N₂.hμ N₂.Y)),
            #ι < N₁.μ →
            (∀ i (x : Occurrence K S (W.asSystem N₁.hμ N₁.X)),
              s₁ i = N₁.incl.mapOcc x → s₂ i = N₂.incl.mapOcc (e.mapOcc x)) →
            SameGaloisType
              (asTuple N₁.incl N₁.incl_arrow (Sum.elim s₁ N₁.b))
              (markedJointOver N₁ N₂ e he σ s₂)
              (Equiv.refl (ι ⊕ N₁.bIdx)) (Equiv.refl (ι ⊕ N₁.bIdx)) →
            PairOrbitEq N₁ N₂ σ s₁ s₂ := by
  obtain ⟨T, hE, hpoint⟩ :=
    infra_82_pointed_eligible W P hpack harr hiso hcompIso hElig
  have hcap : EligibleSubclass W.eligible (T ∩ R) := EligibleSubclass.inter hE hR
  refine ⟨T ∩ R, ⟨fun _ h => h.2, hcap.2.1, hcap.2.2⟩, ?_⟩
  intro N₁ N₂ hμ hlev e he hbij σ ι s₁ s₂ hι hbase hsgt
  have hμ₂ : N₂.μ ∈ T := hlev ▸ hμ.1
  obtain ⟨arr, hX, hσ, hY, hmap⟩ :=
    (hpoint N₁ N₂ e hμ.1 hμ₂ hbij he σ s₁ s₂ hι).2 ⟨hbase, hsgt⟩
  exact ⟨arr, hσ, fun v => by rw [hX]; exact hbij v, hY, hmap⟩

end
end AEC
