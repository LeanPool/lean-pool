/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedReflectAbove

/-!
# Hole tip `infra_82_mixed_reflect_general`

Mixed-level orbit reflection on the eligible subclass above its threshold.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Mixed-level orbit reflection (Lemma 8.2, aec.tex 3323 "comparisons of bounded pair tuples are
preserved and reflected"). REPAIR OF STUB DECOMPOSITION (Dec 8): takes the Section 8 standing
assumptions `hcompIso`, `hElig` (aec.tex 3301), needed by the small pair isomorphism test. -/
theorem infra_82_mixed_reflect_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K] (W : WorkingScheme K S)
    (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
    (_hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
    (hcompIso : ComponentwiseIso W)
    (hElig : EligibleSubclass W.eligible W.eligible)
    (R : Set Cardinal.{u}) (hR : EligibleSubclass W.eligible R) :
    ∃ T, ∃ _hE : EligibleSubclass R T,
      ∀ (M₁ M₂ N₁ N₂ : MarkedPair K S W P) (f₁ : MarkedArrow K S W P M₁ N₁)
          (f₂ : MarkedArrow K S W P M₂ N₂),
        M₁.μ ∈ T → M₁.μ = M₂.μ → N₁.μ ∈ T → N₁.μ = N₂.μ → M₁.μ < N₁.μ →
        ∀ {ι : Type u} (t₁ : ι → Occurrence K S (W.asSystem M₁.hμ M₁.Y))
          (t₂ : ι → Occurrence K S (W.asSystem M₂.hμ M₂.Y)), #ι < M₁.μ →
          ∀ σ : M₁.bIdx ≃ M₂.bIdx,
          (PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap))
              (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i)) →
            PairOrbitEq M₁ M₂ σ t₁ t₂) := by
  obtain ⟨T, hT, h⟩ := infra_82_mixed_reflect_above W P _hpack _harr _hiso hTA hcompIso hElig R hR
  exact ⟨T, hT, h⟩

end
end AEC
