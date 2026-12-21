/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedPreserveLift
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedPreserveMatch
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedPreserveCompute
public import LeanPool.AbstractElementaryCategoricity.Section8.Infra82MixedPreserveTest

/-!
# Hole tip `infra_82_mixed_preserve_above`

Mixed-level orbit preservation above one threshold inside an eligible subclass.
The four sentences of the English proof are `infra_82_mixed_preserve_lift`,
`infra_82_mixed_preserve_match`, `infra_82_mixed_preserve_compute`, and
`infra_82_mixed_preserve_test`. The test holds on a subclass; the other three
contribute a threshold, and the tail of the test subclass above that threshold
carries all four.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_82_mixed_preserve_above {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} [CategoricalUnbounded K]
    (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (hpack : IsWorkingPackage W) {DD : DistinguishedData W} (harr : Section8Arrows W DD)
      (hiso : P.CommutesWithIso) (hTA : P.TiedAlongGeneral)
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
          (PairOrbitEq M₁ M₂ σ t₁ t₂ →
            PairOrbitEq N₁ N₂ (f₁.markMap.symm.trans (σ.trans f₂.markMap))
              (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i))) := by
  obtain ⟨TL, hEL, hL⟩ := infra_82_mixed_preserve_lift W P hpack harr hiso hTA R hR
  have hRL : EligibleSubclass W.eligible TL := EligibleSubclass.trans hEL hR
  obtain ⟨TC, hEC, hC⟩ := infra_82_mixed_preserve_compute W P hpack harr hiso hTA TL hRL
  have hRC : EligibleSubclass W.eligible TC := EligibleSubclass.trans hEC hRL
  obtain ⟨θM, hM⟩ := infra_82_mixed_preserve_match W P hpack harr hiso TL hRL
  obtain ⟨T, hE, hTest⟩ :=
    infra_82_mixed_preserve_test W P hpack harr hiso hcompIso hElig TC hRC
  let θ : Cardinal.{u} := θM
  have hTail : EligibleSubclass R (eligibleTail T θ) :=
    EligibleSubclass.tail (EligibleSubclass.trans hE (EligibleSubclass.trans hEC hEL)) θ
  refine ⟨eligibleTail T θ, hTail, ?_⟩
  intro M₁ M₂ N₁ N₂ f₁ f₂ hMμ hMeq hNμ hNeq hlt ι t₁ t₂ hι σ horb
  have hMC : M₁.μ ∈ TC := hE.1 hMμ.1
  have hNC : N₁.μ ∈ TC := hE.1 hNμ.1
  have hMR : M₁.μ ∈ TL := hEC.1 hMC
  have hNR : N₁.μ ∈ TL := hEC.1 hNC
  have hθM : θ ≤ M₁.μ := hMμ.2
  have hθN : θ ≤ N₁.μ := hNμ.2
  have hθMm : θM ≤ M₁.μ := hθM
  obtain ⟨α, hασ, -, -, hαt⟩ := horb
  obtain ⟨γ, Z, hZ⟩ :=
    IsIsolatingFragment.of_relativelyIsolated (M₁.dominated ι t₁ hι)
  obtain ⟨hFree1, hFree2⟩ :=
    hL M₁ M₂ N₁ N₂ f₁ f₂ hMR hMeq hNR hNeq hlt t₁ t₂ hι σ α hασ hαt
  obtain ⟨e, he, hbij, hmatch⟩ :=
    hM M₁ M₂ N₁ N₂ f₁ f₂ hMR hθMm hMeq hNR (hθMm.trans (le_of_lt hlt)) hNeq hlt
      t₁ t₂ hι σ α hασ hαt Z hZ
  obtain ⟨hType, hbase⟩ :=
    hC M₁ M₂ N₁ N₂ f₁ f₂ hMC hMeq hNC hNeq hlt
      t₁ t₂ hι σ α hασ hαt hFree1 hFree2 Z hZ e he hbij hmatch
  have hιN : #ι < N₁.μ := hι.trans hlt
  have hNT : N₁.μ ∈ T := hNμ.1
  exact hTest N₁ N₂ hNT hNeq e he hbij
    (f₁.markMap.symm.trans (σ.trans f₂.markMap))
    (fun i => f₁.onY.mapOcc (t₁ i)) (fun i => f₂.onY.mapOcc (t₂ i)) hιN hbase hType

end
end AEC
