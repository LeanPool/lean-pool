/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileT5PhysicalRNSeat
public import LeanPool.C173.C173NativeProfileHarmonicAxis
import Mathlib.Tactic.Positivity

/-! # Exact original fourth strong contrast for the native B6 curves -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
namespace C173.Call47

open Pathwise RootDensity Hierarchy RookPath StaticEq30
open Call38 (PairGraph Site pairStiffness)
open Call45 (stiffnessShiftSize)

variable {Ω Ω' X X' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace X] [MeasurableSpace X'] {P : Measure Ω} {P' : Measure Ω'}
  {M : Measure X} {M' : Measure X'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure M]
    [IsProbabilityMeasure M']

private theorem reindex_strong_T5 {α κ T : ℝ} (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T)
    {H : ℝ≥0} (hH : 0 < H) :
    ∀ (R : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph .rook) α κ) 0 0 T)
      (S : GibbsQuarticPath P' (harmonicGraphMatrix (pairSimpleGraph .shrikhande) α κ) 0 0 T)
      (_hiR : R.InitialNoiseIndependent) (_hiS : S.InitialNoiseIndependent)
      (R' : ∀ u : ℝ, 0 < u → GibbsQuarticPath M (harmonicGraphMatrix (pairSimpleGraph .rook) α κ)
        (fun _ ↦ u) 0 T)
      (S' : ∀ u : ℝ, 0 < u → GibbsQuarticPath M' (harmonicGraphMatrix (pairSimpleGraph
        .shrikhande) α κ)
        (fun _ ↦ u) 0 T)
      (ν : Measure (Call34.BrightPath H)), ν = homogeneousObservedLaw (H := H) R →
      let q := nativePathFourth (H := H) R S
      ∀ (f g : ℝ → Lp ℝ 2 ν),
        (∀ᶠ u in 𝓝[Ioi (0 : ℝ)] 0,
          (positiveWindowLawFamily ν R' u).rnDeriv ν =ᵐ[ν] (fun y ↦ ENNReal.ofReal ((f u y) ^ 2)) ∧
            ∀ᵐ y ∂ν, 0 ≤ f u y) →
        (∀ᶠ u in 𝓝[Ioi (0 : ℝ)] 0,
          (positiveWindowLawFamily ν S' u).rnDeriv ν =ᵐ[ν] (fun y ↦ ENNReal.ofReal ((g u y) ^ 2)) ∧
            ∀ᵐ y ∂ν, 0 ≤ g u y) →
        ∃ hq : MemLp q 2 ν, Tendsto (fun u ↦ (u ^ 4)⁻¹ • (f u-g u)) (𝓝[Ioi (0 : ℝ)] 0)
            (𝓝 ((1/2 : ℝ) • hq.toLp q)) := by
  rw [← pairStiffness_eq_harmonicGraphMatrix .rook α κ, ←
    pairStiffness_eq_harmonicGraphMatrix .shrikhande α κ]
  exact fun R S hiR hiS R' S' ν hν ↦
    nativeProfile_B6_T5_strong_fourth_equal_reference hα hκ hT R S hiR hiS hH R' S' ν hν

/-- The exact Rook-minus-Shrikhande B6 root curves over the Shrikhande
harmonic observation law have the original centered (q₄/2) strong
contrast. The curves need only be their actual physical posterior
representatives on the positive axis; the signed artificial extension
is never a probabilistic input. -/
theorem nativeProfile_actual_root_strong_T5 {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hT : 0 < T) {H : ℝ≥0} (hH : 0 < H)
    (R : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph .rook) α κ) 0 0 T)
    (S : GibbsQuarticPath P' (harmonicGraphMatrix (pairSimpleGraph .shrikhande) α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    (R' : ∀ u : ℝ, 0 < u → GibbsQuarticPath M (harmonicGraphMatrix (pairSimpleGraph .rook) α κ)
      (fun _ ↦ u) 0 T)
    (S' : ∀ u : ℝ, 0 < u → GibbsQuarticPath M' (harmonicGraphMatrix (pairSimpleGraph
      .shrikhande) α κ)
      (fun _ ↦ u) 0 T) :
    let KR := harmonicGraphMatrix (pairSimpleGraph .rook) α κ
    let KS := harmonicGraphMatrix (pairSimpleGraph .shrikhande) α κ
    let μR := P.map (R.stateSegment H)
    let μS := P'.map (S.stateSegment H)
    let ν := homogeneousObservedLaw (H := H) S
    let q := nativePathFourth (H := H) R S
    ∀ (f g : ℝ → Lp ℝ 2 ν),
      (∀ᶠ u in 𝓝[Ioi (0 : ℝ)] 0, f u =ᵐ[ν]
        nativeGraphConditionalMixedRootJet (pairSimpleGraph .rook) H.coe_nonneg μR KR T []
          (α, κ, u)) →
      (∀ᶠ u in 𝓝[Ioi (0 : ℝ)] 0, g u =ᵐ[ν]
        nativeGraphConditionalMixedRootJet (pairSimpleGraph .shrikhande) H.coe_nonneg μS KS
          T [] (α, κ, u)) →
      ∃ hq : MemLp q 2 ν, Tendsto (fun u ↦ (u ^ 4)⁻¹ • (f u-g u)) (𝓝[Ioi (0 : ℝ)] 0)
          (𝓝 ((1/2 : ℝ) • hq.toLp q)) := by
  let KR := harmonicGraphMatrix (pairSimpleGraph .rook) α κ
  let KS := harmonicGraphMatrix (pairSimpleGraph .shrikhande) α κ
  let μR := P.map (R.stateSegment H)
  let μS := P'.map (S.stateSegment H)
  let ν := homogeneousObservedLaw (H := H) S
  let νR := homogeneousObservedLaw (H := H) R
  let q := nativePathFourth (H := H) R S
  let AR (u : ℝ) := nativeGraphConditionalMixedRootJet (pairSimpleGraph .rook) H.coe_nonneg
    μR KR T [] (α, κ, u)
  let AS (u : ℝ) := nativeGraphConditionalMixedRootJet (pairSimpleGraph .shrikhande)
    H.coe_nonneg μS KS T [] (α, κ, u)
  have hCommon : ν = νR := (native_harmonic_observation_law_eq (pairSimpleGraph .rook)
    (pairSimpleGraph .shrikhande) rfl hα hκ.le hκ.le hT R S hiR hiS hH).symm
  have hNear (K : Site → Site → ℝ) : stiffnessShiftSize K K < α/4 := by
    simp only [stiffnessShiftSize, sub_self, abs_zero, Finset.sum_const_zero]
    positivity
  dsimp only
  intro f g hf hg
  change ∃ hq : MemLp q 2 ν, Tendsto (fun u ↦ (u ^ 4)⁻¹ • (f u-g u)) (𝓝[Ioi (0 : ℝ)] 0)
    (𝓝 ((1/2 : ℝ) • hq.toLp q))
  apply reindex_strong_T5 hα hκ hT hH R S hiR hiS R' S' ν hCommon f g
  · filter_upwards [hf, self_mem_nhdsWithin] with u hfu hu
    change 0 < u at hu
    change f u =ᵐ[ν] AR u at hfu
    have hfu' : f u =ᵐ[νR] AR u := hCommon ▸ hfu
    have hseat := nativeProfile_original_RN_seat (pairSimpleGraph .rook) hα hκ.le hT hH R (α, κ, u)
      hu.le (hNear KR) (R' u hu) (f u) hfu'
    have hseat' : (homogeneousObservedLaw (H := H) (R' u hu)).rnDeriv νR =ᵐ[νR] (fun y ↦
      ENNReal.ofReal ((f u y) ^ 2)) ∧ ∀ᵐ y ∂νR, 0 ≤ f u y := hseat
    rw [positiveWindowLawFamily_pos ν R' hu]
    let F : Call34.BrightPath H → ℝ := f u
    let hp (Q : Measure (Call34.BrightPath H)) : Prop :=
      (homogeneousObservedLaw (H := H) (R' u hu)).rnDeriv Q =ᵐ[Q]
        (fun y ↦ ENNReal.ofReal ((F y) ^ 2)) ∧ ∀ᵐ y ∂Q, 0 ≤ F y
    change hp ν
    exact Eq.mpr (congrArg hp hCommon) hseat'
  · filter_upwards [hg, self_mem_nhdsWithin] with u hgu hu
    change 0 < u at hu
    change g u =ᵐ[ν] AS u at hgu
    rw [positiveWindowLawFamily_pos ν S' hu]
    exact nativeProfile_original_RN_seat (pairSimpleGraph .shrikhande) hα hκ.le hT hH S (α, κ, u)
      hu.le (hNear KS) (S' u hu) (g u) hgu

end C173.Call47
