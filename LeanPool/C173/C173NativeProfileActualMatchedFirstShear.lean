/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileActualFirstColumns

/-! # Exact first shear of the native Appendix F matched chart -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology InnerProductSpace
namespace C173.Call47
open Pathwise RootDensity
open Call38 (PairGraph Site)
open StaticEq30 (pairSimpleGraph)
open Call45 (stiffnessShiftSize)

variable {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
  {P : Measure Ω} {P' : Measure Ω'} {P'' : Measure Ω''}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure P'']

/-- Exact first derivative of the original Appendix F matched branch at
every nearby physical harmonic spring covered by the existing B6 chart.
The true trap and quartic Gram columns are seated by the original laws,
as in `nativeProfile_actual_B6_first_columns`. The true matching and
baseline Rook/alternative tangents are the already established chart
inputs. In particular the matched observed root first derivative is
unchanged with spring, even while the trap coordinate shears. -/
theorem nativeProfile_actual_B6_matched_first_shear
    (G : PairGraph) {α κ k T Umax δ ρ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hT : 0 < T) (hU : 0 < Umax)
    (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hρsmall : ρ < α / 4)
    (hNear : stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph G) α κ)
      (harmonicGraphMatrix (pairSimpleGraph G) α k) ≤ ρ)
    (hNearA : ∀ a ∈ Icc α (α + δ),
      stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph G) α κ)
        (harmonicGraphMatrix (pairSimpleGraph G) a k) < α / 4 ∧
      stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph G) α κ)
        (harmonicGraphMatrix (pairSimpleGraph G) a κ) < α / 4)
    {H : ℝ≥0} (hH : 0 < H)
    (hMoment : 2 * (((ρ +
      2 * absEntries (harmonicGraphMatrix (pairSimpleGraph G) α κ) * ρ + ρ ^ 2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent)
    (harmonic : ∀ (a r : ℝ), 0 < a → 0 ≤ r →
      GibbsQuarticPath P' (harmonicGraphMatrix (pairSimpleGraph G) a r) 0 0 T)
    (hHarmonic : ∀ (a r : ℝ) (ha : 0 < a) (hr : 0 ≤ r),
      (harmonic a r ha hr).InitialNoiseIndependent)
    (targets : ∀ u : ℝ, 0 ≤ u →
      GibbsQuarticPath P'' (harmonicGraphMatrix (pairSimpleGraph G) α k) (fun _ ↦ u) 0 T) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α κ
    let μ := P.map (path.stateSegment H)
    let obs : StatePath Site H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    let ν := μ.map obs
    let J := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T
    ∀ (f : NativeGraphParams → Lp ℝ 2 ν) (D₀ D : NativeGraphParams →L[ℝ] Lp ℝ 2 ν)
      (g : ℝ → Lp ℝ 2 ν) (χ : ℝ → NativeGraphParams) (z : NativeGraphParams),
      HasFDerivAt f D₀ (α,κ,0) → HasFDerivAt f D (α,k,0) →
      (∀ t ∈ Icc (0:ℝ) δ, f (α+t,k,0) =ᵐ[ν] J [] (α+t,k,0) ∧
        f (α+t,κ,0) =ᵐ[ν] J [] (α+t,κ,0)) →
      (∀ t ∈ Icc (0:ℝ) Umax, f (α,k,t) =ᵐ[ν] J [] (α,k,t)) →
      let A := D₀ (nativeGraphBasis 0)
      let U := D₀ (nativeGraphBasis 2)
      A =ᵐ[ν] J [nativeGraphBasis 0] (α,κ,0) →
      U =ᵐ[ν] J [nativeGraphBasis 2] (α,κ,0) →
      χ 0 = (α,k,0) → HasDerivAt χ z 0 → HasDerivAt g U 0 →
      (∀ a b : ℝ, a • A+b • U = 0 → a = 0 ∧ b = 0) →
      (∀ᶠ t in 𝓝 (0:ℝ), (χ t).2.1 = k ∧
        nativeRegularReadout A U (f (χ t)) = nativeRegularReadout A U (g t)) →
      z = (-(3*(nativeProfileDarkVariance α k T-nativeProfileDarkVariance α κ T)),0,1) ∧
      HasDerivAt (fun t ↦ f (χ t)) U 0 := by
  dsimp only
  intro f D₀ D g χ z hD₀ hD hRepA hRepU hA hU' hχ₀ hχ hg hRank hMatch
  obtain ⟨hTrap,hQuartic⟩ := nativeProfile_actual_B6_first_columns G hα hκ hk hT hU hδ hρ
    hρsmall hNear hNearA hH hMoment path hind harmonic hHarmonic targets
    f D₀ D hD₀ hD hRepA hRepU hA hU'
  have hD' : HasFDerivAt f D (χ 0) := hχ₀.symm ▸ hD
  exact nativeRegularProfile_first_shear hD' hχ hg hTrap hQuartic hRank hMatch

end C173.Call47
