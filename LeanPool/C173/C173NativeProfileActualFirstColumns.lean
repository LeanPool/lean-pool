/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileE1CommonTangent
public import LeanPool.C173.C173NativeProfileE2ExactWord
public import LeanPool.C173.C173NativeProfileE2HarmonicLaw
public import LeanPool.C173.C173NativeProfileFirstShearChart
import Mathlib.Tactic.Ring

/-! # Original common-reference trap and sheared quartic Gram columns -/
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

private theorem trap_line_deriv (α k : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((α + t, k, 0) : NativeGraphParams)) (nativeGraphBasis 0) 0 := by
  exact ((hasDerivAt_id (0 : ℝ)).const_add α).prodMk
    ((hasDerivAt_const (0 : ℝ) k).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))

private theorem quartic_line_deriv (α k : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((α, k, t) : NativeGraphParams)) (nativeGraphBasis 2) 0 := by
  exact (hasDerivAt_const (0 : ℝ) α).prodMk
    ((hasDerivAt_const (0 : ℝ) k).prodMk (hasDerivAt_id (0 : ℝ)))

private theorem right_physical_window {U : ℝ} (hU : 0 < U) :
    ∀ᶠ u in 𝓝[Ioi (0 : ℝ)] 0, u ∈ Icc (0 : ℝ) U := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hU)] with t hl hu
  exact ⟨hl.le, hu.le⟩

/-- The two actual root differential columns in the original common-readout
B6 chart at any nearby physical harmonic spring. The input other than
physical path families is the already established B6 differentiability
and its genuine physical representative/word seating. E2 identifies the
old A column, E1 identifies the old U column and the actual off-baseline
right derivative; the harmonic target law transfers the trap column.
No assumption of the conclusion about the off-baseline Gram columns. -/
theorem nativeProfile_actual_B6_first_columns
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
    (hMoment : 2 * (((ρ + 2 * absEntries (harmonicGraphMatrix (pairSimpleGraph G) α κ) * ρ +
      ρ ^ 2) / (4 * T)) *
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
    ∀ (f : NativeGraphParams → Lp ℝ 2 ν) (D₀ D : NativeGraphParams →L[ℝ] Lp ℝ 2 ν),
      HasFDerivAt f D₀ (α, κ, 0) → HasFDerivAt f D (α, k, 0) →
      (∀ t ∈ Icc (0 : ℝ) δ, f (α + t, k, 0) =ᵐ[ν] J [] (α + t, k, 0) ∧
        f (α + t, κ, 0) =ᵐ[ν] J [] (α + t, κ, 0)) →
      (∀ t ∈ Icc (0 : ℝ) Umax, f (α, k, t) =ᵐ[ν] J [] (α, k, t)) →
      let A := D₀ (nativeGraphBasis 0)
      let U := D₀ (nativeGraphBasis 2)
      A =ᵐ[ν] J [nativeGraphBasis 0] (α, κ, 0) →
      U =ᵐ[ν] J [nativeGraphBasis 2] (α, κ, 0) →
      D (nativeGraphBasis 0) = A ∧
      D (nativeGraphBasis 2) = U + (3 * (nativeProfileDarkVariance α k
        T-nativeProfileDarkVariance α κ T)) • A := by
  let Γ := pairSimpleGraph G
  let K : Site → Site → ℝ := harmonicGraphMatrix Γ α κ
  let μ := P.map (path.stateSegment H)
  let obs : StatePath Site H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let ν := μ.map obs
  let J := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T
  dsimp only
  intro f D₀ D hd₀ hd hRepA hRepU
  let A := D₀ (nativeGraphBasis 0)
  let U := D₀ (nativeGraphBasis 2)
  intro hA hW
  have hA' : A =ᵐ[ν] (fun y ↦ (1/2) * nativeProfileTrapScoreOnPath α T y) :=
    hA.trans (nativeProfile_E2_trap_root_word G hα hκ hT hH path hind)
  have hU' : U =ᵐ[ν] (fun y ↦ (1/2) * nativeProfileE1Score α κ T y) :=
    hW.trans (nativeProfile_E1_quartic_root_word G hα hκ hT hH path hind)
  have hAcomp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) δ) :
      f (α + t, k, 0) =ᵐ[ν] f (α + t, κ, 0) := by
    have ha : 0 < α + t := hα.trans_le (le_add_of_nonneg_right ht.1)
    have hna : α + t ∈ Icc α (α + δ) :=
      ⟨le_add_of_nonneg_right ht.1, add_le_add_right ht.2 α⟩
    have hHlaw := nativeProfile_harmonic_root_independent_spring Γ hα hκ ha hk hκ hT
      (hNearA _ hna).1 (hNearA _ hna).2 hH path
      (harmonic (α + t) k ha hk) (harmonic (α + t) κ ha hκ)
      (hHarmonic (α + t) k ha hk) (hHarmonic (α + t) κ ha hκ)
    exact (hRepA t ht).1.trans (hHlaw.trans (hRepA t ht).2.symm)
  have hDk : HasDerivWithinAt (fun t ↦ f (α + t, k, 0)) (D (nativeGraphBasis 0)) (Ioi 0) 0 := by
    have h : HasFDerivAt f D (α + 0, k, 0) := by simpa only [add_zero] using hd
    exact (h.comp_hasDerivAt 0 (trap_line_deriv α k)).hasDerivWithinAt
  have hD₀ : HasDerivWithinAt (fun t ↦ f (α + t, κ, 0)) A (Ioi 0) 0 := by
    have h : HasFDerivAt f D₀ (α + 0, κ, 0) := by simpa only [add_zero] using hd₀
    exact (h.comp_hasDerivAt 0 (trap_line_deriv α κ)).hasDerivWithinAt
  have hTrap : D (nativeGraphBasis 0) = A :=
    nativeProfile_quartic_reference_tangent
      (Lp.ext (hAcomp 0 ⟨le_rfl, hδ.le⟩))
      ((right_physical_window hδ).mono (fun t ht ↦ hAcomp t ht)) hDk hD₀
  obtain ⟨g, x, hgRep, hgd, hx⟩ := nativeProfile_actual_quartic_tangent_E1 G hα hκ hk hT hU
    hρ hρsmall
    hNear hH hMoment path (harmonic α k hα hk) hind (hHarmonic α k hα hk) targets
  have hz0 : f (α, k, 0) = g 0 :=
    Lp.ext ((hRepU 0 ⟨le_rfl, hU.le⟩).trans (hgRep 0 ⟨le_rfl, hU.le⟩).symm)
  have hzE : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, f (α, k, t) =ᵐ[ν] g t :=
    (right_physical_window hU).mono (fun t ht ↦ (hRepU t ht).trans (hgRep t ht).symm)
  have hDu : HasDerivWithinAt (fun t ↦ f (α, k, t)) (D (nativeGraphBasis 2)) (Ioi 0) 0 :=
    (hd.comp_hasDerivAt 0 (quartic_line_deriv α k)).hasDerivWithinAt
  have hQuartic : D (nativeGraphBasis 2) = x :=
    nativeProfile_quartic_reference_tangent hz0 hzE hDu hgd
  refine ⟨hTrap, ?_⟩
  rw [hQuartic]
  apply Lp.ext
  let c := 3 * (nativeProfileDarkVariance α k T-nativeProfileDarkVariance α κ T)
  filter_upwards [hx, hA', hU', Lp.coeFn_add U (c • A), Lp.coeFn_smul c A] with y hy ha hu hsum hmul
  have hs := nativeProfile_E1_score_shear (k := k) (κ := κ) hα.ne' hT.ne' y
  change x y = (U + c • A) y
  change (U + c • A) y = U y + (c • A) y at hsum
  change (c • A) y = c * A y at hmul
  rw [hy, hsum, hmul, hu, ha]
  calc
    _ = (1/2) * (nativeProfileE1Score α k T y-nativeProfileE1Score α κ T y+
        nativeProfileE1Score α κ T y) := by ring
    _ = _ := by rw [hs]; unfold c; ring

end C173.Call47
