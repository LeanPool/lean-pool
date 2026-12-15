/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileCommonBaseline
public import LeanPool.C173.C173NativeProfileT5PhysicalRNSeat
public import LeanPool.C173.C173NativeSixReflectionPhysical
public import LeanPool.C173.C173NativeCommonObservation
public import LeanPool.C173.C173NativeCoordinateRectangle
public import LeanPool.C173.C173HierarchyObservedLikelihood
import LeanPool.C173.C173StaticEq30ScalarKernel
import Mathlib.Tactic.FunProp

/-! # The actual original Rook curve on the common harmonic L² reference -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace C173.Call47
open Pathwise RootDensity Hierarchy
open Call38 (Site)
open C173.StaticEq30 (pairSimpleGraph)
open Call45 (stiffnessShiftSize)

/-- Seat the original Rook reflected B6 curve, its genuine positive-u
conditional root and unrestricted RN square on the identical Shrikhande
observation reference. No law is attached to the artificial negative
quartic continuation. -/
theorem nativeProfile_actual_Rook_curve_common
    {Ω Ω' Ωu : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ωu]
    {P : Measure Ω} {Q : Measure Ω'} {M : Measure Ωu}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure M]
    {α κ T amin U ρ : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hmin : 0 < amin)
    (hU : 0 < U) (hρ : 0 ≤ ρ) (hρsmall : ρ < α / 4)
    {H : ℝ≥0} (hH : 0 < H) {alo ahi klo khi : ℝ}
    (hal : alo < α) (hah : α < ahi) (hkl : klo < κ) (hkh : κ < khi)
    (hBox : ∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U),
      amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U)
    (hNear : ∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U),
      stiffnessShiftSize (harmonicGraphMatrix (pairSimpleGraph .rook) α κ)
        (harmonicGraphMatrix (pairSimpleGraph .rook) θ.1 θ.2.1) ≤ ρ)
    (hMoment : 2 * (((ρ + 2 * absEntries (harmonicGraphMatrix (pairSimpleGraph .rook) α κ) *
      ρ + ρ ^ 2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (R : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph .rook) α κ) 0 0 T)
    (S : GibbsQuarticPath Q (harmonicGraphMatrix (pairSimpleGraph .shrikhande) α κ) 0 0 T)
    (hR : R.InitialNoiseIndependent) (hS : S.InitialNoiseIndependent)
    (Ru : ∀ u : ℝ, 0 < u → GibbsQuarticPath M (harmonicGraphMatrix (pairSimpleGraph .rook) α κ)
      (fun _ ↦ u) 0 T) :
    let Γ := pairSimpleGraph .rook
    let K := harmonicGraphMatrix Γ α κ
    let μ := P.map (R.stateSegment H)
    let ν := homogeneousObservedLaw (H := H) S
    let target (u : ℝ) := if h : 0 < u then homogeneousObservedLaw (H := H) (Ru u h) else ν
    ∃ fR : ℝ → Lp ℝ 2 ν, ContDiffAt ℝ 5 fR 0 ∧ (fR 0 =ᵐ[ν] fun _ ↦ 1) ∧
      (∀ᶠ u in 𝓝[Ioi (0 : ℝ)] 0, fR u =ᵐ[ν] nativeGraphConditionalMixedRootJet Γ
        H.coe_nonneg μ K T [] (α, κ, u)) ∧
      ∀ᶠ u in 𝓝[Ioi (0 : ℝ)] 0, (target u).rnDeriv ν =ᵐ[ν] (fun y ↦ ENNReal.ofReal ((fR u y) ^ 2)) ∧
        ∀ᵐ y ∂ν, 0 ≤ fR u y := by
  classical
  let Γ := pairSimpleGraph .rook
  let K := harmonicGraphMatrix Γ α κ
  let μ := P.map (R.stateSegment H)
  let ν₀ := homogeneousObservedLaw (H := H) R
  let ν := homogeneousObservedLaw (H := H) S
  have law : ν₀ = ν := native_harmonic_observation_law_eq Γ (pairSimpleGraph .shrikhande) rfl
    hα hκ hκ hT R S hR hS hH
  let E := nativeL2EqualLaw ν₀ ν law
  let s := nativeGraphRectangle (alo, klo, 0) (ahi, khi, U)
  let Z := nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T
  let J (w : List NativeGraphParams) (θ : NativeGraphParams) (y : Call34.BrightPath H) :=
    if θ ∈ s then Z w θ y else 0
  obtain ⟨hJ, _, hr, _, hC⟩ := nativeGraphObservedRoot_B6_joint_contDiffAt Γ hα hκ hT hmin hU hρ hH
    alo ahi klo khi hal hah hkl hkh hBox hNear hMoment R hR
  change ∀ w θ, MemLp (J w θ) 2 ν₀ at hJ
  let F := nativeGraphSixReflection (fun θ ↦ (hJ [] θ).toLp (J [] θ))
  let line (u : ℝ) : NativeGraphParams := (α, κ, u)
  let f (u : ℝ) := E (F (line u))
  have hLine : ContDiffAt ℝ 5 line 0 := by unfold line; fun_prop
  have hF : ContDiffAt ℝ 5 F (line 0) := hC
  have hf : ContDiffAt ℝ 5 f 0 :=
    (E : Lp ℝ 2 ν₀ →L[ℝ] Lp ℝ 2 ν).contDiff.contDiffAt.comp 0 (hF.comp 0 hLine)
  have hAC : ν ≪ ν₀ := law ▸ Measure.AbsolutelyContinuous.rfl
  have inLine (u : ℝ) (hu : u ∈ Icc 0 U) : line u ∈ s :=
    ⟨⟨hal.le, hah.le⟩, ⟨hkl.le, hkh.le⟩, hu⟩
  have repr (u : ℝ) (hu : u ∈ Icc 0 U) : f u =ᵐ[ν] Z [] (line u) := by
    have he : F (line u) = (hJ [] (line u)).toLp (J [] (line u)) := hr _ (inLine u hu)
    have er : F (line u) =ᵐ[ν₀] Z [] (line u) := by
      rw [he]
      exact (hJ [] (line u)).coeFn_toLp.trans (Eventually.of_forall fun _ ↦ ite_eq_left
        (inLine u hu))
    exact (nativeL2EqualLaw_ae ν₀ ν law (F (line u))).trans (hAC.ae_eq er)
  have first : f 0 =ᵐ[ν] fun _ ↦ 1 := (repr 0 ⟨le_rfl, hU.le⟩).trans
    (Eventually.of_forall (nativeGraphConditionalMixedRootJet_baseline_eq_one Γ H.coe_nonneg
      μ hα hκ hT))
  have ev : ∀ᶠ u in 𝓝[Ioi (0 : ℝ)] 0, u ∈ Icc 0 U := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hU)] with u hu hu'
    exact ⟨hu.le, hu'.le⟩
  refine ⟨f, hf, first, ev.mono repr, ?_⟩
  filter_upwards [ev, self_mem_nhdsWithin] with u hu hu₀
  change 0 < u at hu₀
  have native := nativeProfile_original_RN_seat Γ hα hκ hT hH R (line u) hu.1
    ((hNear _ (inLine u hu)).trans_lt hρsmall) (Ru u hu₀) (F (line u)) (by
      have he : F (line u) = (hJ [] (line u)).toLp (J [] (line u)) := hr _ (inLine u hu)
      rw [he]
      exact (hJ [] (line u)).coeFn_toLp.trans (Eventually.of_forall fun _ ↦ ite_eq_left
        (inLine u hu)))
  change (homogeneousObservedLaw (H := H) (Ru u hu₀)).rnDeriv ν₀ =ᵐ[ν₀]
      (fun y ↦ ENNReal.ofReal ((F (line u) y) ^ 2)) ∧ ∀ᵐ y ∂ν₀, 0 ≤ F (line u) y at native
  have move := nativeL2EqualLaw_ae ν₀ ν law (F (line u))
  constructor
  · have hLawRN := congrArg (fun n ↦ (homogeneousObservedLaw (H := H) (Ru u hu₀)).rnDeriv n) law
    simp only [dite_eq_left hu₀]
    filter_upwards [hAC.ae_eq native.1, move] with y hy hm
    change (homogeneousObservedLaw (H := H) (Ru u hu₀)).rnDeriv ν y = ENNReal.ofReal ((f u y) ^ 2)
    change E (F (line u)) y = F (line u) y at hm
    rw [← hLawRN, show f u y = F (line u) y from hm]
    exact hy
  · filter_upwards [hAC.ae_le native.2, move] with y hy hm
    exact hm.symm ▸ hy

end C173.Call47
