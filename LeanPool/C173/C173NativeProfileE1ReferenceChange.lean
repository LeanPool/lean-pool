/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileCommonBaseline
public import LeanPool.C173.C173NativeOffDiagonalRootRN
public import LeanPool.C173.C173NativeCommonObservation
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Positivity

/-! # Changing the center spring without changing the physical readout law -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
namespace C173.Call47
open Pathwise RootDensity
open Call45 (stiffnessShiftSize)

variable {Ω Ω' Ω'' ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
  {P : Measure Ω} {P' : Measure Ω'} {P'' : Measure Ω''}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure P'']

/-- Both physical harmonic references have the same unweighted observed
law. A common true target at spring k and trap α has the same nonnegative
RN root in both references. Every path here is the actual Gibbs source. -/
theorem nativeProfile_quartic_reference_root_ae (G : SimpleGraph ι) [DecidableRel G.Adj]
    {α κ k T u : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hT : 0 < T) (hu : 0 ≤ u)
    (hNear : stiffnessShiftSize (harmonicGraphMatrix G α κ) (harmonicGraphMatrix G α k) < α / 4)
    {H : ℝ≥0} (hH : 0 < H)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (shifted : GibbsQuarticPath P' (harmonicGraphMatrix G α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) (hshifted : shifted.InitialNoiseIndependent)
    (target : GibbsQuarticPath P'' (harmonicGraphMatrix G α k) (fun _ ↦ u) 0 T) :
    let K₀ := harmonicGraphMatrix G α κ
    let K₁ := harmonicGraphMatrix G α k
    let μ := P.map (path.stateSegment H)
    let μ' := P'.map (shifted.stateSegment H)
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K₀ T [] (α, k, u) =ᵐ[μ.map obs]
      nativeGraphConditionalMixedRootJet G H.coe_nonneg μ' K₁ T [] (α, k, u) := by
  let K₀ : ι → ι → ℝ := harmonicGraphMatrix G α κ
  let K₁ : ι → ι → ℝ := harmonicGraphMatrix G α k
  let μ := P.map (path.stateSegment H)
  let μ' := P'.map (shifted.stateSegment H)
  let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let Q := μ.map obs
  let Q' := μ'.map obs
  let law := (P''.map (target.stateSegment H)).map obs
  let a := nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K₀ T [] (α, k, u)
  let b := nativeGraphConditionalMixedRootJet G H.coe_nonneg μ' K₁ T [] (α, k, u)
  have hCommon : Q = Q' :=
    native_harmonic_observation_law_eq G G rfl hα hκ hk hT path shifted hind hshifted hH
  have hNear' : stiffnessShiftSize K₁ K₁ < α/4 := by
    simp only [stiffnessShiftSize, sub_self, abs_zero, Finset.sum_const_zero]
    positivity
  have ha : law.rnDeriv Q =ᵐ[Q] fun y ↦ ENNReal.ofReal ((a y) ^ 2) :=
    nativeGraphConditionalMixedRootJet_matches_target_rn G (α, k, u) hα hκ hT hu hNear hH
      path target
  have hb' : law.rnDeriv Q' =ᵐ[Q'] fun y ↦ ENNReal.ofReal ((b y) ^ 2) :=
    nativeGraphConditionalMixedRootJet_matches_target_rn G (α, k, u) hα hk hT hu hNear' hH
      shifted target
  have hb : law.rnDeriv Q =ᵐ[Q] fun y ↦ ENNReal.ofReal ((b y) ^ 2) := by
    rw [hCommon]
    exact hb'
  have hap (y) : 0 ≤ a y := by
    unfold a
    rw [nativeGraphConditionalMixedRootJet_nil]
    exact Real.sqrt_nonneg _
  have hbp (y) : 0 ≤ b y := by
    unfold b
    rw [nativeGraphConditionalMixedRootJet_nil]
    exact Real.sqrt_nonneg _
  change a =ᵐ[Q] b
  filter_upwards [ha, hb] with y hy hy'
  have he : (a y) ^ 2 = (b y) ^ 2 := by
    have h := congrArg ENNReal.toReal (hy.symm.trans hy')
    rwa [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at h
  exact (Real.sqrt_sq (hap y)).symm.trans ((congrArg Real.sqrt he).trans (Real.sqrt_sq (hbp y)))

/-- Equality of right-germ native roots in the common readout L² makes
their right derivatives identical, with no change of reference density. -/
theorem nativeProfile_quartic_reference_tangent {Y : Type*} [MeasurableSpace Y] {Q : Measure Y}
    {f g : ℝ → Lp ℝ 2 Q} {x y : Lp ℝ 2 Q}
    (h0 : f 0 = g 0) (he : ∀ᶠ u in 𝓝[Ioi (0 : ℝ)] 0, f u =ᵐ[Q] g u)
    (hf : HasDerivWithinAt f x (Ioi 0) 0) (hg : HasDerivWithinAt g y (Ioi 0) 0) :
    x = y := by
  have he' : f =ᶠ[𝓝[Ioi (0 : ℝ)] 0] g := he.mono (fun _ hu ↦ Lp.ext hu)
  have hf' := hf.congr_of_eventuallyEq he'.symm h0.symm
  exact (hf'.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans (hg.derivWithin
    (uniqueDiffWithinAt_Ioi 0))

end C173.Call47
