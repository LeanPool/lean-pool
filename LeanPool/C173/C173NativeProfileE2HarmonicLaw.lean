/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileE1ReferenceChange

/-! # Physical trap changes have the same harmonic root for every spring -/
@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped NNReal ENNReal
namespace C173.Call47
open Pathwise RootDensity
open Call45 (stiffnessShiftSize)

variable {Ω Ω' Ω'' ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
  {P : Measure Ω} {P' : Measure Ω'} {P'' : Measure Ω''}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure P'']

/-- At every physical trap (a), the two native harmonic laws at
springs (k) and (k') have equal observed RN roots on the old baseline.
This keeps the trap changes themselves, not only the k-axis at fixed α. -/
theorem nativeProfile_harmonic_root_independent_spring (G : SimpleGraph ι) [DecidableRel G.Adj]
    {α κ a k k' T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (ha : 0 < a)
    (hk : 0 ≤ k) (hk' : 0 ≤ k') (hT : 0 < T)
    (hn : stiffnessShiftSize (harmonicGraphMatrix G α κ) (harmonicGraphMatrix G a k) < α / 4)
    (hn' : stiffnessShiftSize (harmonicGraphMatrix G α κ) (harmonicGraphMatrix G a k') < α / 4)
    {H : ℝ≥0} (hH : 0 < H)
    (ref : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (target : GibbsQuarticPath P' (harmonicGraphMatrix G a k) 0 0 T)
    (target' : GibbsQuarticPath P'' (harmonicGraphMatrix G a k') 0 0 T)
    (hind : target.InitialNoiseIndependent) (hind' : target'.InitialNoiseIndependent) :
    let K := harmonicGraphMatrix G α κ
    let μ := P.map (ref.stateSegment H)
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K T [] (a, k, 0) =ᵐ[μ.map obs]
      nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K T [] (a, k', 0) := by
  let K : ι → ι → ℝ := harmonicGraphMatrix G α κ
  let μ := P.map (ref.stateSegment H)
  let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let Q := μ.map obs
  let law := (P'.map (target.stateSegment H)).map obs
  let law' := (P''.map (target'.stateSegment H)).map obs
  let f := nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K T [] (a, k, 0)
  let g := nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K T [] (a, k', 0)
  have hCommon : law = law' :=
    native_harmonic_observation_law_eq G G rfl ha hk hk' hT target target' hind hind' hH
  have hf : law.rnDeriv Q =ᵐ[Q] fun y ↦ ENNReal.ofReal ((f y) ^ 2) :=
    nativeGraphConditionalMixedRootJet_matches_target_rn G (a, k, 0) hα hκ hT le_rfl hn hH
      ref target
  have hg : law.rnDeriv Q =ᵐ[Q] fun y ↦ ENNReal.ofReal ((g y) ^ 2) := by
    rw [hCommon]
    exact nativeGraphConditionalMixedRootJet_matches_target_rn G (a, k', 0) hα hκ hT le_rfl
      hn' hH ref target'
  have hfp (y) : 0 ≤ f y := by
    unfold f
    rw [nativeGraphConditionalMixedRootJet_nil]
    exact Real.sqrt_nonneg _
  have hgp (y) : 0 ≤ g y := by
    unfold g
    rw [nativeGraphConditionalMixedRootJet_nil]
    exact Real.sqrt_nonneg _
  change f =ᵐ[Q] g
  filter_upwards [hf, hg] with y hy hy'
  have he : (f y) ^ 2 = (g y) ^ 2 := by
    have h := congrArg ENNReal.toReal (hy.symm.trans hy')
    rwa [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at h
  exact (Real.sqrt_sq (hfp y)).symm.trans ((congrArg Real.sqrt he).trans (Real.sqrt_sq (hgp y)))

end C173.Call47
