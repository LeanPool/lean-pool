/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileE2ActionIntegral

/-! # Original trap root word equals half of the printed E2 score -/
@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
namespace C173.Call47
open Pathwise RootDensity Call38 StaticEq30

private theorem cast_trap_path_readback {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K K' : Site → Site → ℝ} {T : ℝ}
    (e : K = K') (p : GibbsQuarticPath P K 0 0 T) (hi : p.InitialNoiseIndependent)
    (H : ℝ≥0) :
    let q : GibbsQuarticPath P K' 0 0 T :=
      cast (congrArg (fun M ↦ GibbsQuarticPath P M 0 0 T) e) p
    q.InitialNoiseIndependent ∧ q.stateSegment H = p.stateSegment H := by
  subst K'
  exact ⟨hi, rfl⟩

private theorem singleton_root_half (G : PairGraph) {H : ℝ}
    (hH : 0 ≤ H) (μ : Measure (StatePath Site H)) [IsFiniteMeasure μ]
    {α k T : ℝ} (hα : 0 < α) (hk : 0 ≤ k) (hT : 0 < T) (y : C(Horizon H, ℝ))
    (d : NativeGraphParams) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α k
    nativeGraphConditionalMixedRootJet Γ hH μ K T [d] (α, k, 0) y =
      (1/2) * nativeGraphConditionalMixedJet Γ hH μ K T [d] (α, k, 0) y := by
  let Γ := pairSimpleGraph G
  let K : Site → Site → ℝ := harmonicGraphMatrix Γ α k
  have h (p : StatePath Site H) : nativeGraphPathDensity Γ hH p K T (α, k, 0) = 1 :=
    nativeGraphPathDensity_baseline_eq_one Γ hH hα hk hT p
  have h₀ : nativeGraphConditionalMixedJet Γ hH μ K T [] (α, k, 0) y = 1 := by
    unfold nativeGraphConditionalMixedJet
    simp only [nativeGraphPathMixedScore, NativeMixedScorePoly.score,
      NativeMixedScorePoly.eval, mul_one]
    simp only [h, integral_const, probReal_univ, smul_eq_mul, one_mul]
  change nativeGraphConditionalMixedRootJet Γ hH μ K T [d] (α, k, 0) y =
    (1/2) * nativeGraphConditionalMixedJet Γ hH μ K T [d] (α, k, 0) y
  simp only [nativeGraphConditionalMixedRootJet, NativeMixedScorePoly.observedScore,
    NativeMixedScorePoly.diff, NativeMixedScorePoly.eval, h₀, div_one, Real.sqrt_one,
      mul_one, one_mul, zero_add]

/-- Actual B5 trap-coordinate singleton on the true harmonic posterior.
It is exactly the original readout polynomial of Eq. (E2), divided by
two because this is the derivative of the square root of the likelihood. -/
theorem nativeProfile_E2_trap_root_word {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α k T : ℝ} (hα : 0 < α) (hk : 0 ≤ k) (hT : 0 < T)
    {H : ℝ≥0} (hH : 0 < H)
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α k
    let μ := P.map (path.stateSegment H)
    let obs : StatePath Site H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T [(1, 0, 0)] (α, k, 0)
      =ᵐ[μ.map obs] fun y ↦ (1/2) * nativeProfileTrapScoreOnPath α T y := by
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α k
  let μ := P.map (path.stateSegment H)
  let obs : StatePath Site H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let A := nativeProfileTrapAction (H := H) K T
  let v := nativeProfileDarkVariance α k T
  let Z := 16 * (v + T/(16 * α))/(2 * T)
  have hpK : pairStiffness G α k = K := pairStiffness_eq_harmonicGraphMatrix G α k
  have hpK' : (pairStiffness G α k : Site → Site → ℝ) = K := hpK
  let path' : GibbsQuarticPath P (pairStiffness G α k) 0 0 T :=
    cast (congrArg (fun M : Site → Site → ℝ ↦ GibbsQuarticPath P M 0 0 T) hpK'.symm) path
  have hi' : path'.InitialNoiseIndependent := (cast_trap_path_readback hpK'.symm path hind H).1
  have hState' : path'.stateSegment H = path.stateSegment H :=
    (cast_trap_path_readback hpK'.symm path hind H).2
  have hR (x : StatePath Site H) : nativeGraphPathDensity Γ H.coe_nonneg x K T (α, k, 0) = 1 :=
    nativeGraphPathDensity_baseline_eq_one Γ H.coe_nonneg hα hk hT x
  have hM := nativeProfile_E2_gibbs_mean G hα hk hT path' hi' hH
  have hRate : nativeGraphPartitionRatio Γ T [(1, 0, 0)] (α, k, 0) = -Z :=
    (nativeProfile_trap_partition_ratio_eq G hα hk hT).trans (congrArg Neg.neg hM)
  have hScore (x : StatePath Site H) :
      nativeGraphPathMixedScore Γ H.coe_nonneg x K T [(1, 0, 0)] (α, k, 0) = A x + Z := by
    have hSlope : nativeGraphActionSlope Γ H.coe_nonneg x K T (α, k, 0) (1, 0, 0) = A x :=
      nativeProfile_trap_slope_eq_action G α k T x
    simp only [nativeGraphPathMixedScore, NativeMixedScorePoly.score, NativeMixedScorePoly.diff,
      NativeMixedScorePoly.eval, hSlope, hRate, neg_neg, one_mul, zero_add]
  have hK : condDistrib id obs μ =ᵐ[μ.map obs]
      Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) :=
    harmonic_graph_native_conditional_kernel Γ hα hk hT path hind hH
  filter_upwards [hK] with y hy
  let ν := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
  have hν : condDistrib id obs μ y = ν := hy
  let : IsProbabilityMeasure ν := hν ▸ inferInstanceAs (IsProbabilityMeasure (condDistrib id
    obs μ y))
  have hAct : Integrable A ν ∧ (∫ x, A x ∂ν) = nativeProfileTrapScoreOnPath α T y - Z := by
    have hh := nativeProfile_E2_action_integral G hα hk hT path' hi' hH y
    dsimp only at hh
    rw [hState'] at hh
    change Integrable (nativeProfileTrapAction (pairStiffness G α k) T) ν ∧
      (∫ x, nativeProfileTrapAction (pairStiffness G α k) T x ∂ν) = _ at hh
    rw [hpK] at hh
    exact hh
  change nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T [(1, 0, 0)] (α, k, 0) y =
    (1/2) * nativeProfileTrapScoreOnPath α T y
  rw [singleton_root_half G H.coe_nonneg μ hα hk hT]
  unfold nativeGraphConditionalMixedJet
  change 1/2 * (∫ x, nativeGraphPathDensity Γ H.coe_nonneg x K T (α, k, 0) *
    nativeGraphPathMixedScore Γ H.coe_nonneg x K T [(1, 0, 0)] (α, k, 0) ∂condDistrib id obs
      μ y) = _
  simp only [hR, hScore, one_mul]
  rw [hν, integral_add hAct.1 (integrable_const Z), hAct.2, integral_const, probReal_univ,
    one_smul, sub_add_cancel]

end C173.Call47
