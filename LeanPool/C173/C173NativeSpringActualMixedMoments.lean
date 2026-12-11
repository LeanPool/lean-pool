/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringMixedLogIdentity
public import LeanPool.C173.C173NativeSpringActualSecondLog
public import LeanPool.C173.C173NativeMixedWordGrowth
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # C173 Native Spring Actual Mixed Moments -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call46 C173.Call47
open C173.StaticEq30 (pairSimpleGraph)

private theorem actual_cond_integrable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsFiniteMeasure μ] (obs : X → Y) (hobs : Measurable obs)
    (f : X → ℝ) (hf : Integrable f μ) :
    ∀ᵐ y ∂μ.map obs, Integrable f (condDistrib id obs μ y) := by
  let T (x : X) := (obs x, x)
  let f' (z : Y × X) := f z.2
  have he : (μ.map T).map Prod.snd = μ := by
    have hT : Measurable T := hobs.prodMk measurable_id
    rw [Measure.map_map measurable_snd hT]
    exact Measure.map_id
  have hI : Integrable f' (μ.map T) :=
    (show Integrable f ((μ.map T).map Prod.snd) from he.symm ▸ hf).comp_measurable measurable_snd
  exact ((hI.aestronglyMeasurable.ae_integrable_condDistrib_map_iff hobs.aemeasurable
    aemeasurable_id).mpr hI).1

/-- The actual harmonic posterior has both original slope L² moments and
the original cross-action L¹ moment. These are derived from the exact
stationary path energy envelope, not supplied as hypotheses. -/
theorem native_spring_actual_mixed_action_conditional_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (v w : NativeGraphParams) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α κ
    let μ := P.map (path.stateSegment H)
    let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
    ∀ᵐ y ∂μ.map obs, let η := condDistrib id obs μ y
      MemLp (fun x => nativeGraphActionSlope Γ H.coe_nonneg x K T (α, κ, 0) v) 2 η ∧
      MemLp (fun x => nativeGraphActionSlope Γ H.coe_nonneg x K T (α, κ, 0) w) 2 η ∧
      Integrable (fun x => nativeGraphActionCross Γ H.coe_nonneg x T w v) η := by
  let Γ := pairSimpleGraph G
  let K := harmonicGraphMatrix Γ α κ
  let μ := P.map (path.stateSegment H)
  let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
  let E (x : StatePath Site H) := 1 + physicalEnergyPower H 3 x
  let _ : CompleteSpace (StatePath Site H) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Horizon (H : ℝ)) (Site→ℝ)).completeSpace
  let _ : PolishSpace (StatePath Site H) := inferInstance
  have hO : Measurable obs := (ContinuousMap.continuous_postcomp unweightedReadout).measurable
  have moments (n : ℕ) : Integrable (fun x => E x ^ n) μ := by
    have h := integrable_native_endpoint_root_envelope Γ
      (b := 0) hα hκ hT le_rfl hH (by simp only [zero_mul, mul_zero]; positivity) n path hind
    simpa only [zero_mul, Real.exp_zero, one_mul, E, μ] using h
  let S (θ d : NativeGraphParams) (x : StatePath Site H) :=
    nativeGraphActionSlope Γ H.coe_nonneg x K T θ d
  have meas (θ d : NativeGraphParams) : Measurable (S θ d) :=
    measurable_mixedActionLinearScore H.coe_nonneg K (harmonicGraphMatrix Γ θ.1 θ.2.1)
      (harmonicGraphMatrix Γ d.1 d.2.1) T θ.2.2 d.2.2
  have bound (θ d : NativeGraphParams) :
      ∃ C ≥ 0, ∀ x : StatePath Site H, |S θ d x| ≤ C * E x := by
    obtain ⟨C, C0, hC⟩ := native_action_affine_scores_le_sixth_energy K
      (harmonicGraphMatrix Γ θ.1 θ.2.1) (harmonicGraphMatrix Γ d.1 d.2.1) hT θ.2.2 d.2.2 H
    exact ⟨C, C0, fun x => (le_add_of_nonneg_right (abs_nonneg _)).trans (hC x)⟩
  have square (θ d : NativeGraphParams) : Integrable (fun x => S θ d x ^ 2) μ := by
    obtain ⟨C, _, hC⟩ := bound θ d
    refine ((moments 2).const_mul (C ^ 2)).mono' ((meas θ d).pow_const (2 : ℕ)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    change ‖S θ d x ^ 2‖ ≤ C ^ 2 * E x ^ 2
    rw [norm_pow, Real.norm_eq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  have first (θ d : NativeGraphParams) : Integrable (S θ d) μ := by
    obtain ⟨C, _, hC⟩ := bound θ d
    refine ((moments 1).const_mul C).mono' (meas θ d).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    change ‖S θ d x‖ ≤ C * E x ^ 1
    rw [pow_one, Real.norm_eq_abs]
    exact hC x
  let C (x : StatePath Site H) := nativeGraphActionCross Γ H.coe_nonneg x T w v
  have diff (x : StatePath Site H) : C x = S v w x-S 0 w x := by
    have e := nativeGraphActionSlope_affine_cross Γ H.coe_nonneg x K T 0 w v 1
    simp only [one_smul, zero_add, one_mul] at e
    change S v w x = S 0 w x + C x at e
    linarith only [e]
  have iC : Integrable C μ := ((first v w).sub (first 0 w)).congr
    (Eventually.of_forall fun x => (diff x).symm)
  have av := actual_cond_integrable μ obs hO (fun x => S (α, κ, 0) v x ^ 2) (square (α, κ, 0) v)
  have aw := actual_cond_integrable μ obs hO (fun x => S (α, κ, 0) w x ^ 2) (square (α, κ, 0) w)
  have ac := actual_cond_integrable μ obs hO C iC
  change ∀ᵐ y ∂μ.map obs, let η := condDistrib id obs μ y
    MemLp (S (α, κ, 0) v) 2 η ∧ MemLp (S (α, κ, 0) w) 2 η ∧ Integrable C η
  filter_upwards [av, aw, ac] with y hv hw hc
  exact ⟨(memLp_two_iff_integrable_sq (meas (α, κ, 0) v).aestronglyMeasurable).2 hv,
    (memLp_two_iff_integrable_sq (meas (α, κ, 0) w).aestronglyMeasurable).2 hw, hc⟩

end C173.SpringBridge
