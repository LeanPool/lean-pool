/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringObservedSecondLog
public import LeanPool.C173.C173NativePhysicalEndpointClock
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # C173 Native Spring Actual Second Log -/

public section
noncomputable section
open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory Topology

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call47 C173.Call38
open C173.StaticEq30 (pairSimpleGraph pairStiffness_eq_harmonicGraphMatrix)

private theorem measurable_physical_clock {ι : Type*} [Finite ι] {H : ℝ}
    (hH : 0 ≤ H) {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Measurable (fun p : StatePath ι H => ∫ t in 0..H, f (extendPath hH p t)) := by
  let : Fintype ι := Fintype.ofFinite ι
  have hproj : Continuous (projIcc 0 H hH) := continuous_projIcc
  have hj : Continuous (fun z : StatePath ι H × ℝ => f (extendPath hH z.1 z.2)) :=
    hf.comp (continuous_eval.comp (continuous_fst.prodMk (hproj.comp continuous_snd)))
  have hm := hj.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 H))
  simpa only [intervalIntegral.integral_of_le hH] using hm.measurable

private theorem measurable_actionA {ι : Type*} [Fintype ι] {H : ℝ}
    (hH : 0 ≤ H) (K : ι → ι → ℝ) (T : ℝ) :
    Measurable (fun x : StatePath ι H => physicalActionA K T H (extendPath hH x)) := by
  have hv (v : ℝ) (i : ι) :
      Continuous (fun x : StatePath ι H => extendPath hH x v i) :=
    (continuous_apply i).comp (continuous_eval_const (projIcc 0 H hH v))
  have hp (i : ι) : Continuous (fun x : ι → ℝ => x i ^ 2) := (continuous_apply i).pow _
  have hf (i : ι) : Continuous (fun x : ι → ℝ => x i ^ 3 * quarticForce K 0 0 x i) :=
    ((continuous_apply i).pow _).mul ((continuous_apply i).comp (continuous_quarticForce K 0 0))
  unfold physicalActionA
  exact (Finset.univ.measurable_fun_sum fun i _ =>
    ((((hv 0 i).measurable.pow_const (4 : ℕ)).add ((hv H i).measurable.pow_const (4 : ℕ))).add
      ((measurable_physical_clock hH (hf i)).const_mul 4)).sub
      ((measurable_physical_clock hH (hp i)).const_mul (12 * T))).div_const _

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

/-- The entire second log coefficient of the native normalized B5
posterior, on its actual harmonic observed law. All original physical
action moments are obtained by conditioning the true stationary
path-law moment theorem. -/
theorem native_spring_actual_observed_second_log
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α κ
    let μ := P.map (path.stateSegment H)
    let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
    let A (x : StatePath Site H) := physicalActionA K T H (extendPath H.coe_nonneg x)
    let B (x : StatePath Site H) := physicalActionB T H (extendPath H.coe_nonneg x)
    let Z₁ := nativeGraphPartitionRatio Γ T [(0, 0, 1)] (α, κ, 0)
    let Z₂ := nativeGraphPartitionRatio Γ T [(0, 0, 1), (0, 0, 1)] (α, κ, 0)
    let R w := nativeGraphConditionalMixedJet Γ H.coe_nonneg μ K T w (α, κ, 0)
    ∀ᵐ y ∂μ.map obs, let η := condDistrib id obs μ y
      (R [(0, 0, 1), (0, 0, 1)] y-(R [(0, 0, 1)] y) ^ 2)/2 =
        -(∫ x, B x ∂η) + (1/2) * Var[A;η]-(1/2) * (Z₂-Z₁ ^ 2) := by
  let K := harmonicGraphMatrix (pairSimpleGraph G) α κ
  let μ := P.map (path.stateSegment H)
  let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
  let A (x : StatePath Site H) := physicalActionA K T H (extendPath H.coe_nonneg x)
  let B (x : StatePath Site H) := physicalActionB T H (extendPath H.coe_nonneg x)
  let _ : CompleteSpace (StatePath Site H) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Horizon (H : ℝ)) (Site→ℝ)).completeSpace
  let _ : PolishSpace (StatePath Site H) := inferInstance
  have hO : Measurable obs := (ContinuousMap.continuous_postcomp unweightedReadout).measurable
  have hmA : Measurable A := measurable_actionA H.coe_nonneg K T
  have hmB : Measurable B := by
    unfold B physicalActionB
    exact (Finset.univ.measurable_fun_sum fun i _ => measurable_physical_clock H.coe_nonneg
      ((continuous_apply i).pow 6)).div_const _
  let E (x : StatePath Site H) := 1 + physicalEnergyPower H 3 x
  have integrated (n : ℕ) : Integrable (fun x => E x ^ n) μ := by
    have h := integrable_native_endpoint_root_envelope (pairSimpleGraph G)
      (b := 0) hα hκ hT le_rfl hH (by simp only [zero_mul, mul_zero]; positivity) n path hind
    simpa only [zero_mul, Real.exp_zero, one_mul, E, μ] using h
  obtain ⟨C, hC, h⟩ := native_spring_physical_AB_energy_bound G α κ hT H
  have hA₂ : Integrable (fun x => (A x) ^ 2) μ := by
    refine ((integrated 2).const_mul (C ^ 2)).mono'
      (hmA.pow_const (2 : ℕ)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    have hx : |A x| ≤ C * E x := (le_add_of_nonneg_right (abs_nonneg (B x))).trans (h x)
    change ‖A x ^ 2‖ ≤ C ^ 2 * E x ^ 2
    rw [norm_pow, Real.norm_eq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have hB : Integrable B μ := by
    refine ((integrated 1).const_mul C).mono' hmB.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    change ‖B x‖ ≤ C * E x ^ 1
    rw [pow_one, Real.norm_eq_abs]
    exact (le_add_of_nonneg_left (abs_nonneg (A x))).trans (h x)
  have aeA := actual_cond_integrable μ obs hO (fun x => A x ^ 2) hA₂
  have aeB := actual_cond_integrable μ obs hO B hB
  dsimp only
  filter_upwards [aeA, aeB] with y ha hb
  have ma : MemLp A 2 (condDistrib id obs μ y) :=
    (memLp_two_iff_integrable_sq hmA.aestronglyMeasurable).2 ha
  exact native_spring_observed_second_log_at_own_reference G hα hκ hT μ y ⟨ma, hb⟩

end C173.SpringBridge
