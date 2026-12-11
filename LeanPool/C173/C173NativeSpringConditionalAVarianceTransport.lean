/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringActualSecondLog
public import LeanPool.C173.C173NativeSpringDarkSupport
public import LeanPool.C173.C173NativeSpringTranslatedAction
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FunProp

/-! # C173 Native Spring Conditional AVariance Transport -/
public section
noncomputable section
open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory Topology
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call47 C173.Call38
open C173.StaticEq30 (pairSimpleGraph pairStiffness_eq_harmonicGraphMatrix)


private theorem measurable_physical_clock_Transport {ι : Type*} [Finite ι] {H : ℝ}
    (hH : 0 ≤ H) {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Measurable (fun p : StatePath ι H => ∫ t in 0..H, f (extendPath hH p t)) := by
  let : Fintype ι := Fintype.ofFinite ι
  have hproj : Continuous (projIcc 0 H hH) := continuous_projIcc
  have hj : Continuous (fun z : StatePath ι H × ℝ => f (extendPath hH z.1 z.2)) :=
    hf.comp (continuous_eval.comp (continuous_fst.prodMk (hproj.comp continuous_snd)))
  have hm := hj.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 H))
  simpa only [intervalIntegral.integral_of_le hH] using hm.measurable

private theorem measurable_actionA_Transport {ι : Type*} [Fintype ι] {H : ℝ}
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
      ((measurable_physical_clock_Transport hH (hf i)).const_mul 4)).sub
      ((measurable_physical_clock_Transport hH (hp i)).const_mul (12 * T))).div_const _

open C173.Call43

/-- The actual original variance field in L₂ uses the same guard-free
bright translation of one native zero-mean dark law, not an abstract
variance law. Sum-zero support is simultaneous at all physical times. -/
theorem native_spring_actual_A_variance_dark_translation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H) :
    let X := path.stateSegment H
    let μ := P.map X
    let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
    let D := P.map (Call34.darkProject ∘ X)
    let K := harmonicGraphMatrix (pairSimpleGraph G) α κ
    let A (x : StatePath Site H) := physicalActionA K T H (extendPath H.coe_nonneg x)
    (∀ᵐ z ∂D, ∀ t : Horizon (H : ℝ), (∑ i : Site, z t i) = 0) ∧
    (∀ᵐ y ∂μ.map obs,
      Var[A;condDistrib id obs μ y] =
        Var[fun z => A (z + Call34.brightLift y);D]) := by
  let X := path.stateSegment H
  let μ := P.map X
  let obs : StatePath Site H → Call34.BrightPath H := Call34.observe
  let D := P.map (Call34.darkProject ∘ X)
  let K := harmonicGraphMatrix (pairSimpleGraph G) α κ
  let A (x : StatePath Site H) := physicalActionA K T H (extendPath H.coe_nonneg x)
  let _ : IsFiniteMeasure D := inferInstance
  have hO : AEMeasurable X P := path.stateSegment_aemeasurable (NNReal.coe_pos.mpr hH)
  have hZ : ∀ᵐ z ∂D, ∀ t : Horizon (H : ℝ), (∑ i : Site, z t i) = 0 :=
    (native_spring_dark_support_and_translation X hO).2
  have hK : condDistrib id obs μ =ᵐ[μ.map obs] Call34.shiftedDarkKernel D :=
    harmonic_graph_native_conditional_kernel (pairSimpleGraph G) hα hκ hT path hind hH
  have hA : Measurable A := measurable_actionA_Transport H.coe_nonneg K T
  change (∀ᵐ z ∂D, ∀ t : Horizon (H : ℝ), (∑ i : Site, z t i) = 0) ∧
    (∀ᵐ y ∂μ.map obs, Var[A;condDistrib id obs μ y] =
      Var[fun z => A (z + Call34.brightLift y);D])
  refine ⟨hZ, ?_⟩
  filter_upwards [hK] with y hy
  rw [hy, Call34.shiftedDarkKernel_apply]
  exact variance_map hA.aemeasurable (continuous_id.add continuous_const).measurable.aemeasurable

end C173.SpringBridge
