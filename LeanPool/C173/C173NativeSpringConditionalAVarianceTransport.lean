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
  have hA : Measurable A := measurable_physicalActionA H.coe_nonneg K T
  change (∀ᵐ z ∂D, ∀ t : Horizon (H : ℝ), (∑ i : Site, z t i) = 0) ∧
    (∀ᵐ y ∂μ.map obs, Var[A;condDistrib id obs μ y] =
      Var[fun z => A (z + Call34.brightLift y);D])
  refine ⟨hZ, ?_⟩
  filter_upwards [hK] with y hy
  rw [hy, Call34.shiftedDarkKernel_apply]
  exact variance_map hA.aemeasurable (continuous_id.add continuous_const).measurable.aemeasurable

end C173.SpringBridge
