/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringActionBrightDegree
public import LeanPool.C173.C173NativeSpringActualGaussianWindow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Dark Support -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call38

/-- Native dark projection removes exactly the unweighted bright
coordinate in the actual 16-site paths, at every original time. -/
theorem native_spring_dark_projection_zero_sum {H : ℝ}
    (x : StatePath Site H) (v : Horizon H) :
    (∑ i : Site, Call34.darkProject x v i) = 0 := by
  change (∑ i : Site, (x v i-(∑ j : Site, x v j)/(Fintype.card Site : ℝ))) = 0
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The original zero-observation shifted dark kernel is the actual
projected dark law. The dark sum-zero property holds simultaneously
at every physical time, and not just outside time-specific null sets. -/
theorem native_spring_dark_support_and_translation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ} (X : Ω → StatePath Site H) (hX : AEMeasurable X P) :
    let D := P.map (Call34.darkProject ∘ X)
    Call34.shiftedDarkKernel D (0 : Call34.BrightPath H) = D ∧
    (∀ᵐ z ∂D, ∀ v : Horizon H, (∑ i : Site, z v i) = 0) := by
  let Z := Call34.darkProject ∘ X
  let D := P.map Z
  have hProj : Continuous (Call34.darkProject : StatePath Site H → StatePath Site H) := by
    have hobs : Continuous (Call34.observe : StatePath Site H → Call34.BrightPath H) :=
      ContinuousMap.continuous_postcomp _
    have hlift : Continuous (Call34.brightLift : Call34.BrightPath H → StatePath Site H) :=
      ContinuousMap.continuous_postcomp _
    exact continuous_id.sub (hlift.comp hobs)
  have hZ : AEMeasurable Z P := hProj.measurable.comp_aemeasurable hX
  constructor
  · have hL : Call34.brightLift (0 : Call34.BrightPath H) = (0 : StatePath Site H) := by
      ext v i
      change (0 : ℝ)/_ = 0
      exact zero_div _
    rw [Call34.shiftedDarkKernel_apply, hL]
    simp only [add_zero, Measure.map_id']
  · exact (ae_map_iff hZ (by
      have hObs : Measurable (Call34.observe : StatePath Site H → Call34.BrightPath H) :=
        (ContinuousMap.continuous_postcomp _).measurable
      have hE : {z : StatePath Site H | ∀ v : Horizon H, (∑ i : Site, z v i) = 0} =
          (Call34.observe : StatePath Site H → Call34.BrightPath H) ⁻¹' {0} := by
        ext z
        constructor
        · intro hz
          change Call34.observe z = 0
          ext v
          exact hz v
        · intro hz v
          change Call34.observe z = 0 at hz
          exact congrArg (fun y : Call34.BrightPath H => y v) hz
      rw [hE]
      exact hObs (measurableSet_singleton _))).mpr
      (Filter.Eventually.of_forall fun w v => native_spring_dark_projection_zero_sum (X w) v)

end C173.SpringBridge
