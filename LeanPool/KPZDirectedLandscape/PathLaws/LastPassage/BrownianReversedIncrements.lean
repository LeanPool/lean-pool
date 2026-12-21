/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.DriftedLawsAux

/-! # Brownian reversed increments -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

/-- Reverse the increments of a path around a deterministic point. -/
def reversedIncrementPath (a : ℝ) (w : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  -(reanchorPath a w).comp ⟨fun t => -t, continuous_neg⟩

/-- The reversed path evaluates to the original increment with reversed endpoints. Brownian tail route, Steps 1 and 4. -/
theorem reversedIncrementPath_apply (a : ℝ) (w : C(ℝ, ℝ)) (t : ℝ) :
    reversedIncrementPath a w t = w a - w (a - t) := by
  simp only [reversedIncrementPath, ContinuousMap.neg_apply, ContinuousMap.coe_comp,
    Function.comp_apply, reanchorPath, ContinuousMap.coe_mk]
  rw [neg_sub, show -t + a = a - t by ring]

/-- Reversal of increments is continuous in the compact-open topology. Brownian tail route, Steps 1 and 4. -/
theorem continuous_reversedIncrementPath (a : ℝ) :
    Continuous (reversedIncrementPath a) := by
  exact ((ContinuousMap.continuous_precomp (Z := ℝ)
    (⟨fun t : ℝ => -t, continuous_neg⟩ : C(ℝ, ℝ))).comp
    (continuous_reanchorPath_provider a)).neg

/-- Reversed increments retain the standard two-sided Brownian path law. Brownian tail route, Steps 1 and 4. -/
theorem IsTwoSidedBrownianReal.reversed_increments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → C(ℝ, ℝ)} (hB : IsTwoSidedBrownianReal B P) (a : ℝ) :
    IsTwoSidedBrownianReal (fun ω => reversedIncrementPath a (B ω)) P ∧
      IdentDistrib (fun ω => reversedIncrementPath a (B ω)) B P P := by
  -- Reanchor, then swap the two independent half-lines.
  let R : Ω → C(ℝ, ℝ) := fun ω => reanchorPath a (B ω)
  have hR : IsTwoSidedBrownianReal R P := (hB.reanchor_provider a).1
  let S : Ω → C(ℝ, ℝ) := fun ω => (R ω).comp ⟨fun t => -t, continuous_neg⟩
  have hS : IsTwoSidedBrownianReal S P := by
    refine ⟨hR.2.1, ?_, ?_⟩
    · simpa only [S, ContinuousMap.coe_comp, Function.comp_apply, ContinuousMap.coe_mk,
        neg_neg] using hR.1
    · simpa only [S, ContinuousMap.coe_comp, Function.comp_apply, ContinuousMap.coe_mk,
        neg_neg] using hR.2.2.symm
  -- Negate both halves and invoke uniqueness of the two-sided path law.
  have hrev : IsTwoSidedBrownianReal (fun ω => reversedIncrementPath a (B ω)) P :=
    hS.neg_paths
  exact ⟨hrev, hrev.identDistrib_provider hB⟩

/-- The forward and reversed half-paths based at a point. -/
def forwardIncrementHalfPath (a : ℝ) (w : C(ℝ, ℝ)) : C(ℝ≥0, ℝ) :=
  (reanchorPath a w).comp ⟨fun t => (t : ℝ), NNReal.continuous_coe⟩

/-- The backward increments, oriented toward the base point. -/
def reversedIncrementHalfPath (a : ℝ) (w : C(ℝ, ℝ)) : C(ℝ≥0, ℝ) :=
  (reversedIncrementPath a w).comp ⟨fun t => (t : ℝ), NNReal.continuous_coe⟩

/-- Evaluation of the forward increment half-path. Brownian tail route, Steps 1 and 4. -/
theorem forwardIncrementHalfPath_apply (a : ℝ) (w : C(ℝ, ℝ)) (t : ℝ≥0) :
    forwardIncrementHalfPath a w t = w (a + t) - w a := by
  simp only [forwardIncrementHalfPath, ContinuousMap.coe_comp, Function.comp_apply,
    ContinuousMap.coe_mk, reanchorPath, add_comm]

/-- Evaluation of the backward increment half-path. Brownian tail route, Steps 1 and 4. -/
theorem reversedIncrementHalfPath_apply (a : ℝ) (w : C(ℝ, ℝ)) (t : ℝ≥0) :
    reversedIncrementHalfPath a w t = w a - w (a - t) :=
  reversedIncrementPath_apply a w t

/-- The forward and reversed half-paths are independent standard Brownian paths. Brownian tail route, Steps 1 and 4. -/
theorem IsTwoSidedBrownianReal.independent_increment_half_paths
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → C(ℝ, ℝ)} (hB : IsTwoSidedBrownianReal B P) (a : ℝ) :
    IsBrownianReal (fun t ω => forwardIncrementHalfPath a (B ω) t) P ∧
    IsBrownianReal (fun t ω => reversedIncrementHalfPath a (B ω) t) P ∧
    IndepFun (fun ω => forwardIncrementHalfPath a (B ω))
      (fun ω => reversedIncrementHalfPath a (B ω)) P := by
  have hR := (hB.reanchor_provider a).1
  refine ⟨hR.1, (hB.reversed_increments a).1.1, ?_⟩
  -- The definition gives independence of the two evaluation processes.
  have hi := hR.2.2.comp (φ := id) (ψ := fun f : ℝ≥0 → ℝ => -f)
    measurable_id (by fun_prop)
  have he : IndepFun
      (fun ω t => forwardIncrementHalfPath a (B ω) t)
      (fun ω t => reversedIncrementHalfPath a (B ω) t) P := hi
  -- Lift evaluation independence to the continuous-path Borel spaces.
  unfold IndepFun Kernel.IndepFun at he ⊢
  simp only [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  simpa only [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_comp,
    Function.comp_def] using he

end PathLaws

end
