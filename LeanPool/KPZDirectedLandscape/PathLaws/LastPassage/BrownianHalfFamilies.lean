/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianReversedIncrements
public import Mathlib.Probability.Independence.Basic

/-! # Brownian half families -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws

/-- Taking the forward increment half-path is continuous. Brownian tail route, Step 1. -/
theorem continuous_forwardIncrementHalfPath (a : ℝ) :
    Continuous (forwardIncrementHalfPath a) :=
  (ContinuousMap.continuous_precomp (Z := ℝ)
    (⟨fun t : ℝ≥0 => (t : ℝ), NNReal.continuous_coe⟩ : C(ℝ≥0, ℝ))).comp
    (continuous_reanchorPath_provider a)

/-- Taking the reversed increment half-path is continuous. Brownian tail route, Step 1. -/
theorem continuous_reversedIncrementHalfPath (a : ℝ) :
    Continuous (reversedIncrementHalfPath a) :=
  (ContinuousMap.continuous_precomp (Z := ℝ)
    (⟨fun t : ℝ≥0 => (t : ℝ), NNReal.continuous_coe⟩ : C(ℝ≥0, ℝ))).comp
    (continuous_reversedIncrementPath a)

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ι → Ω → C(ℝ, ℝ)}

/-- Independent paths have independent forward half-paths. Brownian tail route, Step 1. -/
theorem iIndepFun_forwardIncrementHalfPath (hB : iIndepFun B μ) (a : ℝ) :
    iIndepFun (fun i ω => forwardIncrementHalfPath a (B i ω)) μ :=
  hB.comp (fun _ => forwardIncrementHalfPath a)
    (fun _ => (continuous_forwardIncrementHalfPath a).measurable)

/-- Independent paths have independent reversed half-paths. Brownian tail route, Step 1. -/
theorem iIndepFun_reversedIncrementHalfPath (hB : iIndepFun B μ) (a : ℝ) :
    iIndepFun (fun i ω => reversedIncrementHalfPath a (B i ω)) μ :=
  hB.comp (fun _ => reversedIncrementHalfPath a)
    (fun _ => (continuous_reversedIncrementHalfPath a).measurable)

/-- Both half-path evaluation processes in every coordinate are standard Brownian motions.
Brownian tail route, Step 1. -/
theorem isBrownianReal_increment_half_families [IsProbabilityMeasure μ]
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) (a : ℝ) :
    (∀ i, IsBrownianReal (fun t ω => forwardIncrementHalfPath a (B i ω) t) μ) ∧
    (∀ i, IsBrownianReal (fun t ω => reversedIncrementHalfPath a (B i ω) t) μ) := by
  exact ⟨fun i => ((hB i).independent_increment_half_paths a).1,
    fun i => ((hB i).independent_increment_half_paths a).2.1⟩

/-- The complete forward and reversed half-path families of finitely many independent
two-sided Brownian paths are independent on the original probability space.
Brownian tail route, Step 1. -/
theorem independent_increment_half_families [Finite ι] [IsProbabilityMeasure μ]
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) (hInd : iIndepFun B μ) (a : ℝ) :
    IndepFun (fun ω i => forwardIncrementHalfPath a (B i ω))
      (fun ω i => reversedIncrementHalfPath a (B i ω)) μ := by
  let : Fintype ι := Fintype.ofFinite ι
  let F : ι → Ω → C(ℝ≥0, ℝ) := fun i ω => forwardIncrementHalfPath a (B i ω)
  let R : ι → Ω → C(ℝ≥0, ℝ) := fun i ω => reversedIncrementHalfPath a (B i ω)
  -- The two-sided laws supply almost everywhere measurability of the actual paths.
  have hFm (i : ι) : AEMeasurable (F i) μ :=
    (continuous_forwardIncrementHalfPath a).measurable.comp_aemeasurable
      (hB i).aemeasurable_and_zero_provider.1
  have hRm (i : ι) : AEMeasurable (R i) μ :=
    (continuous_reversedIncrementHalfPath a).measurable.comp_aemeasurable
      (hB i).aemeasurable_and_zero_provider.1
  have hFi : iIndepFun F μ := iIndepFun_forwardIncrementHalfPath hInd a
  have hRi : iIndepFun R μ := iIndepFun_reversedIncrementHalfPath hInd a
  -- Map each original coordinate to its pair of half-paths, keeping coordinate independence.
  have hPairs : iIndepFun (fun i ω => (F i ω, R i ω)) μ :=
    hInd.comp (fun _ w => (forwardIncrementHalfPath a w, reversedIncrementHalfPath a w))
      (fun _ => (continuous_forwardIncrementHalfPath a).measurable.prodMk
        (continuous_reversedIncrementHalfPath a).measurable)
  have hPairLaw := hPairs.map_fun_eq_pi_map (fun i => (hFm i).prodMk (hRm i))
  -- Each pair law factors by the accepted single-coordinate half-path theorem.
  have hFactor (i : ι) : μ.map (fun ω => (F i ω, R i ω)) =
      (μ.map (F i)).prod (μ.map (R i)) :=
    ((hB i).independent_increment_half_paths a).2.2.map_prod_eq_prod_map_map
      (hFm i) (hRm i)
  -- Rearrange the product of pair laws into the product of the two vector laws.
  let e := MeasurableEquiv.arrowProdEquivProdArrow C(ℝ≥0, ℝ) C(ℝ≥0, ℝ) ι
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (AEMeasurable.of_eval hFm) (AEMeasurable.of_eval hRm)).2
  calc
    μ.map (fun ω => (fun i => F i ω, fun i => R i ω)) =
        (μ.map (fun ω i => (F i ω, R i ω))).map e :=
      (AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
        (AEMeasurable.of_eval fun i => (hFm i).prodMk (hRm i))).symm
    _ = (Measure.pi fun i => (μ.map (F i)).prod (μ.map (R i))).map e := by
      rw [hPairLaw]
      simp_rw [hFactor]
    _ = (Measure.pi fun i => μ.map (F i)).prod (Measure.pi fun i => μ.map (R i)) :=
      (measurePreserving_arrowProdEquivProdArrow _ _ ι
        (fun i => μ.map (F i)) (fun i => μ.map (R i))).map_eq
    _ = (μ.map (fun ω i => F i ω)).prod (μ.map (fun ω i => R i ω)) := by
      rw [hFi.map_fun_eq_pi_map hFm, hRi.map_fun_eq_pi_map hRm]

end PathLaws

end
