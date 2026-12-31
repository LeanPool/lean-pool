/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Percolation.Paths.Tails
public import Mathlib.Probability.Distributions.SetBernoulli

/-! # Indicator configurations and their product laws -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Percolation

/-- Applying the same measurable function to every weight preserves the i.i.d. property. -/
theorem isIIDWeights_map_coordinates (P : Measure Config)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
    (f : ℝ≥0 → ℝ≥0) (hf : Measurable f) :
    IsIIDWeights (P.map (fun ω e => f (ω e))) (F.map f) := by
  have hprod : P = Measure.infinitePi (fun _ : Edge => F) :=
    eq_infinitePi_of_iIndepFun hP.1 hP.2
  rw [hprod, Measure.infinitePi_map_pi _ (fun _ => hf)]
  exact ⟨iIndepFun_infinitePi (fun _ => measurable_id),
    fun e => (measurePreserving_eval_infinitePi (fun _ : Edge => F.map f) e).hasLaw⟩

/-- The weight of a closed coordinate is one, and that of an open coordinate is zero. -/
noncomputable def closedWeight (p : Prop) : ℝ≥0 := by
  classical
  exact if p then 0 else 1

/-- Propositional indicators are measurable on the discrete measurable space. -/
theorem measurable_closedWeight : Measurable closedWeight := Measurable.of_discrete

/-- The zero-one law corresponding to open-edge probability `q`. -/
noncomputable def closedLaw (q : unitInterval) : Measure ℝ≥0 :=
  (bernoulliMeasure True False q).map closedWeight

instance (q : unitInterval) : IsProbabilityMeasure (closedLaw q) :=
  by unfold closedLaw; infer_instance

/-- The mass at zero is exactly the open-edge probability. -/
theorem closedLaw_zero (q : unitInterval) :
    closedLaw q {0} = ENNReal.ofReal (q : ℝ) := by
  have hpre : closedWeight ⁻¹' {0} = {True} := by
    ext p
    by_cases hp : p <;> simp [closedWeight, hp]
  rw [closedLaw, Measure.map_apply measurable_closedWeight (measurableSet_singleton _), hpre]
  simp only [MeasurableSpace.measurableSet_top, mem_singleton_iff, eq_iff_iff, iff_true,
    not_false_eq_true, bernoulliMeasure_apply_of_mem_of_notMem]
  rw [ENNReal.ofReal_eq_coe_nnreal q.property.1]
  rfl

/-- Turn a set of open coordinates into zero-one edge weights. -/
noncomputable def closedWeights {ι : Type*} (S : Set ι) (i : ι) : ℝ≥0 :=
  closedWeight (i ∈ S)

theorem measurable_closedWeights {ι : Type*} :
    Measurable (closedWeights : Set ι → (ι → ℝ≥0)) :=
  measurable_pi_iff.2 fun i => measurable_closedWeight.comp (measurable_set_mem i)

/-- Independent Bernoulli open edges give independent zero-one closed-edge weights. -/
theorem map_closedWeights (ι : Type*) (q : unitInterval) :
    (setBernoulli (univ : Set ι) q).map closedWeights =
      Measure.infinitePi (fun _ : ι => closedLaw q) := by
  rw [setBernoulli_eq_map, Measure.map_map measurable_closedWeights measurable_setOfPred]
  change (Measure.infinitePi (fun _ : ι => bernoulliMeasure True False q)).map
    (fun χ i => closedWeight (χ i)) = _
  exact Measure.infinitePi_map_pi _ (fun _ => measurable_closedWeight)

/-- Above-level edges have unit weight; other edges have zero weight. -/
noncomputable def highWeight (b t : ℝ≥0) : ℝ≥0 := if b < t then 1 else 0

theorem measurable_highWeight (b : ℝ≥0) : Measurable (highWeight b) := by
  exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-- The mass at zero of the high-edge indicator law is the lower-tail probability. -/
theorem map_highWeight_zero (F : Measure ℝ≥0) (b : ℝ≥0) :
    F.map (highWeight b) {0} = F (Iic b) := by
  rw [Measure.map_apply (measurable_highWeight b) (measurableSet_singleton _)]
  congr 1
  ext t
  by_cases h : b < t <;> simp [highWeight, h, le_of_not_gt] at *

/-- Summing high-edge indicators gives the number of high darts, with multiplicity. -/
theorem walkCost_highWeight (ω : Config) (b : ℝ≥0) {x y : ℤ × ℤ} (γ : grid.Walk x y) :
    walkCost (fun e => highWeight b (ω e)) γ =
      ((γ.darts.filter fun d => b < ω ⟨d.edge, d.edge_mem⟩).length : ℝ≥0) := by
  unfold walkCost highWeight
  induction γ.darts with
  | nil => simp
  | cons d l ih =>
    by_cases hd : b < ω ⟨d.edge, d.edge_mem⟩ <;> simp [hd, ih, add_comm]

end AhlbergHoffman.Strict.Percolation
