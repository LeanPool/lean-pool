/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzaEdgeEvidence

/-! Shift the unbiased two-phase crossing tape by any *integer* visit,
preparing a marked Campbell estimate for the target timing boundaries. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Equal mixture of the two possible crossing-origin phases. -/
def mixedRoot (k c hc) := ((2:ℝ≥0∞)⁻¹) • atCross k c hc false + ((2:ℝ≥0∞)⁻¹) • atCross k c hc true
instance (k c hc) : IsProbabilityMeasure (mixedRoot k c hc) where
  measure_univ := by simp [mixedRoot,ENNReal.inv_two_add_inv_two]
/-- Reindex the length environment to place integer interval `j` at the origin. -/
def rootAt (j : ℤ) (v : Lengths) : Lengths := fun i => v (i+j)
theorem rootAt_meas (j : ℤ) : Measurable (rootAt j) := Measurable.of_eval
    (fun i => measurable_pi_apply (i+j))
theorem rootAt_add (i j : ℤ) : rootAt
    (i+j)=rootAt i ∘ rootAt j := by funext s k;simp [rootAt,add_assoc]
theorem rootAt_zero : rootAt 0=id := by funext s k;simp [rootAt]
theorem tape_invariant (k c hc) (j : ℤ) :
    MeasurePreserving (rootAt j) (mixedRoot k c hc) (mixedRoot k c hc) := by
  let P := mixedRoot k c hc
  have step : P.map (rootAt 1) = P := by
    change (mixedRoot k c hc).map A62U12.Ideal.next = mixedRoot k c hc
    rw [mixedRoot, Measure.map_add _ _ next_meas, Measure.map_smul, Measure.map_smul,
        (crossing_next k c hc true).map_eq, (crossing_next k c hc false).map_eq] <;>
      first
      | exact next_meas.aemeasurable
      | simp [add_comm]
  have prev : P.map (rootAt (-1)) = P := by
    have e := congrArg (Measure.map (rootAt (-1))) step
    rw [Measure.map_map (rootAt_meas _) (rootAt_meas _), ← rootAt_add] at e
    simpa [rootAt_zero] using e.symm
  refine ⟨rootAt_meas _, ?_⟩
  change P.map _ = P;
  induction j using Int.induction_on with
  | zero => rw [rootAt_zero, Measure.map_id]
  | succ j ih =>
    rw [add_comm, rootAt_add, ← Measure.map_map (rootAt_meas _) (rootAt_meas _), ih, step]
  | pred j ih =>
    rw [show -(j : ℤ) - 1 = (-1) + (-(j : ℤ)) by ring, rootAt_add, ←
      Measure.map_map (rootAt_meas _) (rootAt_meas _), ih, prev]
theorem edge_rootAt (s : Lengths) (j i : ℤ) : edge (rootAt j s) i=edge s (i+j)-edge s j := by
  refine Int.inductionOn' (motive:=fun n => edge (rootAt j s) n=edge s (n+j)-edge s j) i 0 ?_ ?_ ?_
  · simp [edge_zero]
  · intro n _ ih;rw [edge_next,ih,show n+1+j=(n+j)+1 by ring,edge_next]
    change _+(s (n+j):ℝ)=_;ring
  · intro n _ ih
    have e := edge_next (rootAt j s) (n-1);rw [show n-1+1=n by ring,ih] at e
    have d := edge_next s (n-1+j);rw [show n-1+j+1=n+j by ring] at d
    change _= _+(s (n-1+j):ℝ) at e;linarith
theorem root_marginal (k c hc) {E : Set ℝ≥0} (mE : MeasurableSet E) :
    mixedRoot k c hc {s | s 0 ∈ E} = expLaw E := by
  have q (b : Bool) : atCross k c hc b {s | s 0 ∈ E} = expLaw E := by
    rw [← crossing_time k c hc b 0]; symm;
    apply
      Measure.map_apply (show Measurable (fun v : Lengths => v 0) from measurable_pi_apply 0)
        mE
  rw [mixedRoot, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, q, q]
  simp [← add_mul, ENNReal.inv_two_add_inv_two]
end A62U12.Ideal
