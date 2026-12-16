/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # A level above the essential infimum with small lower-tail mass -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology NNReal

namespace AhlbergHoffman.Strict.Percolation

/-- The law has no mass strictly below its essential infimum. -/
theorem measure_Iio_weightEssInf (F : Measure ℝ≥0) :
    F (Iio (weightEssInf F)) = 0 := by
  let S := {a : ℝ≥0 | F (Iio a) = 0}
  have hS : S.Nonempty := ⟨0, by simp [S]⟩
  have hcover : Iio (weightEssInf F) ⊆ ⋃ a : S, Iio (a : ℝ≥0) := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := exists_lt_of_lt_csSup hS hx
    exact mem_iUnion.2 ⟨⟨a, ha⟩, hxa⟩
  obtain ⟨T, hT, hcoverT⟩ :=
    (IsLindelof.of_coe (s := Iio (weightEssInf F))).elim_countable_subcover
      (fun a : S => Iio (a : ℝ≥0)) (fun _ => isOpen_Iio) hcover
  exact measure_mono_null hcoverT ((measure_biUnion_null_iff hT).2 fun a _ => a.property)

/-- The lower tail at the essential infimum consists exactly of its atom, in measure. -/
theorem measure_Iic_weightEssInf (F : Measure ℝ≥0) :
    F (Iic (weightEssInf F)) = F {weightEssInf F} := by
  rw [← Iio_union_right, measure_union (by simp) (measurableSet_singleton _),
    measure_Iio_weightEssInf, zero_add]

/-- Small mass at the essential infimum leaves a strictly larger level with small lower tail. -/
theorem exists_high_level (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) :
    ∃ b : ℝ≥0, weightEssInf F < b ∧ F (Iic b) < (1 / 2 : ℝ≥0∞) := by
  let s : ℕ → Set ℝ≥0 := fun k => Iic (weightEssInf F + 1 / ((k : ℝ≥0) + 1))
  have hanti : Antitone s := by
    intro i j hij
    apply Iic_subset_Iic.mpr
    gcongr
  have hinter : (⋂ k, s k) = Iic (weightEssInf F) := by
    ext x
    simp only [mem_iInter, s, mem_Iic]
    constructor
    · intro h
      by_contra hx
      have hgap : 0 < x - weightEssInf F := tsub_pos_iff_lt.mpr (not_le.mp hx)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hgap
      have hle := h k
      have : weightEssInf F + 1 / ((k : ℝ≥0) + 1) < x := by
        simpa only [add_comm] using (lt_tsub_iff_right.mp hk)
      exact (not_lt_of_ge hle) this
    · intro h k
      exact h.trans (le_add_of_nonneg_right (by positivity))
  have ht := tendsto_measure_iInter_atTop (μ := F)
    (fun _ => measurableSet_Iic.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_Iic_weightEssInf] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hAtom)).exists
  exact ⟨weightEssInf F + 1 / ((k : ℝ≥0) + 1), lt_add_of_pos_right _ (by positivity), hk⟩

end AhlbergHoffman.Strict.Percolation
