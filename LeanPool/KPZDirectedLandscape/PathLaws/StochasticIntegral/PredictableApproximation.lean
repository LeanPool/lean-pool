/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P11SimpleIntegral.PredictableElementaryProcess
public import Mathlib.Probability.Process.Predictable

/-! # Predictable elementary cells

The empty elementary process and predictable rectangles used in [BI-3.4a].
-/

@[expose] public section
namespace PathLaws
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}

/-- A left-measurable coefficient on a deterministic cell is predictable; [BI-3.4a]. -/
theorem predictable_cell_measurable (s t : ℝ≥0) (ξ : Ω → ℝ)
    (hξ : Measurable[ℱ s] ξ) :
    Measurable[ℱ.predictable]
      (fun z : ℝ≥0 × Ω => if s < z.1 ∧ z.1 ≤ t then ξ z.2 else 0) := by
  classical
  intro V hV
  by_cases h0 : (0 : ℝ) ∈ V
  · have hset : (fun z : ℝ≥0 × Ω =>
        if s < z.1 ∧ z.1 ≤ t then ξ z.2 else 0) ⁻¹' V =
        (Ioc s t ×ˢ (ξ ⁻¹' Vᶜ))ᶜ := by
      ext z
      by_cases hz : s < z.1 ∧ z.1 ≤ t <;> simp [hz, h0]
    rw [hset]
    exact (measurableSet_predictable_Ioc_prod s t (hξ hV.compl)).compl
  · have hset : (fun z : ℝ≥0 × Ω =>
        if s < z.1 ∧ z.1 ≤ t then ξ z.2 else 0) ⁻¹' V =
        Ioc s t ×ˢ (ξ ⁻¹' V) := by
      ext z
      by_cases hz : s < z.1 ∧ z.1 ≤ t <;> simp [hz, h0]
    rw [hset]
    exact measurableSet_predictable_Ioc_prod s t (hξ hV)

/-- The elementary process with no cells, used in the L² construction of [BI-3.4a]. -/
noncomputable def elementaryZero : PredictableElementary ℱ T P where
  count := 0
  left := Fin.elim0
  right := Fin.elim0
  left_le_right := fun k => Fin.elim0 k
  coeff := Fin.elim0
  measurable_coeff := fun k => Fin.elim0 k
  memLp_coeff := fun k => Fin.elim0 k

/-- The empty elementary process vanishes at every time and sample; [BI-3.4a]. -/
theorem process_zero (u : ℝ≥0) (ω : Ω) :
    (elementaryZero : PredictableElementary ℱ T P).process u ω = 0 := by
  change (∑ k : Fin 0, _) = 0
  exact Fin.sum_univ_zero _

end PathLaws
end
