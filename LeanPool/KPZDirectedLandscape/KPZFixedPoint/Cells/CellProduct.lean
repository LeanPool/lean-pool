/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Cells.CellMeasure
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FredholmMinorMeasure
public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs

/-!
# Product of tagged cells

The tuple map pushes the threshold product measure to restricted counting
measure with one factor of the mesh width per coordinate.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- Apply the tagged cell map to all entries of a Fredholm tuple. -/
noncomputable def packedCellTuple {k m j : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) (ξ b : Fin m → ℝ) (v : Fin j → Fin m × ℝ) :
    Fin j → Fin m × ℤ :=
  fun i => packedCellPoint h ε ξ b (v i)

theorem measurable_packedCellTuple {k m j : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) (ξ b : Fin m → ℝ) :
    Measurable (packedCellTuple (j := j) h ε ξ b) :=
  Measurable.of_eval fun i => (measurable_packedCellPoint h ε ξ b).comp (measurable_pi_apply i)

/-- The empty tuple has scaling factor one, as in the other product orders. -/
theorem map_packedCellTuple {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) (ξ b : Fin m → ℝ) (j : ℕ) :
    (fredholmMinorMeasure b j).map (packedCellTuple h ε ξ b) =
      ENNReal.ofReal (Real.sqrt ε.val) ^ j •
        Fredholm.tupleMeasure
          (TASEP.gapMeasure (fun i => ((TASEP.latticeObservation h ε (ξ i) - 1 : ℤ) : ℝ))) j := by
  let μ := TASEP.gapMeasure (fun i => ((TASEP.latticeObservation h ε (ξ i) - 1 : ℤ) : ℝ))
  let c := ENNReal.ofReal (Real.sqrt ε.val)
  have hσ : SigmaFinite (c • μ) := by
    refine Measure.sigmaFinite_iff_measure_singleton_lt_top.mpr fun v => ?_
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_singleton_lt_top (μ := μ))
  have hmap : ∀ _ : Fin j, SigmaFinite ((fredholmMeasure b).map (packedCellPoint h ε ξ b)) :=
    fun _ => map_packedCellPoint h ε ξ b ▸ hσ
  change (Measure.pi fun _ : Fin j => fredholmMeasure b).map
    (fun z i => packedCellPoint h ε ξ b (z i)) = c ^ j • Measure.pi fun _ : Fin j => μ
  rw [Measure.pi_map_pi (hμ := hmap) (fun _ => (measurable_packedCellPoint h ε ξ b).aemeasurable),
    map_packedCellPoint]
  change Measure.pi (fun _ : Fin j => c • μ) = c ^ j • Measure.pi fun _ : Fin j => μ
  apply Measure.ext_of_singleton
  intro v
  simp only [Measure.pi_singleton, smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Pull back an integrable function of the discrete tuple and cancel the
product cell volume against the inverse mesh factor. -/
theorem integral_packedCellTuple_scaled {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) (ξ b : Fin m → ℝ) (j : ℕ)
    (g : (Fin j → Fin m × ℤ) → ℝ)
    (hg : Integrable g (Fredholm.tupleMeasure
      (TASEP.gapMeasure (fun i => ((TASEP.latticeObservation h ε (ξ i) - 1 : ℤ) : ℝ))) j)) :
    Integrable (fun z => (Real.sqrt ε.val)⁻¹ ^ j * g (packedCellTuple h ε ξ b z))
      (fredholmMinorMeasure b j) ∧
      (∫ z, (Real.sqrt ε.val)⁻¹ ^ j * g (packedCellTuple h ε ξ b z)
          ∂fredholmMinorMeasure b j) =
        ∫ z, g z ∂Fredholm.tupleMeasure
          (TASEP.gapMeasure (fun i => ((TASEP.latticeObservation h ε (ξ i) - 1 : ℤ) : ℝ))) j := by
  let d := Real.sqrt ε.val
  have hd : 0 < d := Real.sqrt_pos_of_pos ε.property
  have hm : Integrable g ((fredholmMinorMeasure b j).map (packedCellTuple h ε ξ b)) := by
    rw [map_packedCellTuple]
    exact hg.smul_measure (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hf := measurable_packedCellTuple (j := j) h ε ξ b
  refine ⟨(hm.comp_measurable hf).const_mul _, ?_⟩
  rw [integral_const_mul, ← integral_map hf.aemeasurable hm.aestronglyMeasurable,
    map_packedCellTuple, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal hd.le,
    smul_eq_mul, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hd.ne', one_pow, one_mul]

end KPZDirectedLandscape.KPZFixedPoint
