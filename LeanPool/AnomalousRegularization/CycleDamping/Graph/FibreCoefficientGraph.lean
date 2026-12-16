/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.CycleDamping.Graph.FibreCoefficientHomogeneousEnergy
public import LeanPool.AnomalousRegularization.CycleEvolution.FibreCoefficientGraphModeRatio

/-! Uniform absolute convergence of the actual complete symbol coefficients. -/

@[expose] public noncomputable section

section
open Homogenization AVRegularity.Sobolev
open scoped ENNReal
open AVRegularity.CycleEvolution
namespace AVRegularity.CycleDamping.Graph

/-- The actual complete symbol has a weighted coefficient majorant uniform in time and contrast. -/
theorem fibreCoefficientFamily_weighted_symbol_le (η Cw : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1)
    (hCw : 0 ≤ Cw) (G : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hG : IsCellMetric (fun t _ => G t)) {v : ℝ → Vec 2 → Vec 2}
    (hv : IsCellDrift v)
    (hw : ∀ t x, Real.sqrt η * Real.sqrt (∑ i, v t x i ^ 2) ≤ Cw) :
    let r := fibreCoefficientFamily η Cw hη G hG hv hw
    (∑' p, fibreCoefficientWeight (ENNReal.ofReal (fibreCoefficientMajorantRadius Cw)) p *
      ⨆ t, ‖fibreCoefficientSymbol η G v r p t‖ₑ) ≤ ENNReal.ofReal (6 * Cw + 24) :=
  AVRegularity.CycleEvolution.fibreCoefficientFamily_weighted_symbol_le η Cw hη0 hη hCw G hG hv hw

export AVRegularity.CycleEvolution (fibreCoefficientFamily_symbol_series_absolute)

end AVRegularity.CycleDamping.Graph
end

section
open Homogenization AVRegularity.Sobolev MeasureTheory
open scoped ENNReal
open AVRegularity.CycleEvolution
namespace AVRegularity.CycleDamping.Graph

/-! Every-time identification of the literal projected coefficient forcing series. -/

export AVRegularity.CycleEvolution (fibreCoefficientFamily_projected_source_series)

end AVRegularity.CycleDamping.Graph
end

section
open Homogenization AVRegularity.Sobolev
open scoped ENNReal
open AVRegularity.CycleEvolution
namespace AVRegularity.CycleDamping.Graph

/-! Uniform all-frequency homogeneous bounds for the actual symbol family. -/

export AVRegularity.CycleEvolution (fibreCoefficientFamily_symbol_individual_le)

export AVRegularity.CycleEvolution (fibreCoefficientFamily_symbol_homogeneous_le)

end AVRegularity.CycleDamping.Graph
end

section
open Homogenization AVRegularity.Sobolev MeasureTheory
open scoped ENNReal
open AVRegularity.CycleEvolution
namespace AVRegularity.CycleDamping.Graph

/-! Absolute pointwise convergence of the actual value and flux coefficient series. -/

/-- The constructed value and actual scaled flux series converge absolutely jointly almost
everywhere. -/
theorem fibreCoefficientFamily_value_flux_summable_norm_ae (η Cw : ℝ) (hη : η ≤ 1)
    (hCw : 0 ≤ Cw) (G : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hG : IsCellMetric (fun t _ => G t)) {v : ℝ → Vec 2 → Vec 2}
    (hv : IsCellDrift v)
    (hw : ∀ t x, Real.sqrt η * Real.sqrt (∑ i, v t x i ^ 2) ≤ Cw)
    (ξ : Fin 2 → ℂ) (hξ : fibreNorm ξ ≤ fibreCoefficientMajorantRadius Cw) :
    let r := fibreCoefficientFamily η Cw hη G hG hv hw
    ∀ᵐ z ∂((volume.restrict Set.univ).prod (volume.restrict AVenhance.unitCube)),
      Summable (fun p => ‖fibreMonomial ξ p * cellValue (r p) z.1 z.2‖) ∧
      Summable (fun p => ‖fibreCoefficientScaledFlux η G r ξ p z.1 z.2‖) :=
  AVRegularity.CycleEvolution.fibreCoefficientFamily_value_flux_summable_norm_ae η Cw hη hCw G hG hv
    hw ξ hξ

end AVRegularity.CycleDamping.Graph
end

section
open MeasureTheory Homogenization AVRegularity.Sobolev
open scoped ENNReal BigOperators
open AVRegularity.CycleEvolution
namespace AVRegularity.CycleDamping.Graph

/-! The actual weighted coordinate means recover the arbitrary-frequency graph pairing. -/

local instance graphFibreCoefficientMeanCoordinateSeriesProbCube : IsProbabilityMeasure
  (volume.restrict AVenhance.unitCube) :=
  ⟨by simpa only [Measure.restrict_apply_univ] using cellCube_volume_one⟩

/-- The actual coordinate mean series is the arbitrary-frequency mean of the literal graph value. -/
theorem fibreCoefficientFamily_mean_coordinate_series (η Cw : ℝ) (hη : η ≤ 1)
    (hCw : 0 ≤ Cw) (G : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hG : IsCellMetric (fun t _ => G t)) {v : ℝ → Vec 2 → Vec 2}
    (hv : IsCellDrift v)
    (hw : ∀ t x, Real.sqrt η * Real.sqrt (∑ i, v t x i ^ 2) ≤ Cw)
    (ξ : Fin 2 → ℂ) (hξ : fibreNorm ξ ≤ fibreCoefficientMajorantRadius Cw) (t : ℝ) :
    let r := fibreCoefficientFamily η Cw hη G hG hv hw
    (∑ j : Fin 2, ξ j * ∑' p, fibreMonomial ξ p * cellMean (fun y =>
      fibreDriftCoupling η v (fibreCoordinateFrequency j) t y * cellValue (r p) t y)) =
      cellMean (fun y => fibreDriftCoupling η v ξ t y * cellValue (fibreSeriesJet r ξ) t y) :=
  AVRegularity.CycleEvolution.fibreCoefficientFamily_mean_coordinate_series η Cw hη hCw G hG hv hw ξ
    hξ t

end AVRegularity.CycleDamping.Graph
end

section
open MeasureTheory Homogenization AVRegularity.Sobolev
open scoped BigOperators
open AVRegularity.CycleEvolution
namespace AVRegularity.CycleDamping.Graph

export AVRegularity.CycleEvolution
  (fibreCoefficientFamily_drift_symbol_summable fibreCoefficientFamily_drift_symbol_series
   fibreCoefficientFamily_symbol_series)

end AVRegularity.CycleDamping.Graph
end

section
open MeasureTheory Homogenization AVRegularity.Sobolev
open scoped ENNReal BigOperators
open AVRegularity.CycleEvolution
namespace AVRegularity.CycleDamping.Graph

/-! Every-time identification of the actual nonlinear scalar Taylor series. -/

local instance graphFibreCoefficientUnprojectedGraphSeriesProbCube : IsProbabilityMeasure
  (volume.restrict AVenhance.unitCube) :=
  ⟨by simpa only [Measure.restrict_apply_univ] using cellCube_volume_one⟩

/-- The actual unprojected scalar forcing equals the nonlinear graph expression almost everywhere on
every trace. -/
theorem fibreCoefficientFamily_unprojected_graph_series (η Cw : ℝ) (hη : η ≤ 1)
    (hCw : 0 ≤ Cw) (G : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hG : IsCellMetric (fun t _ => G t)) {v : ℝ → Vec 2 → Vec 2}
    (hv : IsCellDrift v)
    (hw : ∀ t x, Real.sqrt η * Real.sqrt (∑ i, v t x i ^ 2) ≤ Cw)
    (ξ : Fin 2 → ℂ) (hξ : fibreNorm ξ ≤ fibreCoefficientMajorantRadius Cw) (t : ℝ) :
    let r := fibreCoefficientFamily η Cw hη G hG hv hw
    let ρ := cellValue (fibreSeriesJet r ξ)
    (fun x => ∑' p, fibreMonomial ξ p * fibreCoefficientSource η v r p t x) =ᵐ[volume.restrict
      AVenhance.unitCube]
      (fun x => -Complex.I * (fibreDriftCoupling η v ξ t x * (1 + ρ t x)) +
        Complex.I * ρ t x * cellMean (fun y => fibreDriftCoupling η v ξ t y * ρ t y)) :=
  AVRegularity.CycleEvolution.fibreCoefficientFamily_unprojected_graph_series η Cw hη hCw G hG hv hw
    ξ hξ t

end AVRegularity.CycleDamping.Graph
end

section
open MeasureTheory Homogenization AVRegularity.Sobolev
open scoped ENNReal
open AVRegularity.CycleEvolution
namespace AVRegularity.CycleDamping.Graph

/-! Identification of the actual projected scalar coefficient forcing with the graph source. -/

export AVRegularity.CycleEvolution (fibreCoefficientFamily_graph_source_series)

/-! The constructed literal Taylor series solves the actual nonlinear graph equation. -/

/-- The actual coefficient family gives a genuine mean-zero inverse for the literal nonlinear graph
source and flux. -/
theorem fibreCoefficientFamily_graph_isInverse (η Cw : ℝ) (hη : η ≤ 1)
    (hCw : 0 ≤ Cw) (G : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hG : IsCellMetric (fun t _ => G t)) {v : ℝ → Vec 2 → Vec 2}
    (hv : IsCellDrift v)
    (hw : ∀ t x, Real.sqrt η * Real.sqrt (∑ i, v t x i ^ 2) ≤ Cw)
    (ξ : Fin 2 → ℂ) (hξ : fibreNorm ξ ≤ fibreCoefficientMajorantRadius Cw) :
    let r := fibreCoefficientFamily η Cw hη G hG hv hw
    IsCellInverseValue ⟨fun t _ => G t, v, 0, 0⟩
      (fibreGraphSource η v ξ (cellValue (fibreSeriesJet r ξ)))
      (fibreGraphFlux η G ξ (cellValue (fibreSeriesJet r ξ))) (fibreSeriesJet r ξ) :=
  AVRegularity.CycleEvolution.fibreCoefficientFamily_graph_isInverse η Cw hη hCw G hG hv hw ξ hξ

end AVRegularity.CycleDamping.Graph
end

section
open Homogenization AVRegularity.Sobolev
open scoped ENNReal
open AVRegularity.CycleEvolution
namespace AVRegularity.CycleDamping.Graph

/-! An actual convergent fibre graph and symbol constructed from the literal inverse coefficients.
-/

/-- A graph bound depending only on the scaled drift bound. -/
def fibreCoefficientGraphBound (Cw : ℝ) : ℝ :=
  2 * (fibreCoefficientMajorantRadius Cw)⁻¹ + (6 * Cw + 24) + 2

/-- The literal coefficient construction gives the complete public fibre graph predicate. -/
theorem fibreCoefficientFamily_isFibreGraph (η Cw : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1)
    (hCw : 0 ≤ Cw) (G : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hG : IsCellMetric (fun t _ => G t)) {v : ℝ → Vec 2 → Vec 2}
    (hv : IsCellDrift v)
    (hw : ∀ t x, Real.sqrt η * Real.sqrt (∑ i, v t x i ^ 2) ≤ Cw) :
    let r := fibreCoefficientFamily η Cw hη G hG hv hw
    IsFibreGraph η G v (fibreCoefficientMajorantRadius Cw) (fibreCoefficientGraphBound Cw)
      r (fibreCoefficientSymbol η G v r) := by
  let r := fibreCoefficientFamily η Cw hη G hG hv hw
  let R := fibreCoefficientMajorantRadius Cw
  let C := fibreCoefficientGraphBound Cw
  have hR : 0 < R := fibreCoefficientMajorantRadius_pos hCw
  have hRi : 0 ≤ R⁻¹ := (inv_pos.mpr hR).le
  have hK : 0 ≤ 6 * Cw + 24 := by positivity
  have heC : C = 2 * R⁻¹ + (6 * Cw + 24) + 2 := rfl
  have h2 : 2 ≤ C := by rw [heC]; linarith
  have hC0 : 2 * R⁻¹ ≤ C := by rw [heC]; linarith
  have hCK : 6 * Cw + 24 ≤ C := by rw [heC]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fibreCoefficientFamily_symbol_low_order η Cw hη G hG hv hw
  · intro ξ hξ
    have hξ' : fibreNorm ξ ≤ R := hξ.le
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact ((fibreMonomial_weighted_energy_le R ξ hξ' _).trans
        (fibreCoefficientFamily_weighted_energy_le η Cw hη hCw G hG hv hw)).trans_lt (by simp)
    · exact fibreCoefficientFamily_symbol_series_absolute η Cw hη0 hη hCw G hG hv hw ξ hξ'
    · exact fibreCoefficientFamily_graph_isInverse η Cw hη hCw G hG hv hw ξ hξ'
    · intro t
      exact fibreCoefficientFamily_symbol_series η Cw hη hCw G hG hv hw ξ hξ' t
    · apply (fibreCoefficientFamily_summed_energy_le η Cw hη hCw G hG hv hw ξ hξ').trans
      have ht : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
      rw [ht, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply ENNReal.ofReal_le_ofReal
      change 2 * (fibreNorm ξ / R) ≤ C * fibreNorm ξ
      have he : 2 * (fibreNorm ξ / R) = (2 * R⁻¹) * fibreNorm ξ := by
        rw [div_eq_mul_inv]
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_right hC0 (fibreNorm_nonneg ξ)
  · intro n ξ
    apply (fibreCoefficientFamily_homogeneous_energy_le η Cw hη hCw G hG hv hw n ξ).trans
    apply ENNReal.ofReal_le_ofReal
    change 2 * (2 * R⁻¹) ^ n * fibreNorm ξ ^ n ≤ C * (2 / R) ^ n * fibreNorm ξ ^ n
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2 (by positivity)) (pow_nonneg (fibreNorm_nonneg ξ) n)
  · intro n ξ t
    apply (fibreCoefficientFamily_symbol_homogeneous_le η Cw hη0 hη hCw G hG hv hw n ξ t).trans
    change (6 * Cw + 24) * (2 * R⁻¹) ^ n * fibreNorm ξ ^ n ≤ C * (2 / R) ^ n * fibreNorm ξ ^ n
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCK (by positivity)) (pow_nonneg (fibreNorm_nonneg ξ) n)

end AVRegularity.CycleDamping.Graph
end
