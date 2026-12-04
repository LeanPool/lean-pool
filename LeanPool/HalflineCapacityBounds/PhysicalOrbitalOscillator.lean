/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.PhysicalDensityTraceInequality

/-! Physical Orbital Oscillator for the accepted finite-energy statements. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal ComplexOrder
namespace CXS6105f.DirichletCore
open HalflineGround C112.Hilbert
/-- The literal coordinate moment is the existing graph's weighted norm. -/
theorem graph_extendedEnergy_eq_norm_sq {g : GraphPoint} (hg : g ∈ dirichletGraph) :
    extendedMoment halfline g.1 = ENNReal.ofReal (‖g.2.1‖^2) := by
  rw [extendedMoment_eq_integral (graph_resource_integrable hg).2.1]
  congr 1
  rw [l2_norm_squared]
  apply integral_congr_ae
  filter_upwards [graph_weighted_component hg] with x hx
  rw [hx,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
/-- The literal full-line physical position moment is the derivative norm. -/
theorem graph_extendedPosition_eq_norm_sq {g : GraphPoint} (hg : g ∈ dirichletGraph) :
    extendedMoment volume (physicalWavefunction g.1) = ENNReal.ofReal (‖g.2.2‖^2) := by
  calc
    extendedMoment volume (physicalWavefunction g.1) =
        ENNReal.ofReal (∫ q : ℝ, q^2*‖physicalWavefunction g.1 q‖^2) :=
      extendedMoment_eq_integral (graph_inverseFourier_position hg).1
    _ = ENNReal.ofReal (‖g.2.2‖^2) := by
      congr 1
      exact (graph_inverseFourier_position hg).2.trans (l2_norm_squared g.2.2).symm
/-- The unchanged graph's oscillator inequality, expressed using literal
physical extended moments rather than totalized Bochner integrals. -/
theorem graph_extendedPhysical_oscillator {g : GraphPoint} (hg : g ∈ dirichletGraph)
    (k : ℝ) :
    ENNReal.ofReal (3*k*‖g.1‖^2) ≤
      extendedMoment volume (physicalWavefunction g.1)+
        ENNReal.ofReal (k^2)*extendedMoment halfline g.1 := by
  rw [graph_extendedEnergy_eq_norm_sq hg,graph_extendedPosition_eq_norm_sq hg,
    ← ENNReal.ofReal_mul (sq_nonneg k),
    ← ENNReal.ofReal_add (sq_nonneg ‖g.2.2‖) (by positivity : 0 ≤ k^2*‖g.2.1‖^2)]
  exact ENNReal.ofReal_le_ofReal (graph_oscillator_lower_bound hg k)
/-- Each actual square-root image has finite literal moments whenever the
existing physical traces are finite. No enumeration or diagonalization. -/
theorem physicalDensity_images_finite {ι : Type*}
    (b : HilbertBasis ι ℂ HL2) (G : HL2 →L[ℂ] HL2)
    (hE : physicalEnergyTrace b G ≠ ∞) (hQ : physicalPositionTrace b G ≠ ∞) :
    ∀ i, extendedMoment halfline (positiveOperatorSqrt G (b i)) ≠ ∞ ∧
      extendedMoment volume (physicalWavefunction (positiveOperatorSqrt G (b i))) ≠ ∞ := by
  rw [physicalEnergyTrace_eq_tsum] at hE
  rw [physicalPositionTrace_eq_tsum] at hQ
  intro i
  exact ⟨ne_top_of_tsum_ne_top hE i,ne_top_of_tsum_ne_top hQ i⟩
end CXS6105f.DirichletCore
