/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite-vector moment bound

The `Pi` norm is the maximum over the coordinates, so a positive power of it
is bounded by the sum of the same powers of the coordinate norms.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace C173.Brownian

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}

/-- The positive power of a finite vector's maximum norm is at most the sum of the
coordinate powers. This also applies when the index type is empty. -/
theorem pi_norm_rpow_le_sum (x : ι → ℝ) {q : ℝ} (hq : 0 < q) :
    ‖x‖ ^ q ≤ ∑ i, ‖x i‖ ^ q := by
  let total : ℝ := ∑ i, ‖x i‖ ^ q
  have htotal : 0 ≤ total := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hn : ‖x‖ ≤ total ^ q⁻¹ := by
    refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg htotal _)).2 fun i ↦ ?_
    apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) htotal hq).2
    exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg (x j)) q)
      (Finset.mem_univ i)
  exact (Real.rpow_le_rpow (norm_nonneg _) hn hq.le).trans_eq
    (Real.rpow_inv_rpow htotal hq.ne')

/-- Coordinate `L^q` bounds give an integrable `q`th vector moment, bounded by their sum. -/
theorem integral_pi_norm_rpow_le_sum (X : Ω → ι → ℝ) {q : ℝ} (hq : 0 < q)
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) (ENNReal.ofReal q) μ) :
    Integrable (fun ω ↦ ‖X ω‖ ^ q) μ ∧
      (∫ ω, ‖X ω‖ ^ q ∂μ) ≤ ∑ i, ∫ ω, ‖X ω i‖ ^ q ∂μ := by
  have hqzero : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hmeasure : MemLp X (ENNReal.ofReal q) μ := MemLp.of_eval hX
  have hvec : Integrable (fun ω ↦ ‖X ω‖ ^ q) μ := by
    simpa only [ENNReal.toReal_ofReal hq.le] using
      hmeasure.integrable_norm_rpow hqzero ENNReal.ofReal_ne_top
  have hcoord (i : ι) : Integrable (fun ω ↦ ‖X ω i‖ ^ q) μ := by
    simpa only [ENNReal.toReal_ofReal hq.le] using
      (hX i).integrable_norm_rpow hqzero ENNReal.ofReal_ne_top
  have hsum : Integrable (fun ω ↦ ∑ i, ‖X ω i‖ ^ q) μ :=
    integrable_finsetSum _ (fun i _ ↦ hcoord i)
  refine ⟨hvec, ?_⟩
  calc
    _ ≤ ∫ ω, ∑ i, ‖X ω i‖ ^ q ∂μ :=
      integral_mono hvec hsum (fun ω ↦ pi_norm_rpow_le_sum (X ω) hq)
    _ = _ := integral_finsetSum _ (fun i _ ↦ hcoord i)

end C173.Brownian
