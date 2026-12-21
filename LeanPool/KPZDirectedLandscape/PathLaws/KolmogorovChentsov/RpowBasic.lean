/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Elementary powers in `ℝ≥0∞` for Kolmogorov–Chentsov chaining

Finite supremum and sum bounds, and real-to-extended-real conversions for `thm:KC`.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory
open scoped ENNReal

/-- A finite supremum raised to a positive power is at most the sum of the powers (`thm:KC`). -/
theorem iSup_finset_rpow_le_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ≥0∞) {ν : ℝ}
    (hν : 0 < ν) : (⨆ i ∈ s, g i) ^ ν ≤ ∑ i ∈ s, g i ^ ν := by
  have h := (ENNReal.orderIsoRpow ν hν).map_iSup₂ (fun i (_ : i ∈ s) => g i)
  simp only [ENNReal.orderIsoRpow_apply] at h
  rw [h]
  exact iSup₂_le fun i hi => Finset.single_le_sum (f := fun j => g j ^ ν) (fun j _ => zero_le) hi

/-- The moment of a finite supremum is at most the sum of the moments (`thm:KC`). -/
theorem lintegral_iSup_finset_rpow_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ≥0∞} (hg : ∀ i ∈ s, AEMeasurable (g i) μ) {ν : ℝ}
    (hν : 0 < ν) :
    ∫⁻ ω, (⨆ i ∈ s, g i ω) ^ ν ∂μ ≤ ∑ i ∈ s, ∫⁻ ω, g i ω ^ ν ∂μ := by
  calc
    _ ≤ ∫⁻ ω, ∑ i ∈ s, g i ω ^ ν ∂μ :=
      lintegral_mono fun ω => iSup_finset_rpow_le_sum s (fun i => g i ω) hν
    _ = _ := lintegral_finsetSum' s fun i hi => (hg i hi).pow_const ν

/-- Subadditivity of `x ↦ x ^ ν` for `0 < ν ≤ 1` in the small-moment case of `thm:KC`. -/
theorem rpow_finsetSum_le_sum_rpow {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) {ν : ℝ}
    (h0 : 0 < ν) (h1 : ν ≤ 1) : (∑ i ∈ s, a i) ^ ν ≤ ∑ i ∈ s, a i ^ ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos h0]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ENNReal.rpow_add_le_add_rpow _ _ h0.le h1).trans (add_le_add (le_refl _) ih)

/-- Convert the distance moment in `thm:KC` to an extended-distance power. -/
theorem ofReal_dist_rpow {S : Type*} [PseudoMetricSpace S] (x y : S) {ν : ℝ} (hν : 0 ≤ ν) :
    ENNReal.ofReal (dist x y ^ ν) = edist x y ^ ν := by
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hν]

/-- Convert the ratio integrand in `kolm-c-4` to an extended-real power. -/
theorem ofReal_abs_div_rpow {a b ν : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hν : 0 ≤ ν) :
    ENNReal.ofReal (|a / b| ^ ν) = (ENNReal.ofReal a / ENNReal.ofReal b) ^ ν := by
  rw [abs_of_nonneg (div_nonneg ha hb.le), ← ENNReal.ofReal_rpow_of_nonneg (div_nonneg ha hb.le) hν,
    ENNReal.ofReal_div_of_pos hb]

/-- Convert the powered metric ratio used in `thm:KC` to extended-real powers. -/
theorem ofReal_rpow_div_rpow {a b ν p : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hν : 0 ≤ ν) :
    ENNReal.ofReal (a ^ ν / b ^ p) = ENNReal.ofReal a ^ ν / ENNReal.ofReal b ^ p := by
  rw [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hb p),
    ← ENNReal.ofReal_rpow_of_nonneg ha hν, ← ENNReal.ofReal_rpow_of_pos hb]

end PathLaws

end
