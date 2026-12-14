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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Helpers for `priceDifference_small`: constants

* `measure_Iic_pos`: a level above the essential infimum has positive lower-tail mass.
* `sqrt_bound`: the Cauchy--Schwarz term is `O(√s)` once `n ≥ 1/s`.
* `exists_exp_small`: `n² e^{-c n} → 0`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.PriceDifferenceSmallAux

/-- A level above the essential infimum has positive lower-tail mass. -/
theorem measure_Iic_pos (F : Measure ℝ≥0) [IsProbabilityMeasure F] {ℓ : ℝ≥0}
    (h : AhlbergHoffman.Strict.weightEssInf F < ℓ) : 0 < F (Set.Iic ℓ) := by
  by_contra hz
  have hz' : F (Set.Iic ℓ) = 0 := by simpa using hz
  have hS : BddAbove {a : ℝ≥0 | F (Set.Iio a) = 0} := by
    by_contra hb
    rw [not_bddAbove_iff] at hb
    have hall : ∀ k : ℕ, F (Set.Iio (k : ℝ≥0)) = 0 := by
      intro k
      obtain ⟨y, hy, hky⟩ := hb (k : ℝ≥0)
      exact measure_mono_null (Set.Iio_subset_Iio hky.le) hy
    have hcover : (Set.univ : Set ℝ≥0) ⊆ ⋃ k : ℕ, Set.Iio (k : ℝ≥0) := by
      intro x _
      obtain ⟨k, hk⟩ := exists_nat_gt x
      exact Set.mem_iUnion.mpr ⟨k, hk⟩
    have : F Set.univ = 0 := measure_mono_null hcover (measure_iUnion_null hall)
    simp at this
  have hmem : ℓ ∈ {a : ℝ≥0 | F (Set.Iio a) = 0} := measure_mono_null Set.Iio_subset_Iic_self hz'
  exact absurd (le_csSup hS hmem) (not_le.mpr h)

theorem sqrt_bound {B Δ θ c₀ K₁ C₀ s n Vc : ℝ} (hB : 0 < B) (hΔ : 0 < Δ) (hθ : 0 < θ) (hc₀ : 0 < c₀)
    (hK₁ : 0 ≤ K₁) (hC₀ : 0 ≤ C₀) (hs : 0 < s) (hn0 : 0 < n) (hn : 1 ≤ s * n)
    (hV : Vc ≤ C₀ * (s * n ^ 2 + n)) :
    B * Real.sqrt (2 * Vc * K₁) / (θ * c₀ * n * Δ) ≤
      (2 * B / (θ * c₀ * Δ)) * Real.sqrt (C₀ * K₁ + 1) * Real.sqrt s := by
  have h1 : n ≤ s * n ^ 2 := by nlinarith
  have h2 : 2 * Vc * K₁ ≤ (2 * n * Real.sqrt s * Real.sqrt (C₀ * K₁ + 1)) ^ 2 := by
    have e : (2 * n * Real.sqrt s * Real.sqrt (C₀ * K₁ + 1)) ^ 2 = 4 * n ^ 2 * s * (C₀ * K₁ + 1) :=
      by
      have e1 := Real.sq_sqrt hs.le
      have e2 := Real.sq_sqrt (by positivity : 0 ≤ C₀ * K₁ + 1)
      calc (2 * n * Real.sqrt s * Real.sqrt (C₀ * K₁ + 1)) ^ 2
          = 4 * n ^ 2 * (Real.sqrt s) ^ 2 * (Real.sqrt (C₀ * K₁ + 1)) ^ 2 := by ring
        _ = _ := by rw [e1, e2]
    rw [e]
    have h3 : Vc ≤ 2 * C₀ * (s * n ^ 2) := by nlinarith [mul_nonneg hC₀ (by linarith : 0 ≤
      s * n ^ 2 - n)]
    have h4 : 2 * Vc * K₁ ≤ 4 * C₀ * K₁ * (s * n ^ 2) := by nlinarith
    nlinarith [mul_nonneg hs.le (sq_nonneg n)]
  have h5 : Real.sqrt (2 * Vc * K₁) ≤ 2 * n * Real.sqrt s * Real.sqrt (C₀ * K₁ + 1) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, h2⟩
  rw [div_le_iff₀ (by positivity)]
  calc B * Real.sqrt (2 * Vc * K₁) ≤ B * (2 * n * Real.sqrt s * Real.sqrt (C₀ * K₁ + 1)) :=
        mul_le_mul_of_nonneg_left h5 hB.le
    _ = (2 * B / (θ * c₀ * Δ)) * Real.sqrt (C₀ * K₁ + 1) * Real.sqrt s * (θ * c₀ * n * Δ) := by
        field_simp

/-- `C n² e^{-c n}` is eventually at most `1/8`. -/
theorem exists_exp_small {c C : ℝ} (hc : 0 < c) (_hC : 0 ≤ C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * (n : ℝ) ^ 2 * Real.exp (-c * n) ≤ 1 / 8 := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have h2 := h1.const_mul (C / c ^ 2)
  rw [mul_zero] at h2
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h2) (1 / 8) (by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  rw [Real.dist_eq, sub_zero] at this
  have e : C / c ^ 2 * ((c * (n : ℝ)) ^ 2 * Real.exp (-(c * n))) = C * (n : ℝ) ^ 2 * Real.exp (-c *
    n) := by
    field_simp
  simp only [Function.comp, e] at this
  exact (le_abs_self _).trans this.le


theorem term1_bound {c' c₀ C' C₀ s n Vc : ℝ} {m : ℕ} (hc' : 0 < c') (hC' : 0 ≤ C') (hC₀ : 0 ≤
  C₀) (hs : 0 < s)
    (hn : 0 < n) (hsn : 1 ≤ s * n) (hV : Vc ≤ C₀ * (s * n ^ 2 + n)) (hm : c₀ * n ≤ (m : ℝ))
    (h : 2 * C' * C₀ * s * n ^ 2 * Real.exp (-(c' * c₀) * n) ≤ 1 / 8) :
    C' * Vc * Real.exp (-c' * m) ≤ 1 / 8 := by
  have h1 : Vc ≤ 2 * C₀ * (s * n ^ 2) := by
    have : n ≤ s * n ^ 2 := by nlinarith
    nlinarith [mul_nonneg hC₀ (sub_nonneg.mpr this)]
  have h2 : Real.exp (-c' * m) ≤ Real.exp (-(c' * c₀) * n) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_le_mul_of_nonneg_left hm hc'.le]
  calc C' * Vc * Real.exp (-c' * m) ≤ C' * (2 * C₀ * (s * n ^ 2)) * Real.exp (-(c' * c₀) * n) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hC') h2 (Real.exp_pos _).le (by positivity)
    _ = 2 * C' * C₀ * s * n ^ 2 * Real.exp (-(c' * c₀) * n) := by ring
    _ ≤ 1 / 8 := h

theorem ofReal_add_le_quarter {x y : ℝ} (hx : x ≤ 1 / 8) (hy : y ≤ 1 / 8) :
    ENNReal.ofReal x + ENNReal.ofReal y ≤ (1 / 4 : ℝ≥0∞) := by
  calc ENNReal.ofReal x + ENNReal.ofReal y ≤ ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) :=
        add_le_add (ENNReal.ofReal_le_ofReal hx) (ENNReal.ofReal_le_ofReal hy)
    _ = (1 / 4 : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
        simp

theorem sqrt_term_le {M s : ℝ} (hM : 0 < M) (hs : 0 < s) (h : s < (1 / (8 * M)) ^ 2) : M *
  Real.sqrt s ≤ 1 / 8 := by
  have h2 : Real.sqrt s < 1 / (8 * M) := by
    calc Real.sqrt s < Real.sqrt ((1 / (8 * M)) ^ 2) := Real.sqrt_lt_sqrt hs.le h
      _ = 1 / (8 * M) := Real.sqrt_sq (by positivity)
  calc M * Real.sqrt s ≤ M * (1 / (8 * M)) := mul_le_mul_of_nonneg_left h2.le hM.le
    _ = 1 / 8 := by field_simp

end AhlbergHoffman.Strict.Improvement.PriceDifferenceSmallAux
