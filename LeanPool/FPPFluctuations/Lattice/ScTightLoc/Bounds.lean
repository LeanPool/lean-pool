/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Probability budgets for a finite collection of countable families of bad events. -/

public section

namespace FPPLattice

open MeasureTheory Filter Set Asymptotics
open scoped ENNReal BigOperators Topology

theorem sc_tight_loc_measure_finset_iUnion {Ω ι κ : Type*} [MeasurableSpace Ω] [Countable κ]
    (P : Measure Ω) (I : Finset ι) (E : ι → κ → Set Ω) (g : κ → ℝ)
    (hg : ∀ k, 0 ≤ g k) (hs : Summable g)
    (hE : ∀ i ∈ I, ∀ k, P (E i k) ≤ ENNReal.ofReal (g k)) :
    P (⋃ i ∈ I, ⋃ k, E i k) ≤ ENNReal.ofReal (I.card * ∑' k, g k) := by
  refine (measure_biUnion_finset_le I _).trans ?_
  have hi (i : ι) (hi : i ∈ I) : P (⋃ k, E i k) ≤ ENNReal.ofReal (∑' k, g k) := by
    refine (measure_iUnion_le _).trans ((tsum_le_tsum (hE i hi)).trans_eq ?_)
    exact (ENNReal.ofReal_tsum_of_nonneg hg hs).symm
  calc
    _ ≤ ∑ _i ∈ I, ENNReal.ofReal (∑' k, g k) := Finset.sum_le_sum hi
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]

theorem sc_tight_loc_summable_int_inv_sq :
    Summable (fun k : ℤ => 1 / |(k : ℝ)| ^ (2 : ℝ)) := by
  simpa only [add_zero] using (Real.summable_one_div_int_add_rpow 0 2).2 (by norm_num)

theorem sc_tight_loc_exp_rpow_small (η : ℝ) (hη : 0 < η) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ s : ℝ, T ≤ s →
      Real.exp (-(s ^ (1 / 8 : ℝ))) ≤ η * (1 / s ^ (2 : ℝ)) := by
  have he := (isLittleO_exp_neg_mul_rpow_atTop (show (0 : ℝ) < 1 from one_pos) (-16)).bound hη
  obtain ⟨T, hT⟩ := eventually_atTop.1 he
  have htend : Tendsto (fun s : ℝ => s ^ (1 / 8 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨U, hU⟩ := eventually_atTop.1 (htend.eventually_ge_atTop T)
  refine ⟨max 1 U, le_max_left _ _, fun s hs => ?_⟩
  have hs₀ : 0 ≤ s := zero_le_one.trans ((le_max_left 1 U).trans hs)
  have h := hT _ (hU s ((le_max_right 1 U).trans hs))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), neg_one_mul,
    abs_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hs₀ _) _), ← Real.rpow_mul hs₀,
    show (1 / 8 : ℝ) * -16 = -2 by norm_num, Real.rpow_neg hs₀, ← one_div] at h
  exact h

theorem sc_tight_loc_summable_exp_int {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℤ => Real.exp (-δ * |(k : ℝ)|)) := by
  have h := Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hδ)
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · exact h.congr fun n => by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), mul_comm]
  · exact h.congr fun n => by
      rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
        mul_comm]

theorem sc_tight_loc_concentration_scale {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R r : ℝ}, 0 ≤ r → r ≤ R →
      C * (Real.sqrt (r * (δ * R)) + δ * R) ≤ α * R := by
  let d := min 1 (α / (2 * C))
  have hd : 0 < d := lt_min one_pos (div_pos hα (by positivity))
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hdα : 2 * C * d ≤ α := by
    have hh := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp (min_le_right 1 (α / (2 * C)))
    linarith only [hh, mul_comm d (2 * C)]
  refine ⟨d ^ 2, by positivity, ?_⟩
  intro R r hr hrR
  have hR := hr.trans hrR
  have hroot : Real.sqrt (r * (d ^ 2 * R)) ≤ d * R := by
    rw [← Real.sqrt_sq (mul_nonneg hd.le hR)]
    apply Real.sqrt_le_sqrt
    nlinarith only [mul_le_mul_of_nonneg_right hrR (show 0 ≤ d ^ 2 * R by positivity)]
  have hdd : d ^ 2 ≤ d := by nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hd₁)]
  calc
    _ ≤ C * (d * R + d ^ 2 * R) := by gcongr
    _ = C * (d + d ^ 2) * R := by ring
    _ ≤ α * R := by
      have hh := mul_le_mul_of_nonneg_left hdd hC.le
      exact mul_le_mul_of_nonneg_right (show C * (d + d ^ 2) ≤ α by nlinarith only [hdα, hh]) hR

end FPPLattice
