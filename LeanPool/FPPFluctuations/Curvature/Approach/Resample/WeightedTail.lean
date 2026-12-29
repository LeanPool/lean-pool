/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Uniform tails for the maximum over dyadic radii with a mismatch weight (pl:4165–4166). -/

public section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology

namespace FPPCurvature

/-- A shell has a dyadic length in units of a layer. -/
theorem resample_shell_length_dyadic {K : ℕ} {I : ℤ × ℤ} (hI : I ∈ shellIntervals K) :
    ∃ m : ℕ, (I.2 : ℝ) - I.1 = (2 : ℝ) ^ m := by
  simp only [shellIntervals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image] at hI
  rcases hI with ((rfl | rfl) | ⟨m, _, rfl⟩) | ⟨m, _, rfl⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨m, by push_cast; rw [pow_succ]; ring⟩
  · exact ⟨m, by push_cast; rw [pow_succ]; ring⟩

private theorem resample_chiRatio_dyadic {L : ℝ} (hL : 0 < L) (m j : ℕ) :
    chiRatio ((2 : ℝ) ^ m * L) ((2 : ℝ) ^ j * L) = (2 : ℝ) ^ (m - j + (j - m)) := by
  unfold chiRatio
  rw [mul_div_mul_right _ _ hL.ne', mul_div_mul_right _ _ hL.ne']
  rcases le_total m j with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, max_eq_right]
    · rw [div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel h]
    · exact (div_le_one_of_le₀ (pow_le_pow_right₀ (by norm_num) h) (by positivity)).trans
        ((one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) h))
  · rw [Nat.sub_eq_zero_of_le h, add_zero, max_eq_left]
    · rw [div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel h]
    · exact (div_le_one_of_le₀ (pow_le_pow_right₀ (by norm_num) h) (by positivity)).trans
        ((one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) h))

private theorem resample_geometric_shift_sum (R : Finset ℕ) (m : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (hq' : q < 1) :
    ∑ j ∈ R, q ^ (m - j + (j - m)) ≤ 2 * (1 - q)⁻¹ := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not R (· ≤ m)]
  have hs : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one hq hq'
  have h₁ : ∑ j ∈ R.filter (· ≤ m), q ^ (m - j + (j - m)) ≤ (1 - q)⁻¹ := by
    have he : ∑ j ∈ R.filter (· ≤ m), q ^ (m - j + (j - m)) =
        ∑ j ∈ (R.filter (· ≤ m)).image (m - ·), q ^ j := by
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl fun j hj => by
          rw [Nat.sub_eq_zero_of_le (Finset.mem_filter.mp hj).2, add_zero]
      · intro j hj l hl he
        have hj' := (Finset.mem_filter.mp hj).2
        have hl' := (Finset.mem_filter.mp hl).2
        dsimp only at he
        omega
    rw [he, ← tsum_geometric_of_lt_one hq hq']
    exact hs.sum_le_tsum _ (fun n _ => pow_nonneg hq n)
  have h₂ : ∑ j ∈ R.filter (fun j => ¬ j ≤ m), q ^ (m - j + (j - m)) ≤ (1 - q)⁻¹ := by
    have he : ∑ j ∈ R.filter (fun j => ¬ j ≤ m), q ^ (m - j + (j - m)) =
        ∑ j ∈ (R.filter (fun j => ¬ j ≤ m)).image (· - m), q ^ j := by
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl fun j hj => by
          rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2)),
            zero_add]
      · intro j hj l hl he
        have hj' := (Finset.mem_filter.mp hj).2
        have hl' := (Finset.mem_filter.mp hl).2
        dsimp only at he
        omega
    rw [he, ← tsum_geometric_of_lt_one hq hq']
    exact hs.sum_le_tsum _ (fun n _ => pow_nonneg hq n)
  linarith only [h₁, h₂]

/-- The factor `χ(h, r)^{-a}` makes the tails summable over all dyadic radii, even without
independence between the variables at different radii. -/
theorem resample_weighted_max_tail {Ω : Type*} [MeasurableSpace Ω]
    (C c κ a : ℝ) (hC : 0 < C) (hc : 0 < c) (hκ : 0 < κ) (ha : 0 < a) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (P : Measure Ω) [IsProbabilityMeasure P] (L : ℝ) (_hL : 0 < L) (m : ℕ)
        (R : Finset ℕ) (X : ℕ → Ω → ℝ≥0∞),
        (∀ j ∈ R, ∀ s : ℝ, 0 ≤ s →
          P {ω | ENNReal.ofReal s < X j ω} ≤ ENNReal.ofReal (C * Real.exp (-c * s ^ κ))) →
        ∀ s : ℝ, 0 ≤ s →
          P {ω | ENNReal.ofReal s < R.sup (fun j => X j ω *
            ENNReal.ofReal (chiRatio ((2 : ℝ) ^ m * L) ((2 : ℝ) ^ j * L) ^ (-a)))} ≤
            ENNReal.ofReal (C' * Real.exp (-(c / 2) * s ^ κ)) := by
  let b := a * κ * Real.log 2
  let q := Real.exp (-(c / 2) * b)
  have hb : 0 < b := mul_pos (mul_pos ha hκ) (Real.log_pos (by norm_num))
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith only [hc]) hb)
  let C' := max (2 * C * (1 - q)⁻¹) (Real.exp (c / 2))
  refine ⟨C', (Real.exp_pos _).trans_le (le_max_right _ _), ?_⟩
  intro P _ L hL m R X hX s hs
  by_cases hs' : s < 1
  · refine prob_le_one.trans ?_
    have hpow : s ^ κ ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hs hs'.le hκ.le
    have hexp : 0 ≤ c / 2 + -(c / 2) * s ^ κ := by
      nlinarith only [mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ c / 2)]
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    calc
      1 ≤ Real.exp (c / 2 + -(c / 2) * s ^ κ) := Real.one_le_exp_iff.mpr hexp
      _ = Real.exp (c / 2) * Real.exp (-(c / 2) * s ^ κ) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hs1 : 1 ≤ s := le_of_not_gt hs'
  let d (j : ℕ) := m - j + (j - m)
  let u (j : ℕ) := ((2 : ℝ) ^ d j) ^ a
  have hu (j : ℕ) : 0 < u j := by dsimp [u]; positivity
  have he (j : ℕ) :
      chiRatio ((2 : ℝ) ^ m * L) ((2 : ℝ) ^ j * L) ^ (-a) = (u j)⁻¹ := by
    rw [resample_chiRatio_dyadic hL, Real.rpow_neg (by positivity)]
  have huκ (j : ℕ) : (u j) ^ κ = Real.exp (b * d j) := by
    dsimp only [u]
    rw [← Real.rpow_mul (by positivity), Real.rpow_def_of_pos (by positivity), Real.log_pow]
    dsimp [b]
    ring_nf
  have hgeom (j : ℕ) : Real.exp (-c * (s * u j) ^ κ) ≤
      Real.exp (-(c / 2) * s ^ κ) * q ^ d j := by
    have hsκ : 1 ≤ s ^ κ := Real.one_le_rpow hs1 hκ.le
    have hd : 0 ≤ b * d j := by positivity
    have hd₁ : b * d j ≤ (u j) ^ κ := by rw [huκ]; linarith only [Real.add_one_le_exp (b * d j)]
    have hd₂ : 1 ≤ (u j) ^ κ := by rw [huκ]; exact Real.one_le_exp_iff.mpr hd
    dsimp only [q]
    rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.mul_rpow hs (hu j).le]
    apply Real.exp_le_exp.mpr
    have hh₁ := mul_le_mul_of_nonneg_left hd₂ (by positivity : 0 ≤ (c / 2) * s ^ κ)
    have hh₂ := mul_le_mul_of_nonneg_right hsκ (by positivity : 0 ≤ (c / 2) * (u j) ^ κ)
    have hh₃ := mul_le_mul_of_nonneg_left hd₁ (by positivity : 0 ≤ c / 2)
    linarith only [hh₁, hh₂, hh₃]
  have hcover : {ω | ENNReal.ofReal s < R.sup (fun j => X j ω *
      ENNReal.ofReal (chiRatio ((2 : ℝ) ^ m * L) ((2 : ℝ) ^ j * L) ^ (-a)))} ⊆
      ⋃ j ∈ R, {ω | ENNReal.ofReal (s * u j) < X j ω} := by
    intro ω hω
    change ENNReal.ofReal s < _ at hω
    obtain ⟨j, hj, hjω⟩ := Finset.lt_sup_iff.mp hω
    rw [he, ENNReal.ofReal_inv_of_pos (hu j)] at hjω
    refine mem_iUnion₂.mpr ⟨j, hj, ?_⟩
    change ENNReal.ofReal (s * u j) < X j ω
    rw [ENNReal.ofReal_mul hs]
    rw [← div_eq_mul_inv] at hjω
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr (hu j))))
      (Or.inl ENNReal.ofReal_ne_top)).mp hjω
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le R _).trans ?_)
  calc
    _ ≤ ∑ j ∈ R, ENNReal.ofReal ((C * Real.exp (-(c / 2) * s ^ κ)) * q ^ d j) := by
      refine Finset.sum_le_sum fun j hj => (hX j hj _ (mul_nonneg hs (hu j).le)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hgeom j) hC.le
    _ = ENNReal.ofReal ((C * Real.exp (-(c / 2) * s ^ κ)) * ∑ j ∈ R, q ^ d j) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      exact fun _ _ => by positivity
    _ ≤ _ := by
      have hh := resample_geometric_shift_sum R m q hq.le hq'
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (C * Real.exp (-(c / 2) * s ^ κ)) * (2 * (1 - q)⁻¹) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
        _ = 2 * C * (1 - q)⁻¹ * Real.exp (-(c / 2) * s ^ κ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- A variable with a stretched-exponential tail is finite almost surely. -/
theorem resample_ae_ne_top_of_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {C c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (W : Ω → ℝ≥0∞)
    (htail : ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < W ω} ≤
      ENNReal.ofReal (C * Real.exp (-c * s ^ κ))) : ∀ᵐ ω ∂P, W ω ≠ ⊤ := by
  simp only [ae_iff, not_ne_iff]
  have hdecay : Tendsto (fun s : ℝ => C * Real.exp (-c * s ^ κ)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp ((tendsto_rpow_atTop hκ).const_mul_atTop_of_neg
    (neg_neg_of_pos hc))
    simpa only [mul_zero, Function.comp_apply] using h.const_mul C
  have hlim := ENNReal.tendsto_ofReal hdecay
  rw [ENNReal.ofReal_zero] at hlim
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  have hsubset : {ω | W ω = ⊤} ⊆ {ω | ENNReal.ofReal s < W ω} := by
    intro ω hω
    change ENNReal.ofReal s < W ω
    rw [hω]
    exact ENNReal.ofReal_lt_top
  exact (measure_mono hsubset).trans (htail s hs)

end FPPCurvature
