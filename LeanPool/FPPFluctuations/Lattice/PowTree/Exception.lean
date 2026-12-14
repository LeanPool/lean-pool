/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Lattice.PowTree.Maximum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The cost of exceptional events, using a truncation of the deterministic-path tail. -/

public section

namespace FPPLattice

open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem powTree_integral_indicator_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Y : Ω → ℝ}, Integrable Y P → ∀ {b d a : ℝ}, 0 < b → 1 ≤ d →
      0 ≤ a →
      (∀ x : ℝ, 1 ≤ x → P {ω | a + b * x ^ 2 < Y ω} ≤ ENNReal.ofReal (Real.exp (-x))) →
      ∀ {A : Set Ω}, MeasurableSet A →
        (∫ ω, A.indicator Y ω ∂P) ≤ (a + 2 * b * d ^ 2) * P.real A +
          2 * b * Real.exp (-d) * K := by
  obtain ⟨K, hK, hovershoot⟩ := powTree_integral_overshoot_le P
  refine ⟨K, hK, ?_⟩
  intro Y hY b d a hb hd _ha htail A hA
  let U := fun ω => max (Y ω - a - 2 * b * d ^ 2) 0
  let R := a + 2 * b * d ^ 2
  have hY' : Integrable (fun ω => Y ω - a) P := hY.sub (integrable_const _)
  have hU : Integrable U P := (hY'.sub (integrable_const _)).sup (integrable_const 0)
  have hbound := hovershoot hY' hb hd (by
    intro x hx
    simpa only [lt_sub_iff_add_lt, add_comm] using htail x hx)
  have hconst : Integrable (A.indicator (fun _ : Ω => R)) P := (integrable_const _).indicator hA
  calc
    _ ≤ ∫ ω, A.indicator (fun _ => R) ω + U ω ∂P := by
      apply integral_mono (hY.indicator hA) (hconst.add hU)
      intro ω
      change A.indicator Y ω ≤ A.indicator (fun _ => R) ω + U ω
      by_cases hw : ω ∈ A
      · rw [indicator_of_mem hw, indicator_of_mem hw]
        have h := le_max_left (Y ω - a - 2 * b * d ^ 2) 0
        change Y ω ≤ R + U ω
        dsimp only [R, U]
        linarith only [h]
      · rw [indicator_of_notMem hw, indicator_of_notMem hw, zero_add]
        exact le_max_right _ _
    _ = R * P.real A + ∫ ω, U ω ∂P := by
      rw [integral_add hconst hU, integral_indicator_const R hA]
      ring
    _ ≤ _ := add_le_add_right hbound _

/-- The exponentially small overshoot after the threshold proportional to `n` is bounded by
any fixed inverse power of `n`. -/
theorem powTree_eventually_exp_neg_sqrt_le (q : ℝ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-Real.sqrt n) ≤ (n : ℝ) ^ (-q) := by
  have hlim : Tendsto (fun n : ℕ => Real.log n / Real.sqrt n) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
  have hsmall := hlim.eventually (gt_mem_nhds (show 0 < 1 / (|q| + 1) by positivity))
  filter_upwards [hsmall, eventually_ge_atTop 1] with n hn hn₀
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn₀
  have hn' := zero_lt_one.trans_le hn₁
  rw [Real.rpow_def_of_pos hn', Real.exp_le_exp]
  have h : Real.log n / Real.sqrt n < 1 / (|q| + 1) := hn
  have h₁ := (div_lt_div_iff₀ (Real.sqrt_pos.mpr hn') (by positivity)).mp h
  have h₂ := mul_le_mul_of_nonneg_right (show q ≤ |q| + 1 by linarith [le_abs_self q])
    (Real.log_nonneg hn₁)
  linarith only [h₁, h₂]

end FPPLattice
