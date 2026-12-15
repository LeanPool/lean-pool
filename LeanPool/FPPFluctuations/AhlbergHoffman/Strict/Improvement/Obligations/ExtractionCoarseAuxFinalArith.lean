/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Helpers for `extraction_coarse`: the arithmetic of the error sequence

`bad_arith` bounds the removed-set error of `stage2` (`hEps1`) by an explicit sequence times `Nn`,
when `n² ≤ Nn`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux

theorem bad_arith (Crem cs Ck Cf Cm cc τ n N : ℝ) (hCrem : 0 ≤ Crem) (hcs : 0 < cs) (hCk : 0 ≤ Ck)
    (hCf : 0 ≤ Cf) (hCm : 0 ≤ Cm) (hcc : 0 ≤ cc) (hτ : 0 ≤ τ) (hn : 1 ≤ n) (hN : n ^ 2 ≤ N) :
    Crem * (((N / n + 2 * (Cf * n)) + n ^ (9 / 10 : ℝ) * (Cm * N) +
        (cs + Ck) * n * ((cc * n ^ 2) * (τ * N / n ^ 3))) / (cs * n)) ≤
      (Crem * ((1 + 2 * Cf) / (cs * n ^ 2) + Cm / cs * n ^ (-(1 / 10 : ℝ)) +
        (cs + Ck) * cc * τ / (cs * n))) * N := by
  have hn0 : 0 < n := by linarith
  have h9 : n ^ (9 / 10 : ℝ) = n * n ^ (-(1 / 10 : ℝ)) := by
    have := Real.rpow_add hn0 1 (-(1 / 10 : ℝ))
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  have hp : 0 ≤ n ^ (-(1 / 10 : ℝ)) := (Real.rpow_pos_of_pos hn0 _).le
  have hN0 : 0 ≤ N := le_trans (by positivity) hN
  have hnN : n ≤ N / n := by rw [le_div_iff₀ hn0]; nlinarith
  have key : ((N / n + 2 * (Cf * n)) + n ^ (9 / 10 : ℝ) * (Cm * N) +
        (cs + Ck) * n * ((cc * n ^ 2) * (τ * N / n ^ 3))) / (cs * n) ≤
      ((1 + 2 * Cf) / (cs * n ^ 2) + Cm / cs * n ^ (-(1 / 10 : ℝ)) +
        (cs + Ck) * cc * τ / (cs * n)) * N := by
    rw [h9, div_le_iff₀ (by positivity)]
    have e3 : (cs + Ck) * n * ((cc * n ^ 2) * (τ * N / n ^ 3)) = (cs + Ck) * cc * τ * N := by
      field_simp
    have e1 : ((1 + 2 * Cf) / (cs * n ^ 2) + Cm / cs * n ^ (-(1 / 10 : ℝ)) +
          (cs + Ck) * cc * τ / (cs * n)) * N * (cs * n) =
        (1 + 2 * Cf) * (N / n) + Cm * (n * n ^ (-(1 / 10 : ℝ))) * N + (cs + Ck) * cc * τ * N := by
      field_simp
    rw [e3, e1]
    have : 2 * (Cf * n) ≤ 2 * Cf * (N / n) := by nlinarith
    nlinarith [this]
  calc _ ≤ Crem * (((1 + 2 * Cf) / (cs * n ^ 2) + Cm / cs * n ^ (-(1 / 10 : ℝ)) +
        (cs + Ck) * cc * τ / (cs * n)) * N) := mul_le_mul_of_nonneg_left key hCrem
    _ = _ := by ring

/-- The retained-cost error of `stage2` (`hEps2`) is at most an explicit sequence times `Nn`. -/
theorem cost_arith (cs Ck Cf cc τ lam m₀ D n N : ℝ) (hcs : 0 < cs) (hCk : 0 ≤ Ck)
    (hCf : 0 ≤ Cf) (hcc : 0 ≤ cc) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) (hm₀ : 0 ≤ m₀) (hD : 0 ≤ D)
    (hn : 1 ≤ n) (hN : n ^ 2 ≤ N) :
    ((N / n + 2 * (Cf * n)) + (cs + Ck) * n * ((cc * n ^ 2) * (τ * N / n ^ 3)) + 2 * lam * n +
        2 * m₀ * (D * N)) ≤
      ((1 + 2 * Cf + 2 * lam) / n + (cs + Ck) * cc * τ + 2 * m₀ * D) * N := by
  have hn0 : 0 < n := by linarith
  have hN0 : 0 ≤ N := le_trans (by positivity) hN
  have hnN : n ≤ N / n := by rw [le_div_iff₀ hn0]; nlinarith
  have e3 : (cs + Ck) * n * ((cc * n ^ 2) * (τ * N / n ^ 3)) = (cs + Ck) * cc * τ * N := by
    field_simp
  have e1 : ((1 + 2 * Cf + 2 * lam) / n + (cs + Ck) * cc * τ + 2 * m₀ * D) * N =
      (1 + 2 * Cf + 2 * lam) * (N / n) + (cs + Ck) * cc * τ * N + 2 * m₀ * (D * N) := by
    field_simp
  rw [e3, e1]
  have h1 : 2 * (Cf * n) ≤ 2 * Cf * (N / n) := by nlinarith
  have h2 : 2 * lam * n ≤ 2 * lam * (N / n) := by nlinarith
  nlinarith [h1, h2]

theorem tendsto_pnat_real : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop

/-- The explicit error sequence of the retained geometry and cost tends to zero. -/
theorem eps_tendsto (Crem cs Ck Cf Cm cc lam m₀ : ℝ) (τ D : ℕ+ → ℝ)
    (hcs : 0 < cs) (hτ : Tendsto τ atTop (𝓝 0)) (hD : Tendsto D atTop (𝓝 0)) :
    Tendsto (fun n : ℕ+ =>
      Crem * ((1 + 2 * Cf) / (cs * (n : ℝ) ^ 2) + Cm / cs * (n : ℝ) ^ (-(1 / 10 : ℝ)) +
        (cs + Ck) * cc * τ n / (cs * (n : ℝ))) +
      ((1 + 2 * Cf + 2 * lam) / (n : ℝ) + (cs + Ck) * cc * τ n + 2 * m₀ * D n)) atTop (𝓝 0) := by
  have hn := tendsto_pnat_real
  have h1 : Tendsto (fun n : ℕ+ => ((n : ℝ))⁻¹) atTop (𝓝 0) := hn.inv_tendsto_atTop
  have h2 : Tendsto (fun n : ℕ+ => ((n : ℝ)) ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 10)).comp hn
  have h3 : Tendsto (fun n : ℕ+ => ((n : ℝ)) ^ 2) atTop atTop := (tendsto_pow_atTop (by
    norm_num)).comp hn
  have h4 : Tendsto (fun n : ℕ+ => (((n : ℝ)) ^ 2)⁻¹) atTop (𝓝 0) := h3.inv_tendsto_atTop
  have key : Tendsto (fun n : ℕ+ =>
      Crem * ((1 + 2 * Cf) / cs * (((n : ℝ)) ^ 2)⁻¹ + Cm / cs * (n : ℝ) ^ (-(1 / 10 : ℝ)) +
        (cs + Ck) * cc / cs * (τ n * ((n : ℝ))⁻¹)) +
      ((1 + 2 * Cf + 2 * lam) * ((n : ℝ))⁻¹ + (cs + Ck) * cc * τ n + 2 * m₀ * D n)) atTop
      (𝓝 (Crem * ((1 + 2 * Cf) / cs * 0 + Cm / cs * 0 + (cs + Ck) * cc / cs * (0 * 0)) +
        ((1 + 2 * Cf + 2 * lam) * 0 + (cs + Ck) * cc * 0 + 2 * m₀ * 0))) := by
    refine Tendsto.add (Tendsto.const_mul _ (Tendsto.add (Tendsto.add (Tendsto.const_mul _ h4)
      (Tendsto.const_mul _ h2)) (Tendsto.const_mul _ (hτ.mul h1)))) (Tendsto.add (Tendsto.add
      (Tendsto.const_mul _ h1) (Tendsto.const_mul _ hτ)) (Tendsto.const_mul _ hD))
  simp only [mul_zero, add_zero] at key
  refine key.congr (fun n => ?_)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hcs0 : cs ≠ 0 := hcs.ne'
  field_simp

end AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux
