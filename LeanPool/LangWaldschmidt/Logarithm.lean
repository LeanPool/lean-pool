/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, Shenhao Xu
-/
module

public import LeanPool.LangWaldschmidt.Arithmetic
public import LeanPool.LangWaldschmidt.Remainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The logarithm and absolute gap of the rational product

Lean Pool adapted the upstream logarithmic regrouping to reuse the Taylor module’s
node-bound lemma and use narrower Mathlib imports.
-/

public noncomputable section

open Filter Topology

namespace LangWaldschmidt

/-- Positive magnitude of the leading logarithmic term after substituting `u = 60 / n`. -/
@[expose] def gapLeadingConstant : ℝ := logMultiplier * leadingLogCoefficient * 60 ^ 16

lemma gapLeadingConstant_pos : 0 < gapLeadingConstant :=
  by unfold gapLeadingConstant logMultiplier leadingLogCoefficient; positivity

private lemma log_pair (x t : ℝ) (hp : 0 < x + t) (hm : 0 < x - t) :
    Real.log (x + t) + Real.log (x - t) = Real.log (x ^ 2 - t ^ 2) := by
  rw [← Real.log_mul hp.ne' hm.ne']
  congr 1
  ring

private lemma log_normalized_pair (x t : ℝ) (hx : 0 < x) (hp : 0 < x + t) (hm : 0 < x - t) :
    Real.log (x + t) - Real.log (x - t) = Real.log ((1 + t / x) / (1 - t / x)) := by
  rw [← Real.log_div hp.ne' hm.ne']
  have heq : (x + t) / x / ((x - t) / x) = (1 + t / x) / (1 - t / x) := by
    rw [add_div, sub_div, div_self hx.ne']
  rw [← heq]
  congr 1
  field_simp

private lemma log_quadratics {x : ℝ} (hx : 120 ≤ x) :
    (∑ j : Fin 6, weights j * Real.log (x ^ 2 - 3600 * nodes j)) =
      ∑ j : Fin 6, weights j * Real.log (1 - nodes j * (60 / x) ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hx2 : (120 : ℝ) ^ 2 ≤ x ^ 2 := by gcongr
  have hf (j : Fin 6) : Real.log (x ^ 2 - 3600 * nodes j) =
      2 * Real.log x + Real.log (1 - nodes j * (60 / x) ^ 2) := by
    have hy := (nodes_bounds j).2
    have hpos : 0 < x ^ 2 - 3600 * nodes j := by linarith
    have heq : x ^ 2 - 3600 * nodes j = x ^ 2 * (1 - nodes j * (60 / x) ^ 2) := by
      field_simp [hx0.ne']
      ring
    have hne : 1 - nodes j * (60 / x) ^ 2 ≠ 0 := by
      intro h
      rw [heq, h, mul_zero] at hpos
      exact (lt_irrefl 0 hpos)
    rw [heq, Real.log_mul (pow_ne_zero _ hx0.ne') hne, Real.log_pow]
    norm_num
  simp only [hf, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_weights, zero_mul,
    zero_add]

lemma log_value {n : ℕ} (hn : 120 ≤ n) :
    Real.log (value n : ℝ) = logMultiplier * scaledLog (60 / (n : ℝ)) := by
  let x : ℝ := n
  have hx : 120 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  have h30p : 0 < x + 30 := by linarith
  have h30m : 0 < x - 30 := by linarith
  have h60p : 0 < x + 60 := by linarith
  have h60m : 0 < x - 60 := by linarith
  have hcast : (value n : ℝ) = ∏ i : Fin 8, (bases n i : ℝ) ^ exponents n i := by
    simp [value]
  rw [hcast, Real.log_prod (fun i _ ↦ zpow_ne_zero _ (by exact_mod_cast (bases_pos hn i).ne'))]
  simp only [Real.log_zpow]
  let L (t : ℝ) := Real.log ((1 + t / x) / (1 - t / x))
  have hsum : (∑ i : Fin 8, (exponents n i : ℝ) * Real.log (bases n i : ℝ)) =
      (logMultiplier / 120) * x * L 60 - (logMultiplier / 60) * x * L 30 +
        logMultiplier * (∑ j : Fin 6, weights j * Real.log (x ^ 2 - 3600 * nodes j)) := by
    have hp60 := log_pair x 60 h60p h60m
    have hp30 := log_pair x 30 h30p h30m
    have hd60 := log_normalized_pair x 60 hx0 h60p h60m
    have hd30 := log_normalized_pair x 30 hx0 h30p h30m
    have hpx : Real.log (x ^ 2) = 2 * Real.log x := by rw [Real.log_pow]; norm_num
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, bases, exponents, nodes, weights,
      Matrix.cons_val_zero, Matrix.cons_val_succ, logMultiplier, Int.cast_add, Int.cast_sub,
        Int.cast_neg,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
    have he : (n : ℝ) = x := rfl
    rw [he]
    norm_num at hp60 hp30 ⊢
    rw [← hp60, ← hp30]
    dsimp [L]
    rw [← hd60, ← hd30]
    ring
  rw [hsum, log_quadratics hx]
  change _ = logMultiplier * scaledLog (60 / x)
  unfold scaledLog oddLog
  have hhalf : (60 / x) / 2 = 30 / x := by ring
  rw [hhalf]
  unfold L
  field_simp [hx0.ne']
  ring

private def ell (n : ℕ) : ℝ := Real.log (value n : ℝ)

private lemma scaled_log_limit : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 16 *
  ell n) atTop (𝓝 (-gapLeadingConstant)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 := (tendsto_const_nhds (x := (10 * logMultiplier * 60 ^ 18))).mul (tendsto_inv_nat.pow 2)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at h0
  refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ h0
  filter_upwards [eventually_large] with n hn
  have hx : 120 ≤ (n : ℝ) := by exact_mod_cast hn
  have hx0 : 0 < (n : ℝ) := by linarith
  have hu : 0 < 60 / (n : ℝ) := by positivity
  have hu' : 60 / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hx0).2 (by linarith)
  have hM : 0 ≤ (n : ℝ) ^ 16 * logMultiplier := by unfold logMultiplier; positivity
  have hh := mul_le_mul_of_nonneg_left (scaledLog_bound hu hu') hM
  -- Pull the nonnegative multiplier inside the absolute value.
  have hh' : |((n : ℝ) ^ 16 * logMultiplier) * (scaledLog (60 / (n : ℝ)) +
    leadingLogCoefficient * (60 / (n : ℝ)) ^ 16)| ≤
      ((n : ℝ) ^ 16 * logMultiplier) * (10 * (60 / (n : ℝ)) ^ 18) := by
    simpa only [abs_mul, abs_of_nonneg hM] using hh
  rw [Real.dist_eq, sub_neg_eq_add, ell, log_value hn]
  have hl : (n : ℝ) ^ 16 * (logMultiplier * scaledLog (60 / (n : ℝ))) + gapLeadingConstant =
      ((n : ℝ) ^ 16 * logMultiplier) * (scaledLog (60 / (n : ℝ)) + leadingLogCoefficient *
        (60 / (n : ℝ)) ^ 16) := by
    unfold gapLeadingConstant
    field_simp [hx0.ne']
  have hr : 10 * logMultiplier * 60 ^ 18 * ((n : ℝ)⁻¹) ^ 2 = ((n : ℝ) ^ 16 * logMultiplier) *
    (10 * (60 / (n : ℝ)) ^ 18) := by
    field_simp [hx0.ne']
  rwa [hl, hr]

private lemma log_limit : Tendsto ell atTop (𝓝 0) := by
  have h := (tendsto_inv_nat.pow 16).mul scaled_log_limit
  simp only [zero_pow (by decide : (16 : ℕ) ≠ 0), zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_large] with n hn
  have hx : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  field_simp [hx.ne']

lemma eventually_admissible : ∀ᶠ n : ℕ in atTop, Admissible n := by
  have hneg := scaled_log_limit.eventually_lt_const (show -gapLeadingConstant < 0 by linarith
    [gapLeadingConstant_pos])
  filter_upwards [eventually_large, hneg] with n hn h
  refine ⟨fun i ↦ ⟨(bases_pos hn i).ne', exponents_ne_zero hn i⟩, ?_⟩
  intro he
  simp [ell, he] at h

lemma gap_limit : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 16 *
  (gap n : ℝ)) atTop (𝓝 gapLeadingConstant) := by
  have hbase : Tendsto (fun n : ℕ ↦ |(n : ℝ) ^ 16 * ell n|) atTop (𝓝 gapLeadingConstant) := by
    simpa [abs_of_pos gapLeadingConstant_pos] using scaled_log_limit.abs
  have hsmall := (log_limit.abs).eventually_lt_const (by simp : |(0 : ℝ)| < 1)
  have herror := hbase.mul log_limit.abs
  simp only [abs_zero, mul_zero] at herror
  have hh : Tendsto (fun n : ℕ ↦ dist ((n : ℝ) ^ 16 * (gap n : ℝ)) (|(n : ℝ) ^ 16 *
    ell n|)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ herror
    filter_upwards [eventually_large, hsmall] with n hn h
    have hval : 0 < (value n : ℝ) := by exact_mod_cast value_pos hn
    have he : Real.exp (ell n) = (value n : ℝ) := Real.exp_log hval
    have hp : 0 ≤ (n : ℝ) ^ 16 := by positivity
    have hh := (abs_abs_sub_abs_le_abs_sub (Real.exp (ell n) - 1) (ell n)).trans
      (Real.abs_exp_sub_one_sub_id_le h.le)
    rw [Real.dist_eq, abs_mul, abs_of_nonneg hp, gap, Rat.cast_abs, Rat.cast_sub, Rat.cast_one,
      ← he,
      ← mul_sub, abs_mul, abs_of_nonneg hp]
    calc
      _ ≤ (n : ℝ) ^ 16 * (ell n) ^ 2 := mul_le_mul_of_nonneg_left hh hp
      _ = _ := by rw [← sq_abs]; ring
  apply tendsto_of_tendsto_of_dist hbase
  simpa only [dist_comm] using hh

end LangWaldschmidt
