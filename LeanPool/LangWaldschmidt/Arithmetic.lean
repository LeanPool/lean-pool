/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, Shenhao Xu
-/
module

public import LeanPool.LangWaldschmidt.Family
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Growth of the height and maximum exponent

Lean Pool adapted the upstream growth arguments by narrowing the imports and simplifying
the finite arithmetic used in the height and maximum-exponent estimates.
-/

public noncomputable section

open Filter Topology

namespace LangWaldschmidt

lemma bases_pos {n : ℕ} (hn : 120 ≤ n) (i : Fin 8) : 0 < bases n i := by
  have hx : (120 : ℤ) ≤ n := by exact_mod_cast hn
  have hx2 : (120 : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by gcongr
  fin_cases i <;> simp [bases, Matrix.cons_val_zero] <;> linarith

lemma exponents_ne_zero {n : ℕ} (hn : 120 ≤ n) (i : Fin 8) : exponents n i ≠ 0 := by
  have hx : (120 : ℤ) ≤ n := by exact_mod_cast hn
  fin_cases i <;> norm_num [exponents, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> omega

lemma value_pos {n : ℕ} (hn : 120 ≤ n) : 0 < value n := by
  apply Finset.prod_pos
  intro i _
  exact zpow_pos (by exact_mod_cast bases_pos hn i) _

lemma eventually_large : ∀ᶠ n : ℕ in atTop, 120 ≤ n := eventually_ge_atTop 120

lemma tendsto_inv_nat : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_nhds_zero_nat

lemma maxExponent_eq (n : ℕ) : maxExponent n = 10296594 * (n : ℤ) + 409003595 := by
  have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg _
  have h2 : |exponents n 1| = 10296594 * (n : ℤ) + 409003595 := by
    simp only [exponents, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_of_neg (by omega)]
    ring
  apply le_antisymm
  · apply (Finset.sup'_le_iff _ _).mpr
    intro i _
    fin_cases i <;> norm_num [exponents, Matrix.cons_val_zero, Matrix.cons_val_succ,
      abs_le] <;> omega
  · rw [← h2]
    exact Finset.le_sup' (fun i ↦ |exponents n i|) (Finset.mem_univ (1 : Fin 8))

lemma maxExponent_pos (n : ℕ) : 0 < maxExponent n := by
  rw [maxExponent_eq]
  positivity

lemma height_pos {n : ℕ} (hn : 120 ≤ n) : 0 < height n := by
  apply Finset.prod_pos
  intro i _
  exact abs_pos.2 (mul_ne_zero (bases_pos hn i).ne' (exponents_ne_zero hn i))

lemma max_limit : Tendsto (fun n : ℕ ↦ (maxExponent n : ℝ) / (n : ℝ)) atTop (𝓝 10296594) := by
  have h := tendsto_const_nhds (x := (10296594 : ℝ)) |>.add
    (tendsto_const_nhds (x := (409003595 : ℝ)) |>.mul tendsto_inv_nat)
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_large] with n hn
  have hx : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  simp only [maxExponent_eq, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  field_simp [hx.ne']

/-- The positive limit of the height divided by `n ^ 15`. -/
@[expose] def heightLimit : ℝ := 5148297 ^ 2 * 10296594 ^ 2 * 117318768 * 144375000 * 70467584 *
  31788045

lemma heightLimit_pos : 0 < heightLimit := by unfold heightLimit; positivity

private def baseScale (i : Fin 8) : ℕ := ![1, 1, 1, 1, 1, 2, 2, 2] i
private def expScale (i : Fin 8) : ℕ := ![1, 1, 1, 1, 0, 0, 0, 0] i
private def expLead (i : Fin 8) : ℝ :=
  ![5148297, -10296594, 10296594, -5148297, 117318768, 144375000, -70467584, -31788045] i

private lemma inv_affine_limit (a b : ℝ) (k : ℕ) (hk : k ≠ 0) :
    Tendsto (fun n : ℕ ↦ a + b * ((n : ℝ)⁻¹) ^ k) atTop (𝓝 a) := by
  simpa [zero_pow hk] using (tendsto_const_nhds (x := a)).add
    ((tendsto_const_nhds (x := b)).mul (tendsto_inv_nat.pow k))

private lemma base_limit (i : Fin 8) :
    Tendsto (fun n : ℕ ↦ (bases n i : ℝ) / (n : ℝ) ^ baseScale i) atTop (𝓝 1) := by
  let shifts : Fin 8 → ℝ := ![60, 30, -30, -60, 0, -540, -2250, -3300]
  have hk : baseScale i ≠ 0 := by
    fin_cases i <;> norm_num [baseScale, Matrix.cons_val_zero, Matrix.cons_val_succ]
  apply (inv_affine_limit 1 (shifts i) (baseScale i) hk).congr'
  filter_upwards [eventually_large] with n hn
  have hx : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  fin_cases i <;>
    simp [shifts, bases, baseScale, Matrix.cons_val_zero] <;>
    field_simp [hx.ne'] <;> ring

private lemma exponent_limit (i : Fin 8) :
    Tendsto (fun n : ℕ ↦ (exponents n i : ℝ) / (n : ℝ) ^ expScale i) atTop (𝓝 (expLead i)) := by
  let offsets : Fin 8 → ℝ := ![308224840, -409003595, -409003595, 308224840, 0, 0, 0, 0]
  apply (inv_affine_limit (expLead i) (offsets i) 1 (by decide)).congr'
  filter_upwards [eventually_large] with n hn
  have hx : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  fin_cases i <;>
    simp [offsets, exponents, expScale, expLead, Matrix.cons_val_zero] <;>
    field_simp [hx.ne'] <;> ring

lemma height_limit : Tendsto (fun n : ℕ ↦ (height n : ℝ) / (n : ℝ) ^ 15) atTop (𝓝 heightLimit) :=
  by
  have hprod := tendsto_finsetProd Finset.univ (fun i _ ↦
    ((base_limit i).abs).mul ((exponent_limit i).abs))
  have hw : (∏ i : Fin 8, |(1 : ℝ)| * |expLead i|) = heightLimit := by
    norm_num [Fin.prod_univ_succ, expLead, heightLimit, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [hw] at hprod
  apply hprod.congr'
  refine Filter.Eventually.of_forall (fun n ↦ ?_)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  simp only [height, Int.cast_prod, Int.cast_abs, Int.cast_mul, abs_mul, abs_div,
    abs_pow, abs_of_nonneg hn, div_mul_div_comm, ← pow_add, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum]
  have he : (∑ i : Fin 8, (baseScale i + expScale i)) = 15 := by
    norm_num [Fin.sum_univ_succ, baseScale, expScale, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [he]

end LangWaldschmidt
