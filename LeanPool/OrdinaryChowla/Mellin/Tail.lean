/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Mellin.Nodes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tail of the finite Mellin kernel -/

@[expose] public noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open Real

variable {m j : ℕ} {x Q : ℝ}

private theorem lower_osc_wide (hx : |x| ≤ 128 * π + 16) :
    |x| / 512 ≤ ‖osc (1 / 128) x - 1‖ := by
  rw [osc, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs : |x * (1 / 128) / 2| = |x| / 256 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 128),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hp : 1 / 2 ≤ 2 / π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  let a := x * (1 / 128) / 2
  have ha : |a| = |x| / 256 := hs
  by_cases h : |a| ≤ π / 2
  · have hsin := Real.mul_abs_le_abs_sin h
    change _ ≤ 2 * |Real.sin a|
    linarith only [ha, hsin, mul_le_mul_of_nonneg_right hp (abs_nonneg a), abs_nonneg x]
  have hu : |π - (|a|)| ≤ π / 2 := by
    rw [abs_le]
    constructor <;> linarith [Real.pi_gt_three]
  have hsin := Real.mul_abs_le_abs_sin hu
  rw [Real.sin_pi_sub] at hsin
  have hsa : |Real.sin (|a|)| = |Real.sin a| := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, Real.sin_neg, abs_neg]
  rw [hsa] at hsin
  change _ ≤ 2 * |Real.sin a|
  linarith only [ha, hsin, hx, Real.pi_gt_three, le_abs_self (π - |a|),
    mul_le_mul_of_nonneg_right hp (abs_nonneg (π - |a|))]

theorem wave_decay_wide (m : ℕ) (hx : |x| ≤ 128 * π + 16) :
    ‖wave m x‖ * |x| ≤ 1024 := by
  have hmul : ‖wave m x‖ * ‖osc (1 / 128) x - 1‖ ≤ 2 := by
    rw [← norm_mul, wave_geom, geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_osc, one_pow, norm_one]
    norm_num
  linarith only [mul_le_mul_of_nonneg_left (lower_osc_wide hx) (norm_nonneg (wave m x)), hmul]

theorem node_bounds (hj : j < m) : 0 ≤ node m j ∧ node m j ≤ 256 * π := by
  have hm : 0 < m := by omega
  unfold node
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hj.le) (by positivity))⟩

theorem scaled_bound (m : ℕ) (hQ : 1 ≤ Q) :
    LocalBound (range m) (fun i => (i : ℝ) / Q) (2 * Q) := by
  intro a
  have hq : 0 < Q := by linarith
  let U := (range m).filter (fun i : ℕ => a ≤ (i : ℝ) / Q ∧ (i : ℝ) / Q ≤ a + 1)
  have hsub : U ⊆ Icc ⌈a * Q⌉₊ (⌈a * Q⌉₊ + ⌊Q⌋₊) := by
    intro i hi
    obtain ⟨_, hl, hu⟩ := mem_filter.mp hi
    have hle := Nat.ceil_le.mpr ((le_div_iff₀ hq).mp hl)
    refine mem_Icc.mpr ⟨hle, Nat.sub_le_iff_le_add'.mp ?_⟩
    apply Nat.le_floor
    rw [Nat.cast_sub hle]
    linarith [(div_le_iff₀ hq).mp hu, Nat.le_ceil (a * Q)]
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hi : U.card ≤ ⌊Q⌋₊ + 1 := by omega
  refine (Nat.cast_le.mpr hi).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  linarith [Nat.floor_le hq.le]

private theorem far_node (hQ : 1 ≤ Q) (hx : |x - 128 * π| ≤ 16) (hj : j < m)
    (h : Q ≤ (m : ℝ) * |x - node m j|) :
    fejer m (x - node m j) ≤ (2048 * m / Q) ^ 2 *
      tailWeight (m * x / (256 * π * Q) - j / Q) := by
  have hm : 0 < m := by omega
  have hq : 0 < Q := by linarith
  have hb := node_bounds hj
  have hd : |x - node m j| ≤ 128 * π + 16 := by
    rw [abs_le] at hx ⊢
    constructor <;> linarith
  have he : |(m : ℝ) * x / (256 * π * Q) - j / Q| =
      m * |x - node m j| / (256 * π * Q) := by
    rw [show (m : ℝ) * x / (256 * π * Q) - j / Q = m * (x - node m j) / (256 * π * Q) by
      unfold node; field_simp, abs_div, abs_mul, abs_of_pos (by positivity :
        (0 : ℝ) < 256 * π * Q), abs_of_pos (by positivity : (0 : ℝ) < m)]
  rw [fejer, tailWeight, he, ← mul_div_assoc, mul_one,
    le_div_iff₀ (by positivity), ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  let w := ‖wave m (x - node m j)‖
  have hw : 0 ≤ w := norm_nonneg _
  have hd' : (m : ℝ) * |x - node m j| / (256 * π * Q) ≤
      (m : ℝ) * |x - node m j| / Q :=
    div_le_div_of_nonneg_left (by positivity) hq
      (by nlinarith [Real.pi_gt_three])
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hd' 1) hw).trans ?_
  rw [mul_add, mul_one, ← mul_div_assoc, le_div_iff₀ hq, add_mul, div_mul_cancel₀ _ hq.ne']
  linarith only [mul_le_mul_of_nonneg_left h hw,
    mul_le_mul_of_nonneg_left (wave_decay_wide m hd) (Nat.cast_nonneg (α := ℝ) m)]

theorem far_mass (hQ : 1 ≤ Q) (hx : |x - 128 * π| ≤ 16) (m : ℕ) :
    (∑ j ∈ (range m).filter (fun j => Q ≤ (m : ℝ) * |x - node m j|),
       fejer m (x - node m j)) ≤ 33554432 * (m : ℝ) ^ 2 / Q := by
  let a : ℝ := m * x / (256 * π * Q)
  have hq : 0 < Q := by linarith
  calc
    _ ≤ ∑ j ∈ (range m).filter (fun j => Q ≤ (m : ℝ) * |x - node m j|),
        (2048 * m / Q) ^ 2 * tailWeight (a - j / Q) := by
          refine sum_le_sum fun j hj => ?_
          obtain ⟨hj, h⟩ := mem_filter.mp hj
          exact far_node hQ hx (mem_range.mp hj) h
    _ ≤ ∑ j ∈ range m, (2048 * m / Q) ^ 2 * tailWeight (a - j / Q) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
        intro i _ _; unfold tailWeight; positivity)
    _ ≤ (2048 * m / Q) ^ 2 * (4 * (2 * Q)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((scaled_bound m hQ).sum_tail a) (by positivity)
    _ = _ := by field_simp; ring

end Chowla.Mellin
