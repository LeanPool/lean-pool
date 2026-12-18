/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Mellin.Intervals
public import LeanPool.OrdinaryChowla.Mellin.Smoothing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Localization on disjoint subintervals by finite Mellin samples -/

@[expose] public noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open Real

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ} {X Q : ℝ} {m : ℕ}

/-- Translate the whole support away from the cut of the Mellin circle. -/
def pos (X : ℝ) (n : ℕ) := 128 * π + (Real.log n - Real.log X)

theorem pos_bound (hX : 0 < X) {n : ℕ} (hn : n ∈ block X 8) :
    |pos X n - 128 * π| ≤ 16 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast block_pos hX hn
  obtain ⟨hl, hu⟩ := (mem_block (by positivity)).mp hn
  rw [pos, add_sub_cancel_left, abs_le]
  constructor
  · rw [neg_le, neg_sub]
    exact (log_sub_le hX hn').trans ((div_le_iff₀ hn').mpr (by linarith))
  exact (log_sub_le hn' hX).trans ((div_le_iff₀ hX).mpr (by linarith))

theorem common_node (hX : 0 < X) (hQ : 1 ≤ Q) (hm : X ≤ m * Q)
    {n y j : ℕ} (hn : n ∈ block X 8) (hy : y ∈ block X 8)
    (hnj : m * |pos X n - node m j| < Q) (hyj : m * |pos X y - node m j| < Q) :
    |(n : ℝ) - y| ≤ 16 * Q ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast block_pos hX hn
  have hy' : (0 : ℝ) < y := by exact_mod_cast block_pos hX hy
  have hnm := ((mem_block (by positivity)).mp hn).2
  have hym := ((mem_block (by positivity)).mp hy).2
  have hlog : m * |Real.log n - Real.log y| ≤ 2 * Q := by
    rw [show Real.log n - Real.log y = (pos X n - node m j) - (pos X y - node m j)
      by unfold pos; ring]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg m)).trans ?_
    linarith
  refine (abs_sub_le_log hn' hy' hnm hym).trans ?_
  calc
    _ ≤ 8 * (m * Q) * |Real.log n - Real.log y| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (abs_nonneg _)
    _ ≤ 16 * Q ^ 2 := by linarith only [mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ Q)]

/-- Label each grid node by the value of the test at any incident integer. -/
theorem Windows.labels (h : Windows A B X) (hX : 0 < X) (hQ : 1 ≤ Q)
    (hm : X ≤ m * Q) {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1) :
    ∃ v : ℕ → ℂ, (∀ j ∈ range m, ‖v j‖ ≤ 1) ∧
      ∀ n ∈ block X 8, n ∉ edges A B Q →
        ‖test A B c n - smooth m v (pos X n)‖ ≤ 67108864 / Q := by
  classical
  have hp : 0 < m := Nat.pos_of_ne_zero fun he => by simp [he, hX.not_ge] at hm
  have H (j : ℕ) : ∃ w : ℂ, ‖w‖ ≤ 1 ∧
      ∀ n ∈ block X 8, n ∉ edges A B Q → m * |pos X n - node m j| < Q →
      w = test A B c n := by
    by_cases he : ∃ y ∈ block X 8, m * |pos X y - node m j| < Q
    · obtain ⟨y, hy, hj⟩ := he
      refine ⟨test A B c y, h.norm_test hc _, fun n hn he hnj => ?_⟩
      exact (h.stable c he (common_node hX hQ hm hn hy hnj hj)).symm
    exact ⟨0, by simp, fun n hn _ hnj => (he ⟨n, hn, hnj⟩).elim⟩
  let v := fun j => (H j).choose
  have hv : ∀ j ∈ range m, ‖v j‖ ≤ 1 := fun j _ => (H j).choose_spec.1
  refine ⟨v, hv, fun n hn he => ?_⟩
  exact smooth_close hp hQ (pos_bound hX hn) hv (h.norm_test hc _)
    (fun j _ => (H j).choose_spec.2 n hn he)

theorem sq_error (hX : 0 < X) (hQ : 1 ≤ Q) (hs : A.card * Q ^ 5 ≤ X)
    {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 2)
    (he : ∀ n ∈ block X 8, n ∉ edges A B Q → ‖g n‖ ≤ 67108864 / Q) :
    ∑ n ∈ block X 8, ‖g n‖^2 ≤ 10 ^ 18 * X / Q ^ 2 := by
  have hq : 0 < Q := by linarith
  let E := edges A B Q
  calc
    _ ≤ ∑ n ∈ block X 8, ((67108864 / Q) ^ 2 + if n ∈ E then 4 else 0) := by
      refine sum_le_sum fun n hn => ?_
      split
      · exact (pow_le_pow_left₀ (norm_nonneg _) (hg n) 2).trans
          (by linarith [sq_nonneg (67108864 / Q)])
      · rename_i h'
        rw [add_zero]
        exact pow_le_pow_left₀ (norm_nonneg _) (he n hn h') 2
    _ ≤ (8 * X) * (67108864 / Q) ^ 2 + (66 * X / Q ^ 3) * 4 := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hs' : ((block X 8).filter (fun n => n ∈ E)) ⊆ E :=
        fun _ h => (mem_filter.mp h).2
      exact add_le_add (mul_le_mul_of_nonneg_right (block_size hX _ (by norm_num)) (by positivity))
        (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hs')).trans
          (edges_size hQ hs)) (by norm_num))
    _ ≤ _ := by
      field_simp
      linarith

/-- From a weighted spectral estimate to maximal interval sums. -/
theorem Windows.localize (h : Windows A B X) (hX : 0 < X) (hQ : 1 ≤ Q)
    (hs : A.card * Q ^ 5 ≤ X) (hm : X ≤ m * Q) (a : ℕ → ℂ) {U E : ℝ}
    (hU : 0 ≤ U) (hE : 0 ≤ E)
    (ha : ∑ n ∈ block X 8, ‖a n‖ ^ 2 ≤ X * U ^ 2)
    (hd : ∑ z ∈ grid m, ‖series (block X 8) a (pos X) (time z)‖ ^ 2 ≤ m * E ^ 2) :
    (∑ i ∈ A, ‖∑ n ∈ B i, a n‖) ≤ E + 10 ^ 9 * X * U / Q := by
  have hp : 0 < m := Nat.pos_of_ne_zero fun he => by simp [he, hX.not_ge] at hm
  have hq : 0 < Q := by linarith
  obtain ⟨c, hc, he⟩ := h.choose_test hX a
  obtain ⟨v, hv, hv'⟩ := h.labels hX hQ hm hc
  let g := fun n => test A B c n - smooth m v (pos X n)
  have hg (n : ℕ) : ‖g n‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    linarith [h.norm_test hc n, smooth_norm m hv (pos X n)]
  have hv'' := sq_error hX hQ hs hg hv'
  have he' : ‖∑ n ∈ block X 8, a n * g n‖ ≤ 10 ^ 9 * X * U / Q := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (norm_sum_product_sq_le _ a g).trans
      ((mul_le_mul ha hv'' (by positivity) (by positivity)).trans ?_)
    exact le_of_eq (by ring)
  rw [← he, show (∑ n ∈ block X 8, a n * test A B c n) =
      (∑ n ∈ block X 8, a n * smooth m v (pos X n)) +
      ∑ n ∈ block X 8, a n * g n by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun n _ => by unfold g; ring]
  exact (norm_add_le _ _).trans (add_le_add (adjoint_bound hp _ a _ hv hE hd) he')

end Chowla.Mellin
