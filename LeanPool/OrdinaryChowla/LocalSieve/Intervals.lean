/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalSieve.Allowed
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform control of interval endpoints

A real mesh on [0,1] is evaluated at the integers divided by N.
In a partition with order-connected fibres, every mesh cell meeting
more than one interval contains the first integer of some interval.
This controls all choices of endpoints after the good lines are fixed.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators
namespace Chowla.LocalSieve

variable {N J Q : ℕ}

/-- Mesh index of n/N, evaluated by integer arithmetic. -/
def grid (N : ℕ) (hJ : 0 < J) (n : ℕ) : Fin J :=
  ⟨(n * J / N)%J, Nat.mod_lt _ hJ⟩

theorem grid_val (hJ : 0 < J) {n : ℕ} (hn : n < N) :
    (grid N hJ n).val = n * J / N := by
  have hN := Nat.zero_lt_of_lt hn
  exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hN).mpr
    ((Nat.mul_lt_mul_of_pos_right hn hJ).trans_eq (mul_comm _ _)))

private theorem grid_diff (hJ : 0 < J) {n m : ℕ} (hn : n < N) (hm : m < N)
    (he : grid N hJ n = grid N hJ m) : n * J < m * J + N := by
  have e := congrArg Fin.val he
  rw [grid_val hJ hn, grid_val hJ hm] at e
  have hn' := Nat.mod_add_div (n * J) N
  have hm' := Nat.mod_add_div (m * J) N
  have ht := Nat.mod_lt (n * J) (Nat.zero_lt_of_lt hn)
  rw [e] at hn'
  omega

theorem grid_width (hJ : 0 < J) {n m : ℕ} (hn : n < N) (hm : m < N)
    (he : grid N hJ n = grid N hJ m) :
    |(n : ℝ) / N - (m : ℝ) / N| ≤ 1 / (J : ℝ) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have h₁ : (n : ℝ) * J < m * J + N := by exact_mod_cast grid_diff hJ hn hm he
  have h₂ : (m : ℝ) * J < n * J + N := by exact_mod_cast grid_diff hJ hm hn he.symm
  rw [← sub_div, abs_div, abs_of_pos hN', div_le_div_iff₀ hN' hJ',
    show |(n : ℝ) - m| * J = |((n : ℝ) - m) * J| by rw [abs_mul, abs_of_pos hJ'], abs_le]
  constructor <;> linarith only [h₁, h₂]

private theorem grid_count (N : ℕ) (hJ : 0 < J) (j : Fin J) :
    ((range N).filter fun n => grid N hJ n = j).card ≤ N / J + 1 := by
  let S := (range N).filter fun n => grid N hJ n = j
  rcases S.eq_empty_or_nonempty with h | h
  · change S.card ≤ _
    rw [h, card_empty]
    exact Nat.zero_le _
  let k := S.min' h
  obtain ⟨hk, he⟩ := mem_filter.mp (show k ∈ S from S.min'_mem h)
  have hmap : Set.MapsTo (fun n => n - k) (↑S) (↑(range (N / J + 1))) := by
    intro n hn
    have hkn : k ≤ n := S.min'_le _ hn
    obtain ⟨hn, hn'⟩ := mem_filter.mp hn
    have hd := grid_diff hJ (mem_range.mp hn) (mem_range.mp hk) (hn'.trans he.symm)
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le hJ).mpr
    rw [Nat.sub_mul]
    omega
  have hi : Set.InjOn (fun n => n - k) (↑S) := by
    intro x hx y hy hxy
    have hx' : k ≤ x := S.min'_le _ hx
    have hy' : k ≤ y := S.min'_le _ hy
    change x - k = y - k at hxy
    omega
  exact (card_le_card_of_injOn _ hmap hi).trans_eq (card_range _)

/-- First occurrence of `i` under `c`, with value zero when it never occurs. -/
def first (c : ℕ → Fin Q) (i : Fin Q) : ℕ :=
  open Classical in if h : ∃ n, c n = i then Nat.find h else 0

private theorem first_spec (c : ℕ → Fin Q) (n : ℕ) :
    c (first c (c n)) = c n ∧ first c (c n) ≤ n := by
  classical
  have h : ∃ m, c m = c n := ⟨n, rfl⟩
  rw [first, dite_eq_left h]
  exact ⟨Nat.find_spec h, Nat.find_min' h rfl⟩

/-- At most one possible exceptional mesh cell per interval label. -/
def boundaries (N : ℕ) (hJ : 0 < J) (c : ℕ → Fin Q) : Finset (Fin J) :=
  univ.image (fun i => grid N hJ (first c i))

private theorem ordered_agree (hJ : 0 < J) (c : ℕ → Fin Q)
    (hc : ∀ i, (c ⁻¹' {i}).OrdConnected) {n m : ℕ} (hn : n < N) (hm : m < N)
    (he : grid N hJ n = grid N hJ m) (hgood : grid N hJ n ∉ boundaries N hJ c)
    (hnm : n ≤ m) : c n = c m := by
  let k := first c (c m)
  obtain ⟨hk, hkm⟩ := first_spec c m
  by_cases hkn : k ≤ n
  · exact (hc (c m)).out (show k ∈ c ⁻¹' {c m} from hk)
      (show m ∈ c ⁻¹' {c m} from rfl) (show n ∈ Set.Icc k m from ⟨hkn, hnm⟩)
  have hk' : k < N := hkm.trans_lt hm
  have he' : grid N hJ k = grid N hJ n := by
    apply Fin.ext
    have hv := congrArg Fin.val he
    rw [grid_val hJ hn, grid_val hJ hm] at hv
    rw [grid_val hJ hk', grid_val hJ hn]
    exact le_antisymm
      ((Nat.div_le_div_right (Nat.mul_le_mul_right J hkm)).trans_eq hv.symm)
      (Nat.div_le_div_right (Nat.mul_le_mul_right J (not_le.mp hkn).le))
  exact (hgood (mem_image.mpr ⟨c m, mem_univ _, he'⟩)).elim

theorem agree_off_boundaries (hJ : 0 < J) (c : ℕ → Fin Q)
    (hc : ∀ i, (c ⁻¹' {i}).OrdConnected) {n m : ℕ} (hn : n < N) (hm : m < N)
    (he : grid N hJ n = grid N hJ m) (hgood : grid N hJ n ∉ boundaries N hJ c) :
    c n = c m := by
  rcases le_total n m with h | h
  · exact ordered_agree hJ c hc hn hm he hgood h
  · exact (ordered_agree hJ c hc hm hn he.symm (he ▸ hgood) h).symm

theorem boundary_mass (hN : 0 < N) (hJ : 0 < J) (c : ℕ → Fin Q) :
    (𝔼 n ∈ range N, if grid N hJ n ∈ boundaries N hJ c then (1 : ℝ) else 0) ≤
      (Q : ℝ) * (1 / (J : ℝ) + 1 / (N : ℝ)) := by
  let E := boundaries N hJ c
  let S (j : Fin J) := (range N).filter (fun n => grid N hJ n = j)
  have he : E.card ≤ Q := card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin])
  have hs : (range N).filter (fun n => grid N hJ n ∈ E) ⊆ E.biUnion S := by
    intro n hn
    obtain ⟨hn, hn'⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨_, hn', mem_filter.mpr ⟨hn, rfl⟩⟩
  have hcard : ((range N).filter (fun n => grid N hJ n ∈ E)).card ≤ Q * (N / J + 1) := by
    apply ((card_le_card hs).trans card_biUnion_le).trans
    exact (sum_le_sum (fun j _ => grid_count N hJ j)).trans
      (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ he)
  rw [expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_range]
  apply (div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcard)
    (Nat.cast_nonneg _)).trans
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ (Q : ℝ) * ((N : ℝ) / J + 1) / N :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add Nat.cast_div_le le_rfl)
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by field_simp

end Chowla.LocalSieve
