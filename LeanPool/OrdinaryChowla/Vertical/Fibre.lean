/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalSieve.Intervals
public import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A long subprogression with a large mean -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators
namespace Chowla.Vertical

/-- Retaining half of a bounded mean costs at most the reciprocal
of the number of cells times one quarter of that mean. -/
theorem dense_fibre {Ω K : Type*} [Fintype K] [DecidableEq K] {S : Finset Ω}
    (hs : S.Nonempty) (c : Ω → K) (g : Ω → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ i ∈ S, g i ≤ 2) (havg : δ ≤ 𝔼 i ∈ S, g i) :
    ∃ k : K, let U := S.filter (fun i => c i = k)
      U.Nonempty ∧ δ * S.card ≤ 4 * (Fintype.card K : ℝ) * U.card ∧
      δ / 2 ≤ 𝔼 i ∈ U, g i := by
  have hS : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hK : Nonempty K := ⟨c hs.choose⟩
  have hk : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  rw [expect_eq_sum_div_card, le_div_iff₀ hS] at havg
  let t := (δ * S.card / 2) / Fintype.card K
  have ht : 0 < t := by unfold t; positivity
  have hmap : ∀ i ∈ S, c i ∈ univ := fun _ _ => mem_univ _
  have hsum : (∑ _k : K, t) ≤
      ∑ k : K, ∑ i ∈ S.filter (fun i => c i = k), (g i - δ / 2) := by
    rw [sum_fiberwise_of_maps_to hmap, sum_const, card_univ, nsmul_eq_mul,
      show (Fintype.card K : ℝ) * t = δ * S.card / 2 from mul_div_cancel₀ _ hk.ne',
      sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith
  obtain ⟨k, _, h⟩ := exists_le_of_sum_le univ_nonempty hsum
  let U := S.filter (fun i => c i = k)
  change t ≤ ∑ i ∈ U, (g i - δ / 2) at h
  have hu : t ≤ (U.card : ℝ) * 2 := calc
    t ≤ _ := h
    _ ≤ ∑ _i ∈ U, (2 : ℝ) := sum_le_sum fun i hi =>
      (sub_le_self _ (by positivity)).trans (hg i (mem_filter.mp hi).1)
    _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hp : (0 : ℝ) < U.card := by linarith
  refine ⟨k, card_pos.mp (Nat.cast_pos.mp hp), ?_, ?_⟩
  · unfold t at hu
    linarith only [(div_le_iff₀ hk).mp hu]
  · rw [expect_eq_sum_div_card, le_div_iff₀ hp]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h
    linarith only [h, ht]

/-- An interval inside a fixed residue class has no holes on that class. -/
theorem progression_of_mid {S : Finset ℕ} {q : ℕ} (hs : S.Nonempty) (hq : 0 < q)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i % q = j % q)
    (hm : ∀ i ∈ S, ∀ j ∈ S, ∀ t, i ≤ t → t ≤ j → t % q = i % q → t ∈ S) :
    ∃ a M : ℕ, 0 < M ∧ S = (range M).image (fun t => a + q * t) := by
  let a := S.min' hs
  let b := S.max' hs
  have ha : a ∈ S := S.min'_mem hs
  have hb : b ∈ S := S.max'_mem hs
  have hab : a ≤ b := S.min'_le _ hb
  refine ⟨a, (b - a) / q + 1, Nat.succ_pos _, ?_⟩
  ext i
  constructor
  · intro hi
    have hai : a ≤ i := S.min'_le _ hi
    have hib : i ≤ b := S.le_max' _ hi
    have hd : q ∣ i - a := (Nat.modEq_iff_dvd' hai).mp (hc a ha i hi)
    refine mem_image.mpr ⟨(i - a) / q, mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hib a))
    · exact (congrArg (a+·) (Nat.mul_div_cancel' hd)).trans (Nat.add_sub_of_le hai)
  · intro hi
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hi
    have htb : q * t ≤ b - a := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hq).mp (Nat.le_of_lt_succ (mem_range.mp ht))
    exact hm a ha b hb _ (Nat.le_add_right _ _) (by omega) (Nat.add_mul_mod_self_left ..)

theorem ap_injective {q : ℕ} (hq : 0 < q) (a : ℕ) :
    Function.Injective (fun i : ℕ => a + q * i) :=
  fun _ _ e => Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel e)

end Chowla.Vertical
