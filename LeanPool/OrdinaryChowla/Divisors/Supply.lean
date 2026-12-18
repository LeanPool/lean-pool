/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Divisors.Blocks
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Supply -/

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real

lemma submass_exists {A : Finset ℕ} {y : ℝ} (hy : 0 < y) (hA : y ≤ mass A) :
    ∃ S ⊆ A, y ≤ mass S ∧ mass S ≤ y + 1 := by
  let B := A.powerset.filter (fun S => y ≤ mass S)
  have hmem {S : Finset ℕ} : S ∈ B ↔ S ⊆ A ∧ y ≤ mass S := by simp [B]
  obtain ⟨S, hS, hmin⟩ := exists_min_image B Finset.card ⟨A, hmem.mpr ⟨Subset.rfl, hA⟩⟩
  obtain ⟨hS', hS''⟩ := hmem.mp hS
  have hn : S.Nonempty := by
    by_contra! h
    simp [h, mass] at hS''
    linarith
  obtain ⟨p, hp⟩ := hn
  have he : mass (S.erase p) < y := by
    by_contra! h
    exact (card_erase_lt_of_mem hp).not_ge (hmin _ (hmem.mpr ⟨(erase_subset _ _).trans hS', h⟩))
  have hs : mass S = mass (S.erase p) + (p : ℝ)⁻¹ := (sum_erase_add _ _ hp).symm
  have hp1 : (p : ℝ)⁻¹ ≤ 1 := by
    rcases Nat.eq_zero_or_pos p with h|h
    · simp [h]
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)
  exact ⟨S, hS', hS'', by linarith⟩

lemma harmonic_real (n : ℕ) : (harmonic n : ℝ) = mass (Ioc 0 n) := by
  have he : Ioc 0 n = Icc 1 n := by ext p; simp only [mem_Ioc, mem_Icc]; omega
  simp only [mass, he, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

lemma mass_le_harmonic {A : Finset ℕ} {Q : ℕ} (ha : ∀ p ∈ A, 0 < p ∧ p ≤ Q) :
    mass A ≤ 1 + log Q := by
  apply le_trans _ (harmonic_le_one_add_log Q)
  rw [harmonic_real]
  exact sum_le_sum_of_subset_of_nonneg (fun p hp => mem_Ioc.mpr (ha p hp))
    (fun _ _ _ => by positivity)

private lemma part_harmonic {m : ℕ} (hm : 0 < m) :
    log m - 1 ≤ mass (Ioc m (m * m)) := by
  have hm2 : m ≤ m * m := Nat.le_mul_self m
  have hs : Ioc 0 m ⊆ Ioc 0 (m * m) := fun p hp =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1, (mem_Ioc.mp hp).2.trans hm2⟩
  have he : Ioc 0 (m * m) \ Ioc 0 m = Ioc m (m * m) := by
    ext n
    simp only [mem_Ioc, mem_sdiff]
    omega
  have hd : mass (Ioc m (m * m)) + mass (Ioc 0 m) = mass (Ioc 0 (m * m)) := by
    rw [← he]
    exact sum_sdiff hs
  have h1 := harmonic_le_one_add_log m
  have h2 := log_add_one_le_harmonic (m * m)
  rw [harmonic_real] at h1 h2
  have h3 : log (↑(m * m : ℕ) : ℝ) ≤ log (↑(m * m + 1 : ℕ) : ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast Nat.le_succ _)
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at h3
  linarith

private lemma geometric_disjoint {i j : ℕ} (h : i < j) :
    Disjoint (block (16 ^ i)) (block (16 ^ j)) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have hu := ((mem_block (by positivity)).mp hp).2.2
  have hl := ((mem_block (by positivity)).mp hq).2.1
  have he := pow_le_pow_right₀ (show 1 ≤ (16 : ℝ) by norm_num) (show i + 1 ≤ j from h)
  rw [pow_succ] at he
  linarith

private lemma geometric_mass {m : ℕ} (hm : 8 ≤ m) :
    log m - 1 ≤ 120 * mass ((Ioc m (m * m)).biUnion (fun i => block (16 ^ i))) := by
  have hdis : (↑(Ioc m (m * m)) : Set ℕ).PairwiseDisjoint (fun i => block (16 ^ i)) := by
    intro i _ j _ h
    exact (lt_or_gt_of_ne h).elim geometric_disjoint (fun h => (geometric_disjoint h).symm)
  apply (part_harmonic (by omega : 0 < m)).trans
  unfold mass
  rw [sum_biUnion hdis, mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' := (mem_Ioc.mp hi).1
  have hix : (100000000 : ℝ) ≤ 16 ^ i := le_trans
    (by norm_num : (100000000 : ℝ) ≤ 16 ^ 8)
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have hip : 0 < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left (mass_block_lower hix) (show (0 : ℝ) ≤
    120 by norm_num))
  rw [log_pow, ← div_eq_mul_inv, le_div_iff₀
    (by have := log_pos (show (1 : ℝ) < 16 by norm_num); positivity)]
  calc
    _ = 8 * log 16 := by field_simp
    _ ≤ _ := by linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)]

/-- A prescribed reciprocal mass, confined to the small-prime sector. -/
theorem small_supply {m : ℕ} (hm : 8 ≤ m) {y : ℝ} (hy : 0 < y) (hlog : 120 * y ≤ log m - 1) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 16 ^ m < p ∧ p ≤ 16 ^ (m * m)) ∧
      y ≤ mass S ∧ mass S ≤ y + 1 := by
  obtain ⟨S, hS, hs⟩ := submass_exists hy
    (show y ≤ mass ((Ioc m (m * m)).biUnion (fun i => block (16 ^ i))) by
      linarith [geometric_mass hm])
  refine ⟨S, ?_, hs⟩
  intro p hp
  obtain ⟨i, hi, hp'⟩ := mem_biUnion.mp (hS hp)
  obtain ⟨hp₀, hp₁, hp₂⟩ := (mem_block (by positivity)).mp hp'
  obtain ⟨hi₀, hi₁⟩ := mem_Ioc.mp hi
  have he := pow_le_pow_right₀ (show 1 ≤ (16 : ℝ) by norm_num) (show m + 1 ≤ i from hi₀)
  rw [pow_succ] at he
  refine ⟨hp₀, ?_, ?_⟩
  · exact_mod_cast (show (16 : ℝ) ^ m < p by linarith)
  · exact_mod_cast (hp₂.trans (pow_le_pow_right₀ (by norm_num) hi₁))

end Chowla.Divisors
