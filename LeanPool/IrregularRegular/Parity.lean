/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.Graph
import Mathlib.Tactic

/-! Construction of parity-compatible rounded targets, as in the end of Section 6. -/

public section

open Finset
open scoped BigOperators

namespace IrregularRegular

private theorem two_parities {d r : ℕ} (hd : 1 ≤ d) (hr : 0 < r) (hrd : r ≤ d)
    (b : ℕ) : ∃ S : Finset (Fin (d + 1)), S.card = r ∧ Even (b + ∑ i ∈ S, i.val) := by
  classical
  let zero : Fin (d + 1) := ⟨0, by omega⟩
  let one : Fin (d + 1) := ⟨1, by omega⟩
  have hne : zero ≠ one := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have hc : ((univ : Finset (Fin (d + 1))).erase zero |>.erase one).card = d - 1 := by
    have h₀ : zero ∈ (univ : Finset (Fin (d + 1))) := mem_univ _
    have h₁ : one ∈ (univ : Finset (Fin (d + 1))).erase zero := mem_erase.mpr ⟨hne.symm, mem_univ _⟩
    rw [card_erase_of_mem h₁, card_erase_of_mem h₀, card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (s := (univ.erase zero).erase one)
    (n := r - 1) (by omega)
  have hzero : zero ∉ S := fun h => (mem_erase.mp (mem_erase.mp (hS h)).2).1 rfl
  have hone : one ∉ S := fun h => (mem_erase.mp (hS h)).1 rfl
  by_cases hp : Even (b + ∑ i ∈ S, i.val)
  · refine ⟨insert zero S, ?_, ?_⟩
    · rw [card_insert_of_notMem hzero, hSc]; omega
    · rw [sum_insert hzero]; simpa [zero] using hp
  · refine ⟨insert one S, ?_, ?_⟩
    · rw [card_insert_of_notMem hone, hSc]; omega
    · rw [sum_insert hone]
      change Even (b + (1 + ∑ i ∈ S, i.val))
      rw [Nat.even_iff] at hp ⊢
      omega

/-- Whenever the average class size is at least one and there are at least two
classes, one can round the average with total size `n` and even degree sum. -/
theorem exists_admissible (d n : ℕ) (hd : 1 ≤ d) (hn : d + 1 ≤ n) :
    ∃ q : Fin (d + 1) → ℕ, Admissible d n q := by
  classical
  let a := n / (d + 1)
  let r := n % (d + 1)
  have hdecomp : n = (d + 1) * a + r := by
    dsimp [a, r]
    rw [Nat.add_comm, Nat.mod_add_div]
  have hr : r < d + 1 := Nat.mod_lt _ (by omega)
  have ha : 1 ≤ a := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hn)
  have hdpos : (0 : ℝ) < (d + 1 : ℕ) := by positivity
  have havg : (n : ℝ) / (d + 1 : ℕ) = (a : ℝ) + (r : ℝ) / (d + 1 : ℕ) := by
    have hh := congrArg (fun k : ℕ => (k : ℝ)) hdecomp
    push_cast at hh
    change (n : ℝ) = ((d : ℝ) + 1) * a + r at hh
    push_cast
    rw [hh, add_div, mul_comm ((d : ℝ) + 1), mul_div_cancel_right₀ _ (by positivity)]
  have hfrac0 : 0 ≤ (r : ℝ) / (d + 1 : ℕ) := by positivity
  have hfrac1 : (r : ℝ) / (d + 1 : ℕ) ≤ 1 :=
    (div_le_one hdpos).mpr (by exact_mod_cast hr.le)
  by_cases hr0 : r = 0
  · rw [hr0, Nat.cast_zero, zero_div, add_zero] at havg
    have hnEq : n = (d + 1) * a := by simpa [hr0] using hdecomp
    let base : ℕ := ∑ i : Fin (d + 1), i.val * a
    by_cases hp : Even base
    · refine ⟨fun _ => a, ?_, hp, ?_⟩
      · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact hnEq.symm
      · intro i
        rw [havg, sub_self, abs_zero]
        exact zero_le_one
    · let one : Fin (d + 1) := ⟨1, by omega⟩
      let zero : Fin (d + 1) := ⟨0, by omega⟩
      have hne : zero ≠ one := fun h => Nat.zero_ne_one (congrArg Fin.val h)
      let q : Fin (d + 1) → ℕ := fun i => if i = zero then a + 1 else if i = one then a - 1 else a
      have hq : ∀ i, q i + (if i = one then 1 else 0) = a + (if i = zero then 1 else 0) := by
        intro i
        by_cases hz : i = zero
        · subst i; simp [q, hne]
        · by_cases ho : i = one
          · subst i; simp [q, hne.symm, Nat.sub_add_cancel ha]
          · simp [q, hz, ho]
      refine ⟨q, ?_, ?_, ?_⟩
      · have h := sum_congr (s₁ := (univ : Finset (Fin (d + 1)))) rfl (fun i _ => hq i)
        rw [sum_add_distrib, sum_add_distrib] at h
        simp only [sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul] at h
        change (∑ i, q i) + 1 = (d + 1) * a + 1 at h
        omega
      · have h := sum_congr (s₁ := (univ : Finset (Fin (d + 1)))) rfl
          (fun i _ => congrArg (fun m => i.val * m) (hq i))
        simp only [Nat.mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero,
          sum_ite_eq', mem_univ, ite_true] at h
        change (∑ i, i.val * q i) + 1 = base + 0 at h
        rw [Nat.even_iff] at hp ⊢
        omega
      · intro i
        rw [havg]
        unfold q
        split
        · push_cast; norm_num
        · split
          · rw [Nat.cast_sub ha]; norm_num
          · simp
  · let base : ℕ := ∑ i : Fin (d + 1), i.val * a
    obtain ⟨S, hSc, hp⟩ := two_parities hd (by omega : 0 < r) (by omega : r ≤ d) base
    let q : Fin (d + 1) → ℕ := fun i => a + if i ∈ S then 1 else 0
    refine ⟨q, ?_, ?_, ?_⟩
    · simp only [q, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, Nat.mul_one,
        hSc]
      change (d + 1) * a + r = n
      exact hdecomp.symm
    · simp only [q, Nat.mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero]
      rwa [← sum_filter, filter_mem_eq_inter, univ_inter]
    · intro i
      let f : ℝ := (r : ℝ) / (d + 1 : ℕ)
      have hf0 : 0 ≤ f := hfrac0
      have hf1 : f ≤ 1 := hfrac1
      rw [havg]
      change |(q i : ℝ) - ((a : ℝ) + f)| ≤ 1
      unfold q
      split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith only [hf0, hf1]

end IrregularRegular
