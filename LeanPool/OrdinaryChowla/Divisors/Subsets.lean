/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Divisors.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Subsets -/

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

/-- Reciprocal of the product of the primes in a subset. -/
def weight (h : Finset ℕ) : ℝ := (↑(∏ p ∈ h, p) : ℝ)⁻¹

lemma weight_nonneg (h : Finset ℕ) : 0 ≤ weight h := by unfold weight; positivity

/-- Elementary symmetric sum of degree `m` in the reciprocal primes. -/
def elementary (S : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ h ∈ S.powersetCard m, weight h

lemma elementary_nonneg (S : Finset ℕ) (m : ℕ) : 0 ≤ elementary S m :=
  sum_nonneg fun _ _ => weight_nonneg _

@[simp] lemma elementary_zero (S : Finset ℕ) : elementary S 0 = 1 := by
  simp [elementary, weight]

/-- Remove one prime from each subset. The identity keeps both
the exact increment and the cost of avoiding repeated primes. -/
lemma elementary_recurrence (S : Finset ℕ) (m : ℕ) :
    ((m : ℝ) + 1) * elementary S (m + 1) =
      ∑ h ∈ S.powersetCard m, weight h * mass (S \ h) := by
  have hr : ((m : ℝ) + 1) * elementary S (m + 1) =
      ∑ h ∈ S.powersetCard (m + 1), ∑ _p ∈ h, weight h := by
    rw [elementary, mul_sum]
    refine sum_congr rfl fun h hh => ?_
    rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hh).2, Nat.cast_add, Nat.cast_one]
  rw [hr]
  simp only [mass, mul_sum]
  rw [sum_sigma' (σ := fun _ => ℕ) _ (fun h => h) (fun h _ => weight h),
      sum_sigma' (σ := fun _ => ℕ) _ (fun h => S \ h) (fun h p => weight h * (p : ℝ)⁻¹)]
  refine sum_bij' (fun x _ => ⟨x.1.erase x.2, x.2⟩) (fun x _ => ⟨insert x.2 x.1, x.2⟩)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨h, hp⟩ := mem_sigma.mp hx
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp h
    apply mem_sigma.mpr
    exact ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs,
      by rw [card_erase_of_mem hp, hc]; omega⟩, mem_sdiff.mpr ⟨hs hp, notMem_erase _ _⟩⟩
  · obtain ⟨h, hp⟩ := mem_sigma.mp hx
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp h
    obtain ⟨hp₁, hp₂⟩ := mem_sdiff.mp hp
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hp₁ hs,
      by rw [card_insert_of_notMem hp₂, hc]⟩, mem_insert_self ..⟩
  · obtain ⟨h, hp⟩ := mem_sigma.mp hx
    simp only [insert_erase hp]
  · obtain ⟨h, hp⟩ := mem_sigma.mp hx
    simp only [erase_insert (mem_sdiff.mp hp).2]
  · obtain ⟨h, hp⟩ := mem_sigma.mp hx
    dsimp only [weight]
    rw [← mul_prod_erase _ _ hp, Nat.cast_mul, mul_inv, mul_comm]

lemma elementary_bound_add (S : Finset ℕ) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    elementary S (m + j) ≤ elementary S m * (mass S / m) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih
      (div_nonneg (mass_nonneg _) (Nat.cast_nonneg _)))
    have hp : (0 : ℝ) < m := by exact_mod_cast hm
    rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm]
    have hi : (m : ℝ) ≤ ((m + j : ℕ) : ℝ) + 1 := by push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) j)]
    refine (mul_le_mul_of_nonneg_right hi (elementary_nonneg S (m + j + 1))).trans ?_
    rw [elementary_recurrence, elementary, sum_mul]
    refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg h)
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p _ _ => by positivity)

lemma elementary_lower (S : Finset ℕ) {m : ℕ} (hm : 0 < m)
    (hS : 2 ≤ mass S) (hp : ∀ p ∈ S, m ≤ p) :
    ((m : ℝ)⁻¹) ^ m ≤ elementary S m := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  suffices ∀ k : ℕ, k ≤ m → ((m : ℝ)⁻¹) ^ k ≤ elementary S k from this m le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : ((k : ℝ) + 1) ≤ m := by exact_mod_cast hk
    rw [pow_succ, ← div_eq_mul_inv, div_le_iff₀ hmr, mul_comm]
    refine (ih (by omega)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk' (elementary_nonneg S (k + 1)))
    rw [elementary_recurrence, elementary]
    refine sum_le_sum fun h hh => ?_
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hh
    have ha : mass h ≤ 1 := by
      refine (sum_le_card_nsmul h (fun p => (p : ℝ)⁻¹) ((m : ℝ)⁻¹)
        (fun p hph => ?_)).trans ?_
      · simpa using one_div_le_one_div_of_le hmr (show (m : ℝ) ≤
          p from by exact_mod_cast hp p (hs hph))
      · rw [nsmul_eq_mul, hc, ← div_eq_mul_inv, div_le_one hmr]
        exact_mod_cast (show k ≤ m by omega)
    have he : mass (S \ h) + mass h = mass S := sum_sdiff hs
    exact le_mul_of_one_le_right (weight_nonneg _) (by linarith)

end Chowla.Divisors
