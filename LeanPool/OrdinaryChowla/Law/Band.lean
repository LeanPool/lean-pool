/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Products
public import LeanPool.OrdinaryChowla.Erase.Prime
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Prime bands and sliding words -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

open scoped BigOperators

/-- Primes in the dyadic interval `[P,2P)`. -/
def primes (P : ℕ) : Finset ℕ := (Ico P (2 * P)).filter Nat.Prime

theorem mem_primes {p P : ℕ} : p ∈ primes P ↔ (P ≤ p ∧ p < 2 * P) ∧ p.Prime := by
  simp [primes]

theorem bdd_expect {α : Type*} (s : Finset α) (F : α → Obs)
    (h : ∀ a ∈ s, Bdd (F a)) : Bdd fun X n => 𝔼 a ∈ s, F a X n := by
  simp only [expect_eq_sum_div_card, div_eq_mul_inv]
  exact (bdd_sum s F h).mul (bdd_const _)

theorem I_expect (u : Cut) (b : ℕ) {α : Type*} (s : Finset α) (F : α → Obs)
    (h : ∀ a ∈ s, Bdd (F a)) :
    I u b (fun X n => 𝔼 a ∈ s, F a X n) = 𝔼 a ∈ s, I u b (F a) := by
  simp only [expect_eq_sum_div_card, div_eq_mul_inv]
  rw [I_mul_const _ _ (bdd_sum s F h), I_sum u b s F h]

/-- Averaging fixed shifts of a bounded observation preserves its integral. -/
theorem I_average_shift {α : Type*} (u : Cut) (b : ℕ) {g : Obs}
    (hg : Bdd g) (s : Finset α) (hs : s.Nonempty) (v : α → ℕ) :
    I u b (fun X n => 𝔼 i ∈ s, g X (n + v i)) = I u b g := by
  rw [I_expect u b s (fun i X n => g X (n + v i)) (fun i _ => hg.comp (· + v i))]
  simp only [I_shift u b hg, expect_const hs]

/-- Average divisibility mark over the dyadic prime band. -/
def markMean (P : ℕ) : Obs :=
  fun _ n => 𝔼 p ∈ primes P, Erase.mark p n

/-- Mean cost of recovering `f` from the prime dilates of `C`. -/
def recoveryCost (u : Cut) (P : ℕ) (f C : Obs) : ℝ :=
  𝔼 p ∈ primes P, I u 2 (fun X n => |f X n - C X (p * n)|)

/-- Every consecutive length-`P` word of `C` belongs to the dictionary. -/
def Slides (P : ℕ) (C : Obs) (D : Finset (Fin P → ℝ)) : Prop :=
  ∀ X n, (fun i : Fin P => C X (n + i.val)) ∈ D

/-- Entry in the word of `C` starting at `n`. -/
def word (P : ℕ) (C : Obs) (X n : ℕ) (i : Fin P) : ℝ :=
  C X (n + i.val)

/-- Product of the shifted values of `C` along a progression of step `p`. -/
def step (s : Finset ℕ) (C : Obs) (p v : ℕ) : Obs :=
  fun X n => ∏ h ∈ s, C X (n + v + p * h)

/-- Truncated density correction for the dilation by `p`. -/
def factor (P p : ℕ) : Obs := fun X n => if n ≤ p * X then (P : ℝ) / p else 0

/-- Mean density-corrected product over primes and starting offsets. -/
def unmarked (P : ℕ) (s : Finset ℕ) (C : Obs) : Obs :=
  fun X n => 𝔼 p ∈ primes P, 𝔼 v ∈ range P, factor P p X n * step s C p v X n

/-- Mean density-corrected product with a divisibility mark on the starting point. -/
def marked (P : ℕ) (s : Finset ℕ) (C : Obs) : Obs :=
  fun X n => 𝔼 p ∈ primes P, 𝔼 v ∈ range P,
    Erase.mark p (n + v) * (factor P p X n * step s C p v X n)

variable {P p : ℕ} {C : Obs}

theorem UnitBound.step (hC : UnitBound C) (s : Finset ℕ) (p v : ℕ) :
    UnitBound (Law.step s C p v) := by
  intro X n
  simp only [Law.step, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hC _ _)

theorem unit_factor (hp : p ∈ primes P) : UnitBound (factor P p) := by
  obtain ⟨⟨h, _⟩, h'⟩ := mem_primes.mp hp
  intro X n
  unfold factor
  split
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (Nat.cast_le.mpr h) (Nat.cast_nonneg _)
  simp

theorem UnitBound.mul {f g : Obs} (hf : UnitBound f) (hg : UnitBound g) :
    UnitBound fun X n => f X n * g X n := by
  intro X n
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg X n)).trans (hf X n)

theorem bdd_mark (p v : ℕ) : Bdd (fun _ n => Erase.mark p (n + v)) := by
  refine ⟨p, fun X n => ?_⟩
  simp only [Erase.mark]
  split <;> simp

theorem reads_markMean (P : ℕ) : Reads ∅ (markMean P) := by
  unfold markMean
  simp only [expect_eq_sum_div_card]
  have h : Reads ∅ (fun _ n => ∑ p ∈ primes P, Erase.mark p n) := by
    apply Reads.sum (primes P) (F := fun p _ n => Erase.mark p n)
    intro p hp
    exact (Reads.const _).restrictDvd (mem_primes.mp hp).2.pos
  exact h.map (· / ((primes P).card : ℝ))

theorem markMean_nonneg (P X n : ℕ) : 0 ≤ markMean P X n :=
  expect_nonneg fun _ _ => Erase.mark_nonneg _ _

theorem markMean_bound (P X n : ℕ) : |markMean P X n| ≤ 2 * (P : ℝ) := by
  rw [abs_of_nonneg (markMean_nonneg P X n)]
  by_cases h : (primes P).Nonempty
  · refine (expect_le_expect (s := primes P) (f := fun p => Erase.mark p n)
      (g := fun _ => 2 * (P : ℝ)) ?_).trans_eq (expect_const h _)
    intro p hp
    have hp' := (mem_primes.mp hp).1.2.le
    unfold Erase.mark
    split
    · exact_mod_cast hp'
    positivity
  simp [markMean, not_nonempty_iff_eq_empty.mp h]

theorem bdd_unmarked (P : ℕ) (s : Finset ℕ) (hC : UnitBound C) :
    Bdd (unmarked P s C) :=
  bdd_expect _ _ fun p hp => bdd_expect _ _ fun v _ =>
    ((unit_factor hp).mul (hC.step s p v)).bdd

theorem bdd_marked (P : ℕ) (s : Finset ℕ) (hC : UnitBound C) :
    Bdd (marked P s C) :=
  bdd_expect _ _ fun p hp => bdd_expect _ _ fun v _ =>
    (bdd_mark p v).mul ((unit_factor hp).mul (hC.step s p v)).bdd

end Chowla.Law
