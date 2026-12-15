/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/

/- Modified by Lean Pool contributors for integration. -/
module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

/-! # Binomial moments of a finite incidence system

Columns are indexed, so equal neighbourhoods may occur more than once.
The forbidden rectangle has a prescribed orientation.
-/

public section

open Finset

namespace Zarankiewicz

/-- The line through two consecutive points of a binomial coefficient sequence
lies below the whole sequence (in a subtraction-free form). -/
theorem choose_support (x k r : ℕ) :
    x * k.choose r + k.choose (r + 1) ≤
      x.choose (r + 1) + k * k.choose r := by
  rcases le_total k x with h | h
  · induction x, h using Nat.le_induction with
    | base => omega
    | succ x hx ih =>
      rw [Nat.succ_mul, Nat.choose_succ_succ']
      have := Nat.choose_le_choose r hx
      omega
  · suffices ∀ d, d ≤ k → (k - d) * k.choose r + k.choose (r + 1) ≤
        (k - d).choose (r + 1) + k * k.choose r by
      simpa [Nat.sub_sub_self h] using this (k - x) (Nat.sub_le ..)
    intro d
    induction d with
    | zero => simp [Nat.add_comm]
    | succ d ih =>
      intro hd
      have he : k - d = (k - (d + 1)) + 1 := by omega
      specialize ih (by omega)
      rw [he, Nat.succ_mul, Nat.choose_succ_succ'] at ih
      have := Nat.choose_le_choose r (Nat.sub_le k (d + 1))
      omega

variable {V I : Type*} [Fintype I] [DecidableEq V]

/-- A cap on the common-column count is equivalent to exclusion of an
all-ones rectangle on distinct rows and distinct columns. -/
theorem codegree_le_iff_no_rectangle (B : I → Finset V) (s l : ℕ) :
    (∀ A : Finset V, A.card = s → (univ.filter fun i => A ⊆ B i).card ≤ l) ↔
      ¬ ∃ (A : Finset V) (T : Finset I), A.card = s ∧ T.card = l + 1 ∧
        ∀ i ∈ T, A ⊆ B i := by
  constructor
  · rintro h ⟨A, T, hA, hT, hrect⟩
    have hsub : T ⊆ univ.filter fun i => A ⊆ B i :=
      fun i hi => mem_filter.mpr ⟨mem_univ i, hrect i hi⟩
    have := (card_le_card hsub).trans (h A hA)
    omega
  · intro h A hA
    by_contra! hlarge
    obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (show l + 1 ≤ _ from hlarge)
    exact h ⟨A, T, hA, hc, fun _ hi => (mem_filter.mp (hT hi)).2⟩

variable [Fintype V]

/-- Double-count pairs consisting of a column and an incident set of rows. -/
theorem sum_choose_eq_sum_codegrees (B : I → Finset V) (s : ℕ) :
    ∑ i, (B i).card.choose s =
      ∑ A ∈ (univ : Finset V).powersetCard s, (univ.filter fun i => A ⊆ B i).card := by
  have hf (i : I) : ((univ : Finset V).powersetCard s).bipartiteAbove
      (fun j A => A ⊆ B j) i = (B i).powersetCard s := by
    ext A
    simp [mem_powersetCard, and_comm]
  simpa only [hf, card_powersetCard, bipartiteBelow] using
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun i A => A ⊆ B i)
      (s := univ) (t := (univ : Finset V).powersetCard s)

/-- Roman's denominator-cleared inequality for an incidence matrix with a
forbidden rectangle on `r + 1` rows and `l + 1` columns. It holds for every
natural `k` and bounds the number of ones when `r ≤ k`. -/
theorem roman (B : I → Finset V) (k r l : ℕ)
    (h : ∀ A : Finset V, A.card = r + 1 → (univ.filter fun i => A ⊆ B i).card ≤ l) :
    (∑ i, (B i).card) * k.choose r + Fintype.card I * k.choose (r + 1) ≤
      (Fintype.card V).choose (r + 1) * l + Fintype.card I * (k * k.choose r) := by
  have h₁ := Finset.sum_le_sum (s := (univ : Finset I))
    (fun i _ => choose_support (B i).card k r)
  simp only [sum_add_distrib, ← sum_mul, sum_const, card_univ, Nat.nsmul_eq_mul] at h₁
  apply h₁.trans
  rw [Nat.mul_assoc]
  apply Nat.add_le_add_right
  rw [sum_choose_eq_sum_codegrees]
  exact (sum_le_sum (fun A hA => h A (mem_powersetCard.mp hA).2)).trans_eq
    (by simp)

end Zarankiewicz
