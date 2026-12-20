/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.FerrersSlots
public import LeanPool.FonDerFlaass.MultipleOfThree.FerrersNesting

/-! # Ferrers Internal -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf
variable {V : Type}

open scoped Classical in
/-- The vertices strictly later than `a` in the given indexing. -/
def fAhead (A : Finset V) (idx : V → ℕ) (a : V) : Finset V :=
  A.filter fun b => idx a < idx b

open scoped Classical in
/-- The vertices strictly earlier than `a` in the given indexing. -/
def fBehind (A : Finset V) (idx : V → ℕ) (a : V) : Finset V :=
  A.filter fun b => idx b < idx a

open scoped Classical in
/-- Count the undirected neighbours of `a` that appear later in the given indexing. -/
def fLate (G : V → V → Prop) (A : Finset V) (idx : V → ℕ) (a : V) : ℤ :=
  deg (adj G) (fAhead A idx a) a

open scoped Classical in
/-- Count the out-neighbours of `a` that appear later in the given indexing. -/
def fLateOut (G : V → V → Prop) (A : Finset V) (idx : V → ℕ) (a : V) : ℤ :=
  deg G (fAhead A idx a) a

open scoped Classical in
/-- Count the out-neighbours of `a` that appear earlier in the given indexing. -/
def fEarlyOut (G : V → V → Prop) (A : Finset V) (idx : V → ℕ) (a : V) : ℤ :=
  deg G (fBehind A idx a) a

open scoped Classical in
theorem ferrers_deg_split (G : V → V → Prop) (A : Finset V) (idx : V → ℕ)
    (ho : oriented G) (hidx : Set.InjOn idx (A : Set V)) (a : V) (ha : a ∈ A) :
    deg G A a = fLateOut G A idx a + fEarlyOut G A idx a := by
  simp only [fLateOut, fEarlyOut, fAhead, fBehind, deg]
  simp only [sum_filter, ←sum_add_distrib]
  apply sum_congr rfl
  intro b hb
  rcases lt_trichotomy (idx a) (idx b) with h | h | h
  · simp [h, not_lt_of_ge (le_of_lt h)]
  · have hab : a = b := hidx ha hb h
    subst b
    simp [bit, ho.1]
  · simp [h, not_lt_of_ge (le_of_lt h)]

open scoped Classical in
theorem ferrers_arc_cost {V : Type} (G : V → V → Prop) (A : Finset V)
    (idx : V → ℕ) (x H : V → ℤ) (c : ℤ) (ho : oriented G)
    (hidx : Set.InjOn idx (A : Set V)) (hc : 0 ≤ c) (hx : ∀ a ∈ A, 0 ≤ x a)
    (hmono : ∀ a ∈ A, ∀ b ∈ A, idx a < idx b → x a ≤ H b) :
    (∑ a ∈ A, ((fLate G A idx a) * min (x a) c +
        (fLateOut G A idx a) * max 0 (c - x a) +
        (fEarlyOut G A idx a) * max 0 (c - H a))) ≤ c * arcs G A := by
  have hs : (∑ a ∈ A, (fLate G A idx a) * min (x a) c) =
      ∑ a ∈ A, ∑ b ∈ A, ((if idx a < idx b then bit (G a b) * min (x a) c else 0)+
        (if idx b < idx a then bit (G a b) * min (x b) c else 0)) := by
    have hswap : (∑ a ∈ A, ∑ b ∈ A,
        if idx a < idx b then bit (G b a) * min (x a) c else 0) =
      (∑ a ∈ A, ∑ b ∈ A,
        if idx b < idx a then bit (G a b) * min (x b) c else 0) := sum_comm
    simp only [fLate, fAhead, deg, sum_filter, sum_mul, bit_adj ho, sum_add_distrib, add_mul,
      ite_mul, zero_mul]
    rw [hswap]
  have hs1 : (∑ a ∈ A, (fLateOut G A idx a) * max 0 (c - x a)) =
      ∑ a ∈ A, ∑ b ∈ A, if idx a < idx b then bit (G a b) * max 0 (c - x a) else 0 := by
    simp only [fLateOut, fAhead, deg, sum_filter, sum_mul, ite_mul, zero_mul]
  have hs2 : (∑ a ∈ A, (fEarlyOut G A idx a) * max 0 (c - H a)) =
      ∑ a ∈ A, ∑ b ∈ A, if idx b < idx a then bit (G a b) * max 0 (c - H a) else 0 := by
    simp only [fEarlyOut, fBehind, deg, sum_filter, sum_mul, ite_mul, zero_mul]
  rw [sum_add_distrib, sum_add_distrib, hs, hs1, hs2]
  unfold arcs deg
  simp only [←sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro a ha
  apply sum_le_sum
  intro b hb
  rw [mul_comm c]
  rcases lt_trichotomy (idx a) (idx b) with hh | hh | hh
  · simp only [hh, ite_true, not_lt_of_ge (le_of_lt hh), ite_false, add_zero]
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (ferrers_slot_arc_bound c (x a) (x a) hc (hx _ ha) le_rfl)
      (bit_nonneg _)
  · have hab : a = b := hidx ha hb hh
    subst b
    simp [bit, ho.1]
  · simp only [hh, ite_true, not_lt_of_ge (le_of_lt hh), ite_false, zero_add, add_zero]
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left
      (ferrers_slot_arc_bound c (x b) (H a) hc (hx _ hb) (hmono _ hb _ ha hh))
      (bit_nonneg _)

end Fdf
