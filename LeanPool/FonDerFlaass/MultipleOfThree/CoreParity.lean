/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.Basic

/-! # Core Parity -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf

variable {V : Type}

open scoped Classical in
/-- The indicator that an odd number of the three edge predicates holds. -/
def coreOddBit (p q r : Prop) : ℤ := bit ((p ↔ ¬ q) ↔ ¬ r)

open scoped Classical in
theorem coreOddBit_eq (p q r : Prop) :
    coreOddBit p q r = bit p + bit q + bit r -
      (2 * (bit p * bit q) + 2 * (bit p * bit r) + 2 * (bit q * bit r)) +
      4 * (bit p * bit q * bit r) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;>
    norm_num [coreOddBit, bit, hp, hq, hr]

open scoped Classical in
/-- The ordered sum of the odd-edge indicator on triples from the vertex set. -/
def coreOdd6 (R : V → V → Prop) (S : Finset V) : ℤ :=
  ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, coreOddBit (R u v) (R u w) (R v w)

open scoped Classical in
private theorem coreParitySymm {R : V → V → Prop} (hs : symm0 R) (u v : V) :
    bit (R u v) = bit (R v u) := by
  congr 1
  exact propext ⟨hs.2 u v, hs.2 v u⟩

open scoped Classical in
theorem coreOdd6_eq {R : V → V → Prop} (hs : symm0 R) (S : Finset V) :
    coreOdd6 R S = 3 * (S.card : ℤ) * arcs R S - 6 * squares R S + 4 * tri6 R S := by
  let q : ℤ := (S.card : ℤ) * arcs R S
  have h1 : (∑ u ∈ S, ∑ v ∈ S, ∑ _w ∈ S, bit (R u v)) = q := by
    simp only [sum_const, nsmul_eq_mul, ← mul_sum]
    rfl
  have h2 : (∑ u ∈ S, ∑ _v ∈ S, ∑ w ∈ S, bit (R u w)) = q := by
    simp only [sum_const, nsmul_eq_mul, ← mul_sum]
    rfl
  have h3' : (∑ _u ∈ S, ∑ v ∈ S, ∑ w ∈ S, bit (R v w)) = q := by
    simp only [sum_const, nsmul_eq_mul]
    rfl
  have h4 : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, bit (R u v) * bit (R u w)) =
      squares R S := by
    simp only [← mul_sum, ← sum_mul]
    unfold squares deg
    exact sum_congr rfl fun u _ => by ring
  have h5 : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, bit (R u v) * bit (R v w)) =
      squares R S := by
    calc
      _ = ∑ v ∈ S, ∑ u ∈ S, ∑ w ∈ S, bit (R u v) * bit (R v w) := sum_comm
      _ = ∑ v ∈ S, ∑ u ∈ S, ∑ w ∈ S, bit (R v u) * bit (R v w) :=
        sum_congr rfl fun v _ => sum_congr rfl fun u _ => sum_congr rfl fun w _ => by
          rw [coreParitySymm hs u v]
      _ = _ := h4
  have h6 : (∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, bit (R u w) * bit (R v w)) =
      squares R S := by
    calc
      _ = ∑ u ∈ S, ∑ w ∈ S, ∑ v ∈ S, bit (R u w) * bit (R v w) :=
        sum_congr rfl fun _ _ => sum_comm
      _ = ∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S, bit (R u w) * bit (R v w) := sum_comm
      _ = ∑ w ∈ S, ∑ u ∈ S, ∑ v ∈ S, bit (R w u) * bit (R w v) :=
        sum_congr rfl fun w _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
          rw [coreParitySymm hs u w, coreParitySymm hs v w]
      _ = _ := h4
  simp only [coreOdd6, coreOddBit_eq, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp only [← mul_sum] at h4 h5
  rw [h1, h2, h3', h4, h5, h6]
  change q + q + q - (2 * squares R S + 2 * squares R S + 2 * squares R S) +
    4 * tri6 R S = _
  unfold q
  ring

open scoped Classical in
theorem coreOddBit_twice (p q r : Prop) :
    coreOddBit (¬ p) (¬ q) r = coreOddBit p q r := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;>
    norm_num [coreOddBit, bit, hp, hq, hr]

open scoped Classical in
theorem coreOddBit_rotate (p q r : Prop) :
    coreOddBit p q r = coreOddBit q r p := by
  rw [coreOddBit_eq, coreOddBit_eq]
  ring

open scoped Classical in
theorem coreOddBit_flip_last (p q r : Prop) :
    coreOddBit p q r - coreOddBit p q (¬ r) =
      (2 * bit (p ↔ ¬ q) - 1) * (1 - 2 * bit r) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;>
    norm_num [coreOddBit, bit, hp, hq, hr]

end Fdf
