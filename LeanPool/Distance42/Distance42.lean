/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.Distance42.FourBound
public import LeanPool.Distance42.FourSharp
public import LeanPool.Distance42.SixSharp
public import LeanPool.Distance42.Sharp42
public import LeanPool.Distance42.Delta42
public import LeanPool.Distance42.Polar42
public import LeanPool.Distance42.QuadraticSmall
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Removing divisibility from the length 42 frequency spectrum

A nonzero residue of the weight modulo two, or of the half-weight modulo
two, would use almost all of the excess left by six words of weight 28.
The remaining positive mass would be too small to meet the slice congruences.
-/

@[expose] public section
namespace FlatGap
open Finset FlatMoments
noncomputable section

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))
    (hd : Fintype.card V = 64) (hw : ∀ v, v ≠ 0 → 20 ≤ weight i v)

open scoped Classical in
/-- Excess over weight twenty after deducting the weight-28 and parity contributions. -/
private def residue (q : V → ZMod 2) (l : ℕ) (x : V) : ℕ :=
  weight i x - 20 - (if weight i x = 28 then 8 else 0) - (if q x ≠ 0 then l else 0)

open scoped Classical in
omit [Fintype V] in
private theorem account (q : V → ZMod 2) (l : ℕ)
    (ge : ∀ x, q x ≠ 0 → weight i x ≠ 28 ∧ l ≤ weight i x - 20) (S : Finset V) :
    (∑ x ∈ S, (weight i x - 20)) =
      8 * (S.filter fun x => weight i x = 28).card +
      l * (S.filter fun x => q x ≠ 0).card + ∑ x ∈ S, residue i q l x := by
  rw [card_filter, card_filter, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold residue
  by_cases hx : q x ≠ 0
  · obtain ⟨hne,hlo⟩ := ge x hx
    simp only [ite_eq_right hne, ite_eq_left hx, mul_one, mul_zero]
    omega
  · by_cases he : weight i x = 28 <;> simp [hx, he]

open scoped Classical in
include hd hw in
private theorem exhaust (ht : 6 ≤ count i 28) (q : V → ZMod 2) (l : ℕ)
    (ge : ∀ x, q x ≠ 0 → weight i x ≠ 28 ∧ l ≤ weight i x - 20)
    (mass : l * (univ.filter fun x => q x ≠ 0).card = 32)
    (cuts : ∀ a : V →ₗ[ZMod 2] ZMod 2,
      8 ∣ l * (univ.filter fun x => q x ≠ 0 ∧ a x ≠ 0).card) : False := by
  have bal := excess_total i hd hw
  rw [account i q l ge univ, mass] at bal
  unfold count at ht
  have small : (∑ x, residue i q l x) = 4 := by omega
  have zero (x : V) : residue i q l x = 0 := by
    by_cases hx : x = 0
    · simp [hx, residue, weight]
    have hy := hw x hx
    unfold weight at hy
    obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < (univ.filter fun j => i j x ≠ 0).card)
    let S := univ.filter fun y => i j y ≠ 0
    have slice := excess_slice i hd hw (i j)
    rw [← sum_filter, account i q l ge S] at slice
    have eq : (S.filter fun y => q y ≠ 0) = (univ.filter fun y => q y ≠ 0 ∧ i j y ≠ 0) := by
      ext y
      simp [S, and_comm]
    rw [eq] at slice
    have htiny : (∑ y ∈ S, residue i q l y) ≤ 4 := by
      rw [← small]
      exact sum_le_sum_of_subset (filter_subset _ _)
    have hinc : residue i q l x ≤ ∑ y ∈ S, residue i q l y :=
      single_le_sum (f := residue i q l) (fun _ _ => Nat.zero_le _) (mem_filter.mpr
        ⟨mem_univ _, (mem_filter.mp hj).2⟩)
    have := cuts (i j)
    omega
  simp only [zero, sum_const_zero] at small
  contradiction

open scoped Classical in
include hd hw in
theorem forced_divisibility (ht : 6 ≤ count i 28) : ∀ v, 4 ∣ weight i v := by
  obtain ⟨a,ha⟩ := weight_parity i
  have he : ∀ v, 2 ∣ weight i v := by
    intro v
    rw [← ZMod.natCast_eq_zero_iff, ha]
    by_contra hv
    have hn : a ≠ 0 := by intro e; exact hv (by simp [e])
    apply exhaust i hd hw ht a 1 _ (by rw [linear_support hd a hn]) (by
      intro b; rw [one_mul]; exact linear_joint hd a b)
    intro x hx
    rw [← ha, Ne, ZMod.natCast_eq_zero_iff] at hx
    have hx0 : x ≠ 0 := by intro e; apply hx; simp [e,weight]
    have := hw x hx0
    omega
  let q : V → ZMod 2 := fun x => ↑(weight i x / 2)
  have ge (x : V) (hx : q x ≠ 0) : weight i x ≠ 28 ∧ 2 ≤ weight i x - 20 := by
    change ((weight i x / 2 : ℕ) : ZMod 2) ≠ 0 at hx
    rw [Ne, ZMod.natCast_eq_zero_iff] at hx
    have hx0 : x ≠ 0 := by intro e; apply hx; simp [e,weight]
    have := hw x hx0
    have := he x
    omega
  have all : ∀ x, q x = 0 := by
    intro v
    by_contra hv
    have bal := excess_total i hd hw
    rw [account i q 2 ge univ] at bal
    have small : (univ.filter fun x => q x ≠ 0).card ≤ 18 := by
      unfold count at ht
      omega
    obtain ⟨sz, div⟩ := quadratic_small hd q (half_quadratic i he) ⟨v, hv⟩ small
    apply exhaust i hd hw ht q 2 ge (by rw [sz]) (by
      intro b; have := div b; omega)
  intro v
  have qv := all v
  change ((weight i v / 2 : ℕ) : ZMod 2) = 0 at qv
  rw [ZMod.natCast_eq_zero_iff] at qv
  have := he v
  omega

open scoped Classical in
include hd hw in
theorem six_force_three_weights (ht : 6 ≤ count i 28) (v : V) (hv : v ≠ 0) :
    weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28 := by
  have d := forced_divisibility i hd hw ht v
  have lo := hw v hv
  have hi : weight i v < 32 := by
    by_contra! h
    exact (by omega : ¬count i 28 ≤ 4) (high_weight_four i hw v h)
  omega

open scoped Classical in
include hd hw in
theorem rigidity (ht : 6 ≤ count i 28) :
    (∀ j, i j ≠ 0) ∧ count i 20 = 49 ∧ count i 24 = 7 ∧ count i 28 = 7 ∧
    (∀ v, v ≠ 0 → weight i v = 20 ∨ weight i v = 24 ∨ weight i v = 28) := by
  have w := six_force_three_weights i hd hw ht
  have supp := auto_support i hd w
  obtain ⟨gap, _, central⟩ := upper i hd supp w
  have total : count i 20 + count i 24 + count i 28 + 1 = 64 := by
    have unit : (univ.filter fun x : V => x = 0).card = 1 := by
      rw [show (univ.filter fun v : V => v = 0) = {0} by ext v; simp, card_singleton]
    have partition (x : V) :
        (if weight i x = 20 then 1 else 0 : ℕ) + (if weight i x = 24 then 1 else 0) +
        (if weight i x = 28 then 1 else 0) + (if x = 0 then 1 else 0) = 1 := by
      by_cases h : x = 0
      · simp [h,weight]
      rcases w x h with e|e|e <;> simp [e,h]
    unfold count
    rw [← unit, card_filter, card_filter, card_filter, card_filter,
        ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, sum_congr rfl
          (fun x _ => partition x)]
    simp [hd]
  exact ⟨supp, by omega, by omega, by omega, w⟩

open scoped Classical in
theorem distance_spectrum (t : ℕ) :
    (∃ i : Fin 42 → ((Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      (∀ v, v ≠ 0 → 20 ≤ weight i v) ∧ count i 28 = t) ↔ t ≤ 5 ∨ t = 7 := by
  constructor
  · rintro ⟨i, hw, rfl⟩
    by_cases h : 6 ≤ count i 28
    · have hd : Fintype.card (Fin 6 → ZMod 2) = 64 := by
        rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
        rfl
      exact (weight_spectrum _).mp ⟨i, six_force_three_weights i hd hw h, rfl⟩
    exact .inl (by omega)
  · intro ht
    obtain ⟨i, hw, rfl⟩ := (weight_spectrum t).mpr ht
    refine ⟨i, ?_, rfl⟩
    intro v hv
    specialize hw v hv
    omega

end
end FlatGap
