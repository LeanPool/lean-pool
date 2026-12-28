/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexTop
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Changing at most two positions of an all-one coset representative

For an arbitrary flip set we compute each distance to the code exactly.
If there are at most two flips, only forms vanishing on the flips need
to be tested at the predicted boundary. A separate dimension argument
gives a close codeword whenever both finite sets have size below rank.
-/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {I : Type*} [Fintype I] {g : I → V}
variable {y : I → ZMod 2} {a : Form V} {F : Finset V} {q : ℕ}

omit [Fintype V] in
private theorem flip_spin_count (S : Finset V) (b : Form V) :
    ∑ x ∈ S, spin (b x) = (S.card : ℤ) - 2 * ((S.filter fun x => b x ≠ 0).card : ℤ) := by
  have step (x : V) : spin (b x) = 1 - 2 * (if b x ≠ 0 then 1 else 0) :=
    (by decide : ∀ u, spin u = 1 - 2 * (if u ≠ 0 then 1 else 0)) _
  simp_rw [step]
  rw [sum_sub_distrib, ← mul_sum, sum_boole]
  simp

open Classical in
/-- Each flipped coordinate reverses one character contribution. -/
theorem flip_sum (pg : projective g) (inc : F ⊆ univ.image g)
    (flip : ∀ i, y i = a (g i) ↔ g i ∈ F) (b : Form V) :
    2 * (distance g y (a + b) : ℤ) - Fintype.card I +
      (∑ x ∈ missing g, spin (b x)) + 1 + 2 * (∑ x ∈ F, spin (b x)) =
    ∑ x, spin (b x) := by
  have step (i : I) : -spin (y i) * spin ((a + b) (g i)) =
      spin (b (g i)) - 2 * (if g i ∈ F then spin (b (g i)) else 0) := by
    rw [LinearMap.add_apply]
    by_cases h : g i ∈ F
    · rw [ite_eq_left h, (flip i).mpr h]
      exact (by decide : ∀ u v, -spin u * spin (u + v) = spin v - 2 * spin v) _ _
    · rw [ite_eq_right h, mul_zero, sub_zero]
      exact (by decide : ∀ x u v, x ≠ u → -spin x * spin (u + v) = spin v)
        _ _ _ (mt (flip i).mp h)
  have sumF : (∑ i, if g i ∈ F then spin (b (g i)) else 0) = ∑ x ∈ F, spin (b x) := by
    calc
      _ = ∑ x ∈ univ.image g, if x ∈ F then spin (b x) else 0 :=
        (sum_image pg.2.injOn).symm
      _ = _ := by rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr inc]
  rw [← count_sign, ← projective_sum pg b]
  simp_rw [step]
  rw [sum_sub_distrib, ← mul_sum, sumF]
  ring

omit [Fintype V] in
open Classical in
/-- The reference form contributes the complementary distance. -/
theorem flip_center [Finite V] (pg : projective g) (inc : F ⊆ univ.image g)
    (flip : ∀ i, y i = a (g i) ↔ g i ∈ F) :
    distance g y a + F.card = Fintype.card I := by
  let _ := Fintype.ofFinite V
  have d := flip_sum pg inc flip 0
  rw [← projective_sum pg 0] at d
  simp at d
  omega

open Classical in
/-- The exact distance for every other form. The identity uses natural
numbers without truncating the decrement from the flips. -/
theorem flip_distance (pg : projective g) (len : (missing g).card + 1 + 2 * q = Fintype.card I)
    (inc : F ⊆ univ.image g) (flip : ∀ i, y i = a (g i) ↔ g i ∈ F)
    {b : Form V} (ne : b ≠ 0) :
    distance g y (a + b) + F.card =
      q + ((missing g).filter fun x => b x ≠ 0).card + 2 * (F.filter fun x => b x ≠ 0).card := by
  have d := flip_sum pg inc flip b
  rw [spin_sum b ne, flip_spin_count, flip_spin_count] at d
  omega

omit [Fintype V] in
private theorem flip_vacant {b : Form V} (vac : ∀ x ∈ F, b x = 0) :
    (F.filter fun x => b x ≠ 0).card = 0 := by
  rw [filter_eq_empty_iff.mpr (fun x hx h => h (vac x hx)), card_empty]

open Classical in
/-- For at most two flips, the only potentially obstructing nonzero
forms are those that vanish on all the flipped points. -/
theorem flip_reaches_iff (pg : projective g)
    (len : (missing g).card + 1 + 2 * q = Fintype.card I)
    (inc : F ⊆ univ.image g) (small : F.card ≤ 2)
    (flip : ∀ i, y i = a (g i) ↔ g i ∈ F) :
    reaches g q y ↔
      ∀ b : Form V, b ≠ 0 → (∀ x ∈ F, b x = 0) →
        F.card ≤ ((missing g).filter fun x => b x ≠ 0).card := by
  constructor
  · intro far b ne vac
    have d := flip_distance pg len inc flip ne
    rw [flip_vacant vac] at d
    have lower := far (a + b)
    omega
  · intro test c
    by_cases same : a + c = 0
    · have e : c = a := by
        calc
          _ = a + (a + c) := by rw [← add_assoc, add_own, zero_add]
          _ = _ := by rw [same, add_zero]
      rw [e]
      have p := flip_center pg inc flip
      omega
    · have d := flip_distance pg len inc flip same
      rw [← add_assoc, add_own, zero_add] at d
      by_cases vac : ∀ x ∈ F, (a + c) x = 0
      · have h := test _ same vac
        omega
      · push Not at vac
        obtain ⟨x, hx, h⟩ := vac
        have p : 0 < (F.filter fun v => (a + c) v ≠ 0).card :=
          card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, h⟩⟩
        omega

omit [Fintype V] in
/-- A nonzero form annihilating fewer points than the ambient rank. -/
theorem flip_annihilator {S : Finset V}
    (small : S.card < Module.finrank (ZMod 2) V) :
    ∃ b : Form V, b ≠ 0 ∧ ∀ x ∈ S, b x = 0 := by
  let U := Submodule.span (ZMod 2) (↑S : Set V)
  have dim : Module.finrank (ZMod 2) U ≤ S.card := finrank_span_finset_le_card _
  have lt : U < ⊤ := lt_of_le_of_ne le_top (by
    intro h
    rw [h, finrank_top] at dim
    omega)
  obtain ⟨b, ne, zero⟩ := Submodule.exists_le_ker_of_lt_top U lt
  exact ⟨b, ne, fun _ hx => zero (Submodule.subset_span hx)⟩

omit [Fintype V] in
/-- We can annihilate the flips and all but at most as many punctures.
Both sets need only be individually smaller than the rank. -/
theorem flip_sparse_witness {T : Finset V}
    (fewT : T.card < Module.finrank (ZMod 2) V)
    (fewF : F.card < Module.finrank (ZMod 2) V) :
    ∃ b : Form V, b ≠ 0 ∧ (∀ x ∈ F, b x = 0) ∧
      (T.filter fun x => b x ≠ 0).card ≤ F.card := by
  classical
  obtain ⟨U, sub, sz⟩ := exists_subset_card_eq (Nat.sub_le T.card F.card)
  have small : (U ∪ F).card < Module.finrank (ZMod 2) V :=
    (card_union_le U F).trans_lt (by omega)
  obtain ⟨b, ne, zero⟩ := flip_annihilator small
  refine ⟨b, ne, fun _ hx => zero _ (mem_union.mpr (Or.inr hx)), ?_⟩
  calc
    _ ≤ (T \ U).card := by
      apply card_le_card
      intro x hx
      obtain ⟨ht, nz⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨ht, fun hu => nz (zero _ (mem_union.mpr (Or.inl hu)))⟩
    _ = T.card - U.card := card_sdiff_of_subset sub
    _ ≤ F.card := by omega

open Classical in
/-- No word with fewer than rank many flips can have distance above q
if there are also fewer than rank many punctures. -/
theorem flip_close (pg : projective g)
    (len : (missing g).card + 1 + 2 * q = Fintype.card I)
    (inc : F ⊆ univ.image g) (flip : ∀ i, y i = a (g i) ↔ g i ∈ F)
    (fewT : (missing g).card < Module.finrank (ZMod 2) V)
    (fewF : F.card < Module.finrank (ZMod 2) V) :
    ∃ b : Form V, b ≠ 0 ∧ (∀ x ∈ F, b x = 0) ∧ distance g y (a + b) ≤ q := by
  obtain ⟨b, ne, vac, short⟩ := flip_sparse_witness fewT fewF
  have d := flip_distance pg len inc flip ne
  rw [flip_vacant vac] at d
  exact ⟨b, ne, vac, by omega⟩

open Classical in
/-- The threshold case with rank r and r−1 missing points. -/
theorem flip_close_threshold (pg : projective g) {r : ℕ}
    (rank : Module.finrank (ZMod 2) V = r) (hr : 4 ≤ r) (omitted : (missing g).card = r - 1)
    (len : (missing g).card + 1 + 2 * q = Fintype.card I)
    (inc : F ⊆ univ.image g) (small : F.card ≤ 2)
    (flip : ∀ i, y i = a (g i) ↔ g i ∈ F) :
    ∃ c : Form V, distance g y c ≤ q := by
  obtain ⟨b, _, _, h⟩ := flip_close pg len inc flip (by omega) (by omega)
  exact ⟨a + b, h⟩

open Classical in
/-- The reduction to at most two flips needs to be supplied separately. -/
theorem radius_of_two_flips (pg : projective g)
    (len : (missing g).card + 1 + 2 * q = Fintype.card I)
    (fewT : (missing g).card < Module.finrank (ZMod 2) V)
    (rank : 3 ≤ Module.finrank (ZMod 2) V)
    (block : ∀ y, reaches g q y → ∃ (a : Form V) (F : Finset V),
      F ⊆ univ.image g ∧ F.card ≤ 2 ∧ ∀ i, y i = a (g i) ↔ g i ∈ F) :
    radius g q := by
  refine ⟨?_, _, opposite_reaches pg (all_one_opposite g) (by omega)⟩
  intro y
  by_contra! out
  obtain ⟨a, F, inc, small, flip⟩ := block y (fun c => (out c).le)
  obtain ⟨b, _, _, h⟩ := flip_close pg len inc flip fewT (by omega)
  exact (out (a + b)).not_ge h

end
end ThreeWeight.General.IntegralWalsh
