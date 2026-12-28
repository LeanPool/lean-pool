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

public import LeanPool.ShortBinaryCodes.Fold32Moment

/-!
A lower bound for all binary codes. Equality means that one can
delete a parity coordinate and obtain pairwise distinct columns.
The remaining columns may include a single zero column.
-/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Fold32
open Finset
noncomputable section

variable {n : ℕ} (C : Space n)

/-- No equal pair remains after deletion of position i. -/
def SeparatedOff (i : Fin n) : Prop :=
  ∀ j k : Fin n, j < k → (∀ x : C, x.val j = x.val k) → j = i ∨ k = i

open scoped Classical in
/-- Increasing pairs of positions with equal coordinate functionals. -/
private def collisions : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 < p.2 ∧ ∀ x : C, x.val p.1 = x.val p.2

open scoped Classical in
private theorem collision_card : (collisions C).card = pairs C := by
  simp only [collisions, pairs, card_filter, Fintype.sum_prod_type]

open scoped Classical in
/-- An ordered pair with the smaller index first. -/
private def link (i j : Fin n) : Fin n × Fin n :=
  if i < j then (i,j) else (j,i)

open scoped Classical in
private theorem link_inj (i : Fin n) : Function.Injective (link i) := by
  intro j k he
  unfold link at he
  split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega

open scoped Classical in
/-- Pairs joining the chosen index to a distinct parity coordinate. -/
private def neighbours (i : Fin n) :=
  ((univ.filter (IsParity C)).erase i).image (link i)

open scoped Classical in
private theorem neighbour_card {i : Fin n} (hi : IsParity C i) :
    (neighbours C i).card = parityCount C - 1 := by
  have mem : i ∈ univ.filter (IsParity C) := mem_filter.mpr ⟨mem_univ _,hi⟩
  rw [neighbours,card_image_of_injective _ (link_inj i),card_erase_of_mem mem]
  rfl

open scoped Classical in
private theorem occur {i : Fin n} (hi : IsParity C i) : 0 < parityCount C :=
  card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

private theorem same {i j : Fin n} (hi : IsParity C i) :
    (∀ x : C, x.val i = x.val j) ↔ IsParity C j := by
  constructor
  · intro eq w hw
    have h : w i = w j := eq ⟨w,hw⟩
    rw [← h]
    exact hi _ hw
  · intro hj x
    exact (by decide : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b) _ _
      ((hi _ x.property).trans (hj _ x.property).symm)

open scoped Classical in
private theorem subset {i : Fin n} (hi : IsParity C i) :
    neighbours C i ⊆ collisions C := by
  intro p hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  obtain ⟨ne,h⟩ := mem_erase.mp hj
  have eq := (same C hi).mpr (mem_filter.mp h).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  unfold link
  split
  · exact ⟨by assumption,eq⟩
  · exact ⟨by simp only; omega,fun x => (eq x).symm⟩

open scoped Classical in
private theorem all_pairs {i : Fin n} (hi : IsParity C i) :
    collisions C ⊆ neighbours C i ↔ SeparatedOff C i := by
  constructor
  · intro h j k lt eq
    have mem : (j,k) ∈ collisions C := mem_filter.mpr ⟨mem_univ _,lt,eq⟩
    obtain ⟨m,_,he⟩ := mem_image.mp (h mem)
    unfold link at he
    split at he <;> simp only [Prod.mk.injEq] at he <;> omega
  · intro h p hp
    rcases p with ⟨j,k⟩
    obtain ⟨lt,eq⟩ := (mem_filter.mp hp).2
    change j < k at lt
    change ∀ x : C, x.val j = x.val k at eq
    rcases h j k lt eq with rfl | rfl
    · have hk := (same C hi).mp eq
      exact mem_image.mpr ⟨k,mem_erase.mpr ⟨lt.ne',mem_filter.mpr ⟨mem_univ _,hk⟩⟩,
        ite_eq_left lt⟩
    · have hj := (same C hi).mp (fun x => (eq x).symm)
      exact mem_image.mpr ⟨j,mem_erase.mpr ⟨lt.ne,mem_filter.mpr ⟨mem_univ _,hj⟩⟩,
        ite_eq_right (not_lt.mpr lt.le)⟩

open scoped Classical in
theorem parity_le : parityCount C ≤ pairs C + 1 := by
  by_cases pos : 0 < parityCount C
  · obtain ⟨i,h⟩ := card_pos.mp pos
    have hi := (mem_filter.mp h).2
    have le := card_le_card (subset C hi)
    rw [collision_card,neighbour_card C hi] at le
    omega
  · omega

open scoped Classical in
theorem saturated_iff :
    parityCount C = pairs C + 1 ↔ ∃ i, IsParity C i ∧ SeparatedOff C i := by
  constructor
  · intro e
    have pos : 0 < parityCount C := by omega
    obtain ⟨i,h⟩ := card_pos.mp pos
    have hi := (mem_filter.mp h).2
    refine ⟨i,hi,(all_pairs C hi).mp ?_⟩
    have eq := eq_of_subset_of_card_le (subset C hi) (by
      rw [collision_card,neighbour_card C hi,e]
      omega)
    exact eq.symm.subset
  · rintro ⟨i,hi,hs⟩
    have eq := Subset.antisymm (subset C hi) ((all_pairs C hi).mpr hs)
    have card := congrArg Finset.card eq
    rw [collision_card,neighbour_card C hi] at card
    have := occur C hi
    omega

theorem energy_lower :
    ((n : ℤ) - 1) * 2 ^ Module.finrank (ZMod 2) C ≤ energy C := by
  rw [energy_eq]
  have := parity_le C
  exact mul_le_mul_of_nonneg_right (by omega) (pow_nonneg (by decide) _)

open scoped Classical in
theorem energy_min_iff :
    energy C = ((n : ℤ) - 1) * 2 ^ Module.finrank (ZMod 2) C ↔
      ∃ i, IsParity C i ∧ SeparatedOff C i := by
  rw [← saturated_iff,energy_eq]
  constructor
  · intro h
    have eq := mul_right_cancel₀
      (pow_ne_zero (Module.finrank (ZMod 2) C) (by decide : (2 : ℤ) ≠ 0)) h
    omega
  · intro h
    congr 1
    omega

open scoped Classical in
theorem energy_lt_iff :
    energy C < ((n : ℤ) + 1) * 2 ^ Module.finrank (ZMod 2) C ↔
      ∃ i, IsParity C i ∧ SeparatedOff C i := by
  rw [← saturated_iff,energy_eq]
  have hp : 0 < (2 : ℤ) ^ Module.finrank (ZMod 2) C := pow_pos (by decide) _
  constructor
  · intro h
    have := parity_le C
    by_contra bad
    exact (not_le.mpr h) (mul_le_mul_of_nonneg_right (by omega) hp.le)
  · intro h
    exact mul_lt_mul_of_pos_right (by omega) hp

theorem energy_dichotomy :
    energy C = ((n : ℤ) - 1) * 2 ^ Module.finrank (ZMod 2) C ∨
    ((n : ℤ) + 1) * 2 ^ Module.finrank (ZMod 2) C ≤ energy C := by
  rcases lt_or_ge (energy C) (((n : ℤ) + 1) * 2 ^ Module.finrank (ZMod 2) C) with lt|ge
  · exact Or.inl ((energy_min_iff C).mpr ((energy_lt_iff C).mp lt))
  · exact Or.inr ge

open scoped Classical in
theorem parity_count_of_lt
    (h : energy C < ((n : ℤ) + 1) * 2 ^ Module.finrank (ZMod 2) C) :
    (parityCount C = 1 ∧ pairs C = 0) ∨ (parityCount C = 2 ∧ pairs C = 1) := by
  have pos := (energy_lt_iff C).mp h
  have eq := (saturated_iff C).mpr pos
  obtain ⟨i,hi,hs⟩ := pos
  have mem : i ∈ univ.filter (IsParity C) := mem_filter.mpr ⟨mem_univ _,hi⟩
  have card : ((univ.filter (IsParity C)).erase i).card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    obtain ⟨ji,jm⟩ := mem_erase.mp hj
    obtain ⟨ki,km⟩ := mem_erase.mp hk
    have matchCols := (same C (mem_filter.mp jm).2).mpr (mem_filter.mp km).2
    rcases lt_trichotomy j k with lt | e | gt
    · exact ((hs j k lt matchCols).elim ji ki).elim
    · exact e
    · exact ((hs k j gt (fun x => (matchCols x).symm)).elim ki ji).elim
  rw [card_erase_of_mem mem] at card
  change parityCount C - 1 ≤ 1 at card
  omega

end
end LeanPool.ShortBinaryCodes.General.Fold32
