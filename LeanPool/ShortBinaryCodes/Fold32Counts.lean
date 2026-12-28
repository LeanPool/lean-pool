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
public import LeanPool.ShortBinaryCodes.Mark32Radius
import Mathlib.Tactic.NormNum

/-!
Recognition from a weight enumerator. The three folded counts use
exactly 1023 nonzero words. No prior distance or support restriction
is assumed in the converse.
-/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Fold32
open Finset Sharp32 Pin32 Bisect32
noncomputable section

variable (C : Space 32)

/-- Adjacent even and odd weights are counted together. -/
def Collapsed : Prop :=
  countAt C 12 + countAt C 13 = 310 ∧
  countAt C 16 + countAt C 17 = 527 ∧
  countAt C 20 + countAt C 21 = 186

theorem parity32 (k : Module.finrank (ZMod 2) C = 10) (h : energy C = 31744) :
    ∃ i, parityAt C i :=
  parity_of_lt C (by rw [h,k]; decide)

theorem collapsed_of_family (h : Mark32.Family C) : Collapsed C := by
  unfold Collapsed
  rcases inventory C h with ⟨_,g⟩ | ⟨_,g⟩ | ⟨_,_,g⟩ | ⟨_,_,g⟩ <;>
    unfold Counts at g <;> omega

/-- One of the six weights that contribute to the three folded frequencies. -/
private def InWindow (t : ℕ) : Prop :=
  t = 12 ∨ t = 13 ∨ t = 16 ∨ t = 17 ∨ t = 20 ∨ t = 21

open scoped Classical in
private theorem row (w : Fin 32 → ZMod 2) :
    bin 12 w + bin 13 w + bin 16 w + bin 17 w + bin 20 w + bin 21 w =
      if InWindow (wt w) then 1 else 0 := by
  by_cases h : InWindow (wt w)
  · rw [ite_eq_left h]
    rcases h with v|v|v|v|v|v <;> norm_num [bin,v]
  rw [ite_eq_right h]
  unfold InWindow at h
  simp only [not_or] at h
  obtain ⟨a,b,c,d,e,f⟩ := h
  simp [bin,a,b,c,d,e,f]

open scoped Classical in
private theorem accounted (k : Module.finrank (ZMod 2) C = 10) (h : Collapsed C)
    (x : C) (hx : x ≠ 0) : InWindow (wt x.val) := by
  let : Fintype C := Fintype.ofFinite C
  let s := univ.filter fun y : C => InWindow (wt y.val)
  have t : (∑ y : C, if InWindow (wt y.val) then (1 : ℤ) else 0) = 1023 := by
    simp only [← row,sum_add_distrib,bin_sum]
    unfold Collapsed at h
    omega
  have hsInt : (s.card : ℤ) = 1023 := by simpa [s] using t
  have hs : s.card = 1023 := by omega
  have all : s = univ.erase (0 : C) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      intro e
      have hw := (mem_filter.mp hy).2
      subst y
      simp [InWindow,wt] at hw
    · rw [card_erase_of_mem (mem_univ _),card_univ,
        Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, k, hs]
      decide
  have mem : x ∈ s := by rw [all]; exact mem_erase.mpr ⟨hx,mem_univ _⟩
  exact (mem_filter.mp mem).2

open scoped Classical in
theorem distance_of_collapsed (k : Module.finrank (ZMod 2) C = 10) (h : Collapsed C)
    (x : C) (hx : x ≠ 0) : 12 ≤ wt x.val := by
  have g := accounted C k h x hx
  unfold InWindow at g
  omega

open scoped Classical in
theorem energy_of_collapsed (k : Module.finrank (ZMod 2) C = 10)
    (h : Collapsed C) : energy C = 31744 := by
  let : Fintype C := Fintype.ofFinite C
  have sqrow (x : C) :
      (((32 : ℕ) : ℤ) - 2 * (wt x.val : ℤ) - (if wt x.val % 2 = 0 then 1 else -1)) ^ 2 =
      (if x = 0 then 961 else 0) + 49 * (bin 12 x.val + bin 13 x.val) +
      (bin 16 x.val + bin 17 x.val) + 81 * (bin 20 x.val + bin 21 x.val) := by
    by_cases hx : x = 0
    · subst x
      norm_num [bin,wt]
    rcases accounted C k h x hx with v|v|v|v|v|v <;> norm_num [hx,bin,v]
  unfold energy
  simp only [sqrow,sum_add_distrib,← mul_sum,bin_sum,sum_ite_eq',mem_univ,ite_true]
  unfold Collapsed at h
  omega

/-- A recognition theorem with no distance assumption on the right. -/
theorem family_iff : Mark32.Family C ↔ Module.finrank (ZMod 2) C = 10 ∧ Collapsed C := by
  refine ⟨fun h => ⟨h.2.1,collapsed_of_family C h⟩,?_⟩
  rintro ⟨k,h⟩
  obtain ⟨i,hi⟩ := parity32 C k (energy_of_collapsed C k h)
  exact ⟨distance_of_collapsed C k h,k,i,uncovered_of_parity hi⟩

open scoped Classical in
/-- In the distance-restricted class a single strict test suffices. -/
theorem family_iff_lt (d : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (k : Module.finrank (ZMod 2) C = 10) :
    Mark32.Family C ↔ energy C < 33792 := by
  constructor
  · intro h
    rw [energy_of_collapsed C k (collapsed_of_family C h)]
    decide
  · intro h
    obtain ⟨i,hi⟩ := parity_of_lt C (by rw [k]; exact h)
    exact ⟨d,k,i,uncovered_of_parity hi⟩

open scoped Classical in
theorem family_iff_energy (d : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (k : Module.finrank (ZMod 2) C = 10) :
    Mark32.Family C ↔ energy C = 31744 := by
  refine ⟨fun h => energy_of_collapsed C k (collapsed_of_family C h),fun h => ?_⟩
  exact (family_iff_lt C d k).mpr (by omega)

open scoped Classical in
theorem energy_gap (d : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (k : Module.finrank (ZMod 2) C = 10) :
    energy C = 31744 ∨ 33792 ≤ energy C := by
  rcases lt_or_ge (energy C) 33792 with a|a
  · exact Or.inl ((family_iff_energy C d k).mp ((family_iff_lt C d k).mpr a))
  · exact Or.inr a

end
end LeanPool.ShortBinaryCodes.General.Fold32
