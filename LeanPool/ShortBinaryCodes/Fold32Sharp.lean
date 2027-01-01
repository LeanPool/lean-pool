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

public import LeanPool.ShortBinaryCodes.Fold32Shear

/-! Sharpness of the distance assumption and of the strict energy threshold.
Both boundary cases occur within projective codes of dimension ten.
-/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Fold32
open Finset Sharp32 Pin32
noncomputable section

open scoped Classical in
/-- One choice of a pair of positions gives a projective code at
distance exactly eleven and with minimum folded energy. -/
theorem shear_witness (C : Space 32) (ha : Allowed C)
    (k : Module.finrank (ZMod 2) C = 10) (pr : Projective C)
    (x : C) (hx : wt x.val = 12) :
    ∃ i j : Fin 32, i ≠ j ∧ Projective (C.map (shear i j)) ∧
      Module.finrank (ZMod 2) (C.map (shear i j)) = 10 ∧
      energy (C.map (shear i j)) = 31744 ∧
      (∀ y : C.map (shear i j), y ≠ 0 → 11 ≤ wt y.val) ∧
      ∃ y : C.map (shear i j), wt y.val = 11 := by
  have hp := (length32_pair_criterion C ha).mp k
  obtain ⟨i,j,ij,xi,xj,fresh⟩ := outside_sum hp x (r := 6) (s := 6) (by omega) (by decide)
  have pr' := shear_projective pr ij fresh
  have rank := (shear_rank C ij).trans k
  refine ⟨i,j,ij,pr',rank,?_,shear_lower ha i j,shear_drop x hx xi xj⟩
  apply (energy32_iff _).mpr
  refine ⟨rank,j,shear_parity ha ij,?_⟩
  intro a b lt same
  obtain ⟨y,ne⟩ := pr'.2 a b lt.ne
  exact (ne (same y)).elim

open scoped Classical in
/-- Even exact energy and projectivity do not force the distance
condition. The word of weight eleven also rules out the folded spectrum. -/
theorem distance_eleven_example :
    ∃ D : Space 32, Projective D ∧ Module.finrank (ZMod 2) D = 10 ∧
      energy D = 31744 ∧ (∀ y : D, y ≠ 0 → 11 ≤ wt y.val) ∧
      (∃ y : D, wt y.val = 11) ∧ ¬Collapsed D ∧ ¬Mark32.Family D := by
  obtain ⟨C,ha,k,pr,⟨x,hx⟩,_,_⟩ := Sharp32.optimal.2
  obtain ⟨i,j,_,p,r,en,low,⟨y,hy⟩⟩ := shear_witness C ha k pr x hx
  have ne : y ≠ 0 := by
    intro e
    rw [e] at hy
    simp [wt] at hy
  have no : ¬Mark32.Family (C.map (shear i j)) := by
    intro h
    have := h.1 y ne
    omega
  exact ⟨_,p,r,en,low,⟨y,hy⟩,fun c => no ((family_iff _).mpr ⟨r,c⟩),no⟩

open scoped Classical in
theorem projective_allowed_energy (C : Space 32) (ha : Allowed C)
    (k : Module.finrank (ZMod 2) C = 10) (pr : Projective C) :
    energy C = 33792 := by
  have p : pairs C = 0 := by
    unfold pairs
    apply sum_eq_zero
    intro i _
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨lt,eq⟩ := (mem_filter.mp hj).2
    obtain ⟨x,t⟩ := pr.2 i j lt.ne
    exact t (eq x)
  have q : parityCount C = 0 := by
    unfold parityCount
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro i hi
    have hi' := (mem_filter.mp hi).2
    obtain ⟨x,t⟩ := pr.1 i
    exact t ((hi' _ x.property).mpr (parity_of_allowed ha _ x.property))
  rw [energy_eq,p,q,k]
  decide

open scoped Classical in
/-- Replacing the strict energy threshold by a weak one gives a
false positive even among projective codes of distance exactly twelve. -/
theorem cutoff_example :
    ∃ C : Space 32, Projective C ∧ Module.finrank (ZMod 2) C = 10 ∧
      (∀ x : C, x ≠ 0 → 12 ≤ wt x.val) ∧ (∃ x : C, wt x.val = 12) ∧
      energy C = 33792 ∧ (∀ i, ¬uncovered C i) ∧ ¬Mark32.Family C := by
  obtain ⟨C,ha,k,pr,hx,_,_⟩ := Sharp32.optimal.2
  have d : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val := by
    intro x ne
    rcases ha x ne with h|h|h <;> omega
  have t := projective_allowed_energy C ha k pr
  have no : ¬Mark32.Family C := by
    intro h
    have := (family_iff_lt C d k).mp h
    omega
  exact ⟨C,pr,k,d,hx,t,fun i hi => no ⟨d,k,i,hi⟩,no⟩

end
end LeanPool.ShortBinaryCodes.General.Fold32
