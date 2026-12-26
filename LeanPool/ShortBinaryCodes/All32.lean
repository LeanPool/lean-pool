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

public import LeanPool.ShortBinaryCodes.ClassSize32
public import LeanPool.ShortBinaryCodes.ParentBound32
public import LeanPool.ShortBinaryCodes.Short19Elementary
public import LeanPool.ShortBinaryCodes.Puncture32
public import LeanPool.ShortBinaryCodes.Example19

/-! No distance distribution is assumed on the eleven-dimensional side.
The length-19 obstruction is sharp even without an even-weight restriction. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Parent32
open Sharp32 Finset
noncomputable section

open scoped Classical in
theorem short_optimal :
    (∀ C : Space 19, (∀ x : C, x ≠ 0 → 6 ≤ wt x.val) →
      Module.finrank (ZMod 2) C ≤ 9) ∧
    ∃ C : Space 19, (∀ x : C, x ≠ 0 → 6 ≤ wt x.val) ∧
      Module.finrank (ZMod 2) C = 9 ∧ (∃ x : C, wt x.val = 6) := by
  refine ⟨?_,Example19.attain⟩
  intro C hc
  by_contra! big
  obtain ⟨E,he,hr⟩ := restrict (k := 10) C big
  refine forbid_any_19 Shorten.even_impossible E ?_ hr
  intro x hx
  apply hc ⟨x.val,he x.property⟩
  intro e
  exact hx (Subtype.ext (congrArg (fun y : C => y.val) e))

open scoped Classical in
theorem forced (D : Space 32) (hd : ∀ x : D, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) D = 11) :
    ExtendedAllowed D := from_gaps D hd hk (excluded_of_19 Shorten.even_impossible D hd hk)

open scoped Classical in
/-- Both optimal parameters and both classes under the sole distance hypothesis.
The two parent witnesses have exact minimum distance twelve. -/
theorem optimal_parents :
    (∀ D : Space 32, (∀ x : D, x ≠ 0 → 12 ≤ wt x.val) →
      Module.finrank (ZMod 2) D ≤ 11) ∧
    ∃ R : Fin 2 → Space 32,
      (∀ i, (∀ x : R i, x ≠ 0 → 12 ≤ wt x.val) ∧
        Module.finrank (ZMod 2) (R i) = 11 ∧ (∃ x : R i, wt x.val = 12)) ∧
      (∀ i j, Equivalent (R i) (R j) → i = j) ∧
      ∀ D : Space 32, (∀ x : D, x ≠ 0 → 12 ≤ wt x.val) →
        Module.finrank (ZMod 2) D = 11 → ∃! i, Equivalent D (R i) := by
  obtain ⟨A,B,ha,ka,hb,kb,neq,cover⟩ := two_parents
  let R : Fin 2 → Space 32 := fun i => if i = 0 then A else B
  have ra : R 0 = A := rfl
  have rb : R 1 = B := rfl
  have sep (i j : Fin 2) (h : Equivalent (R i) (R j)) : i = j := by
    have ij : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases ij i with rfl|rfl <;> rcases ij j with rfl|rfl
    · rfl
    · exact (neq h).elim
    · exact (neq h.symm).elim
    · rfl
  refine ⟨upper_from forced,R,?_,sep,?_⟩
  · intro i
    have spec : ExtendedAllowed (R i) ∧ Module.finrank (ZMod 2) (R i) = 11 := by
      have hi : i = 0 ∨ i = 1 := (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) i
      rcases hi with rfl | rfl
      · exact ⟨ha,ka⟩
      · exact ⟨hb,kb⟩
    refine ⟨distance _ spec.1,spec.2,?_⟩
    let : Fintype (R i) := Fintype.ofFinite (R i)
    have pos : 0 < countAt (R i) 12 := by
      rw [(extended_spectrum _ spec.1 spec.2).2.1]
      decide
    obtain ⟨x,hx⟩ := card_pos.mp pos
    exact ⟨x,(mem_filter.mp hx).2⟩
  intro D hd hk
  have ex : ∃ i, Equivalent D (R i) := by
    rcases cover D (forced D hd hk) hk with h|h
    · exact ⟨0,by rw [ra]; exact h⟩
    · exact ⟨1,by rw [rb]; exact h⟩
  obtain ⟨i,hi⟩ := ex
  exact ⟨i,hi,fun j hj => sep j i (hj.symm.trans hi)⟩

end
end LeanPool.ShortBinaryCodes.General.Parent32
