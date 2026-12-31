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

public import LeanPool.ShortBinaryCodes.Rebuild32Two
public import LeanPool.ShortBinaryCodes.Rebuild32Diagram

/-! The number of four-sets contained in exactly two minimum words
depends only on the unmarked family of minimum supports. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32.Q2
open Finset Sep32 Sharp32 Mass32
open Odd32 (I idx)
noncomputable section

open scoped Classical in
/-- The predicate counts words, not pairs of coordinates or ordered pairs of words. -/
def incidence (C : Space 32) (s : Finset I) : Prop :=
  ExactlyTwo (fun w => w ∈ low C ∧ ∀ i ∈ s, w i ≠ 0)

open scoped Classical in
/-- Number of four-sets appearing in exactly two minimum supports. -/
def statistic (C : Space 32) :=
  ((powersetCard 4 (univ : Finset I)).filter (incidence C)).card

theorem two_image {α β : Type} {P : α → Prop} {Q : β → Prop} (f : α → β)
    (forward : ∀ x, P x → Q (f x))
    (inj : ∀ x y, P x → P y → f x = f y → x = y)
    (surj : ∀ y, Q y → ∃ x, P x ∧ f x = y)
    (h : ExactlyTwo P) : ExactlyTwo Q := by
  obtain ⟨i,j,n,g⟩ := h
  have pi := (g i).mpr (Or.inl rfl)
  have pj := (g j).mpr (Or.inr rfl)
  refine ⟨f i,f j,fun a => n (inj _ _ pi pj a),fun y => ?_⟩
  constructor
  · intro b
    obtain ⟨x,hx,rfl⟩ := surj _ b
    exact ((g x).mp hx).imp (congrArg f) (congrArg f)
  rintro (rfl|rfl)
  · exact forward _ pi
  exact forward _ pj

theorem two_congr {α β : Type} {P : α → Prop} {Q : β → Prop} (f : α ≃ β)
    (e : ∀ x, P x ↔ Q (f x)) : ExactlyTwo P ↔ ExactlyTwo Q := by
  constructor
  · apply two_image f (fun x => (e x).mp) (fun _ _ _ _ h => f.injective h)
    exact fun y h => ⟨f.symm y,(e _).mpr (by simpa using h),f.apply_symm_apply y⟩
  apply two_image f.symm
    (fun y h => (e _).mpr (by simpa using h)) (fun _ _ _ _ h => f.symm.injective h)
  exact fun x h => ⟨f x,(e _).mp h,f.symm_apply_apply x⟩

open scoped Classical in
theorem incidence_align {C E : Space 32} (p : Sep32.P)
    (a : ∀ w : W, w ∈ low C ↔ pull p w ∈ low E) (s : Finset I) :
    incidence C (s.image p) ↔ incidence E s := by
  apply two_congr (pull p).toEquiv
  intro w
  refine and_congr (a w) ⟨?_,?_⟩
  · exact fun t j hj => t (p j) (mem_image_of_mem p hj)
  intro t j hj
  obtain ⟨i,b,rfl⟩ := mem_image.mp hj
  exact t i b

open scoped Classical in
private theorem mono {C E : Space 32} (e : Diagram C E) : statistic E ≤ statistic C := by
  obtain ⟨p,hp⟩ := e
  unfold statistic
  apply card_le_card_of_injOn (fun s => s.image p)
  · intro s hs
    obtain ⟨h4,b⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,(incidence_align p hp s).mpr b⟩
    rw [card_image_of_injective _ p.injective]
    exact (mem_powersetCard.mp h4).2
  intro s _ t _ h
  ext i
  have a : p i ∈ s.image p ↔ p i ∈ t.image p := iff_of_eq (congrArg (p i ∈ ·) h)
  simpa using a

theorem invariant {C E : Space 32} (h : Diagram C E) : statistic C = statistic E :=
  le_antisymm (mono h.symm) (mono h)

end
end LeanPool.ShortBinaryCodes.General.Rebuild32.Q2
