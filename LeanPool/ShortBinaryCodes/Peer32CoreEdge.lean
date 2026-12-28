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

public import LeanPool.ShortBinaryCodes.Peer32Core

/-! A transposition cuts the core in half. The equal-coordinate condition is intrinsic. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32
open Sep32 Group32 Sharp32
noncomputable section

open Finset
variable {D E : Space 32} {i j : I}

open scoped Classical in
theorem core_add {u v : W} (hu : u ∈ Core D) (hv : v ∈ Core D) : u + v ∈ Core D := by
  refine ⟨D.add_mem hu.1 hv.1,?_⟩
  intro p hp h2
  change (pull p u + pull p v = u + v) ∨ pull p u + pull p v = u + v + ones
  have a : pull p u = u ∨ pull p u = u + ones := hu.2 _ hp h2
  have b : pull p v = v ∨ pull p v = v + ones := hv.2 _ hp h2
  rcases a with h|h <;> rcases b with k|k <;> rw [h,k]
  · exact .inl rfl
  · exact .inr (add_assoc u v ones).symm
  · exact .inr (add_right_comm u ones v)
  · left
    rw [add_add_add_comm,Class32.cancelFun,add_zero]

open scoped Classical in
theorem core_separates (d : Optimal D) (ne : i ≠ j) :
    ∃ w ∈ Core D, w i ≠ w j := by
  by_contra h
  obtain ⟨p,hp⟩ := core_chart d
  apply ne
  apply p.symm.injective
  apply CodeFrame.separates
  intro w hw
  have u : (fun k => w (p.symm k)) ∈ Core D := by
    apply (hp _).mpr
    simpa only [Equiv.symm_apply_apply] using hw
  by_contra r
  exact h ⟨_,u,r⟩

open scoped Classical in
private theorem two (ne : i ≠ j) (w : W) (hn : w i ≠ w j) :
    wt (w + pull (Equiv.swap i j) w) = 2 := by
  have e : (univ.filter fun k => (w + pull (Equiv.swap i j) w) k ≠ 0) = {i,j} := by
    ext k
    simp only [mem_filter,mem_univ,true_and,Pi.add_apply,mem_insert,mem_singleton]
    change w k + w (Equiv.swap i j k) ≠ 0 ↔ k = i ∨ k = j
    have bit : ∀ x y : ZMod 2, x + y ≠ 0 ↔ x ≠ y := by decide +kernel
    by_cases hi : k = i
    · subst k; simp [bit,hn]
    by_cases hj : k = j
    · subst k; simp [bit,Ne.symm hn]
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj,bit]; simp [hi,hj]
  rw [wt,e,Finset.card_pair ne]

open scoped Classical in
theorem core_swap_iff (d : Optimal D) (ne : i ≠ j) (h : Carries D E (Equiv.swap i j))
    {w : W} (hw : w ∈ Core D) : w ∈ Core E ↔ w i = w j := by
  constructor
  · intro he
    by_contra hn
    have hr : Carries E D (Equiv.swap i j) := h.symm
    have mem : w + pull (Equiv.swap i j) w ∈ D := D.add_mem hw.1 ((hr w).mp he.1)
    have pos : w + pull (Equiv.swap i j) w ≠ 0 := by
      intro z
      have v := two ne w hn
      rw [z] at v
      simp [wt] at v
    have bound := d.1 ⟨_,mem⟩ (fun z => pos (congrArg (fun x : D => x.val) z))
    change 12 ≤ wt (w + pull (Equiv.swap i j) w) at bound
    rw [two ne w hn] at bound
    omega
  · intro eq
    have same : (fun k => w (Equiv.swap i j k)) = w := by
      funext k
      by_cases hi : k = i
      · subst k; rw [Equiv.swap_apply_left,eq]
      by_cases hj : k = j
      · subst k; rw [Equiv.swap_apply_right,eq]
      rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    exact same ▸ (core_move h w).mp hw

open scoped Classical in
theorem core_swap_size (d : Optimal D) (ne : i ≠ j) (h : Carries D E (Equiv.swap i j)) :
    Nat.card (Core D ∩ Core E : Set W) = 32 := by
  obtain ⟨w,hw,hwne⟩ := core_separates d ne
  let f : Core D → Core D := fun x => ⟨x.val + w,core_add x.property hw⟩
  have square : Function.Involutive f := by
    intro x
    apply Subtype.ext
    change x.val + w + w = x.val
    rw [add_assoc,Class32.cancelFun,add_zero]
  let P : Core D → Prop := fun x => x.val ∈ Core E
  have flip (x : Core D) : P x ↔ ¬ P (f x) := by
    unfold P
    rw [core_swap_iff d ne h x.property,core_swap_iff d ne h (f x).property]
    change x.val i = x.val j ↔ x.val i + w i ≠ x.val j + w j
    exact (by decide +kernel : ∀ a b c e : ZMod 2, c ≠ e → (a = b ↔ a+c ≠ b+e)) _ _ _ _ hwne
  have eq : Nat.card {x // P x} = Nat.card {x // ¬ P x} :=
    Nat.card_congr (Equiv.subtypeEquiv (Function.Involutive.toPerm f square) flip)
  have whole := Nat.card_congr (Equiv.sumCompl P)
  rw [Nat.card_sum, core_size d,← eq] at whole
  have half : Nat.card {x // P x} = Nat.card (Core D ∩ Core E : Set W) :=
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => x ∈ Core D)
      (fun x => x ∈ Core E))
  omega

end
end LeanPool.ShortBinaryCodes.General.Peer32
