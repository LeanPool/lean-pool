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

public import LeanPool.ShortBinaryCodes.Rebuild32Edges

/-! Only the two type-2 columns yield the same minimum supports across
inequivalent codes. The comparison is by a permutation of positions. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32 Bisect32 Mark32
noncomputable section

open Mass32 Deep32 Peer32
variable {C E U V : Space 32} {i j : Fin 32} {p : P}

open scoped Classical in
/-- Equivalence of the weight-twelve systems under a coordinate permutation. -/
def Diagram (C E : Space 32) := ∃ p : P, ∀ w : W, w ∈ low C ↔ pull p w ∈ low E

theorem Diagram.same (e : Equivalent C E) : Diagram C E := by
  obtain ⟨p,hp⟩ := e
  exact ⟨p,fun w => and_congr (hp w) (by rw [pull_weight])⟩

theorem Diagram.trans (g : Diagram C E) (h : Diagram E U) : Diagram C U := by
  obtain ⟨p,hp⟩ := g
  obtain ⟨q,hq⟩ := h
  exact ⟨p*q,fun w => (hp w).trans (hq _)⟩

theorem Diagram.symm (g : Diagram C E) : Diagram E C := by
  obtain ⟨p,hp⟩ := g
  refine ⟨p.symm,fun w => ?_⟩
  have z := hp ((pull p).symm w)
  rw [LinearEquiv.apply_symm_apply] at z
  exact z.symm

open scoped Classical in
theorem Diagram.align (g : Diagram C E) :
    ∃ U, Equivalent C U ∧ low U = low E := by
  obtain ⟨p,hp⟩ := g
  refine ⟨acted C p,Peer32.same (act C p),?_⟩
  ext w
  obtain ⟨u,rfl⟩ := (pull p).surjective w
  exact ((show u ∈ low C ↔ pull p u ∈ low (acted C p) from
    and_congr (act C p u) (by rw [pull_weight])).symm).trans (hp u)

open scoped Classical in
theorem labelled_cross {x y : Idx} (e : Equivalent C (Mark32.rep x))
    (f : Equivalent E (Mark32.rep y)) (g : low C = low E) (ne : x ≠ y) :
    x.1 ≠ y.1 ∧ x.2 = 2 ∧ y.2 = 2 := by
  have c := carries_family e.symm (valid x)
  have k := carries_family f.symm (valid y)
  obtain ⟨i,hi⟩ := c.2.2
  have a := lift_side c hi x e
  have b := lift_side k (gap_low hi g) y f
  have d : ¬ Equivalent (lift C i) (lift E i) :=
    fun m => ne (Mark32.unique x y (e.symm.trans ((equivalent_when_same c k g hi m).trans f)))
  have t : x.1 ≠ y.1 := fun l => d (a.trans (by rw [l]; exact b.symm))
  refine ⟨t,?_⟩
  have pair : Diagram (Mark32.rep (x.1,2)) (Mark32.rep (y.1,2)) := by
    have ex : Diagram (Mark32.rep (false,2)) (Mark32.rep (true,2)) := across_two
    cases xx : x.1 <;> cases yy : y.1
    · exact (t (xx.trans yy.symm)).elim
    · exact ex
    · exact ex.symm
    · exact (t (xx.trans yy.symm)).elim
  obtain ⟨R,r,hr⟩ := pair.align
  have r₁ := carries_family r (valid _)
  have r₂ := valid (y.1,2)
  obtain ⟨j,hj⟩ := r₁.2.2
  have u := lift_side r₁ hj _ r.symm
  have v := lift_side r₂ (gap_low hj hr) _ (Equivalent.refl _)
  have w : ¬ Equivalent (lift R j) (lift (Mark32.rep (y.1,2)) j) :=
    fun l => t (sides _ _ (u.symm.trans (l.trans v)))
  obtain ⟨u₁,u₂⟩ := compare_split c k r₁ r₂ g hr hi hj d w (a.trans u.symm)
  have p := Mark32.unique x _ (e.symm.trans (u₁.trans r.symm))
  have q := Mark32.unique y _ (f.symm.trans u₂)
  exact ⟨congrArg Prod.snd p,congrArg Prod.snd q⟩

open scoped Classical in
theorem diagram_iff (x y : Idx) :
    Diagram (Mark32.rep x) (Mark32.rep y) ↔ x = y ∨ (x.2 = 2 ∧ y.2 = 2) := by
  constructor
  · intro h
    by_cases a : x = y
    · exact .inl a
    obtain ⟨U,u,v⟩ := h.align
    exact .inr (labelled_cross u.symm (Equivalent.refl _) v a).2
  rintro (rfl|⟨a,b⟩)
  · exact Diagram.same (Equivalent.refl _)
  obtain ⟨x,i⟩ := x
  obtain ⟨y,j⟩ := y
  change i = 2 at a
  change j = 2 at b
  subst i j
  have h : Diagram (Mark32.rep (false,2)) (Mark32.rep (true,2)) := across_two
  cases x <;> cases y
  · exact Diagram.same (Equivalent.refl _)
  · exact h
  · exact h.symm
  · exact Diagram.same (Equivalent.refl _)

end
end LeanPool.ShortBinaryCodes.General.Rebuild32
