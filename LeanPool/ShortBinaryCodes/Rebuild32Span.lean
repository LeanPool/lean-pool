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

public import LeanPool.ShortBinaryCodes.Rebuild32SpanSlice
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! In the uncovered family, the words of minimum weight generate exactly
the even subcode. A repeated marker causes no change to this statement. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32 Bisect32 Mark32
noncomputable section

open scoped Classical in
/-- The words of weight twelve in the given code. -/
def low (C : Space 32) : Set W := {w | w ∈ C ∧ wt w = 12}

open scoped Classical in
/-- A form on C vanishing on the minimum words is zero or the marked bit. -/
theorem annihilator_low (C : Space 32) (h : Family C) (i : Fin 32) (hi : uncovered C i)
    (g : Form C) : (∀ x : C, wt x.val = 12 → g x = 0) ↔
      g = 0 ∨ g = coordinate C i := by
  constructor
  · intro kill
    let F := (clear i).comp C.subtype
    let D := F.range
    have inj : Function.Injective F := fun x y t =>
      Subtype.ext (clear_inj C h.1 i _ x.property _ y.property t)
    let e : C ≃ₗ[B] D := LinearEquiv.ofInjective F inj
    have good : Allowed D := by
      unfold D F
      rw [LinearMap.range_comp,Submodule.range_subtype]
      exact allowed_clear C h.1 h.2.1 i hi
    have rank : Module.finrank B D = 10 := e.finrank_eq.symm.trans h.2.1
    let f := coordinate C i
    have slice (x : D) (hw : wt x.val = 12) (hz : f (e.symm x) = 0) :
        g (e.symm x) = 0 := by
      apply kill
      have v : clear i (e.symm x).val = x.val :=
        congrArg (fun y : D => y.val) (e.apply_symm_apply x)
      change (e.symm x).val i = 0 at hz
      rw [wt_puncture i,ite_eq_left hz,zero_add,← wt_clear,v,hw]
    rcases slice_vanish good rank (f.comp e.symm.toLinearMap) (g.comp e.symm.toLinearMap)
        slice with a|a
    · left
      apply LinearMap.ext
      intro x
      have b := DFunLike.congr_fun a (e x)
      change g (e.symm (e x)) = 0 at b
      rwa [e.symm_apply_apply] at b
    · right
      apply LinearMap.ext
      intro x
      have b := DFunLike.congr_fun a (e x)
      change g (e.symm (e x)) = f (e.symm (e x)) at b
      rwa [e.symm_apply_apply] at b
  · rintro (rfl|rfl) x hx
    · rfl
    · exact hi _ x.property hx

open scoped Classical in
theorem span_low_at (C : Space 32) (h : Family C) (i : Fin 32) (hi : uncovered C i) :
    ∀ w : W, w ∈ Submodule.span B (low C) ↔ w ∈ C ∧ w i = 0 := by
  have sub : Submodule.span B (low C) ≤ C :=
    Submodule.span_le.mpr (fun _ hw => hw.1)
  let proj : W →ₗ[B] B := LinearMap.proj i
  have zero : Submodule.span B (low C) ≤ proj.ker :=
    Submodule.span_le.mpr (fun w hw => LinearMap.mem_ker.mpr (hi w hw.1 hw.2))
  intro w
  constructor
  · intro hw
    exact ⟨sub hw,zero hw⟩
  rintro ⟨hw,hz⟩
  by_contra no
  obtain ⟨g,ne,kg⟩ := Submodule.exists_le_ker_of_notMem no
  have kill (x : C) (t : wt x.val = 12) : (g.comp C.subtype) x = 0 := by
    have a : x.val ∈ low C := ⟨x.property,t⟩
    exact kg (Submodule.subset_span a)
  rcases (annihilator_low C h i hi _).mp kill with a|a
  · exact ne (DFunLike.congr_fun a ⟨w,hw⟩)
  · exact ne ((DFunLike.congr_fun a ⟨w,hw⟩).trans hz)

open scoped Classical in
theorem span_low (C : Space 32) (h : Family C) :
    ∀ w : W, w ∈ Submodule.span B (low C) ↔ w ∈ C ∧ wt w % 2 = 0 := by
  obtain ⟨i,hi⟩ := h.2.2
  intro w
  rw [span_low_at C h i hi]
  exact and_congr_right (fun hw => (uncovered_iff C h.1 h.2.1 i).mp hi w hw)

theorem span_low_zero (C : Space 32) (h : Family C) (z : ZeroCol C) :
    Submodule.span B (low C) = C := by
  obtain ⟨i,hi⟩ := z
  ext w
  rw [span_low_at C h i (fun x hx _ => hi x hx)]
  exact ⟨And.left,fun hw => ⟨hw,hi w hw⟩⟩

open scoped Classical in
theorem finrank_span_low_nozero (C : Space 32) (h : Family C) (nz : ¬ ZeroCol C) :
    Module.finrank B (Submodule.span B (low C)) = 9 := by
  obtain ⟨i,hi⟩ := h.2.2
  have eq : Submodule.span B (low C) = (coordinate C i).ker.map C.subtype := by
    ext w
    rw [span_low_at C h i hi]
    constructor
    · rintro ⟨hw,hz⟩
      exact ⟨⟨w,hw⟩,hz,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
  have ne : ∃ x : C, x.val i ≠ 0 := by
    by_contra! a
    exact nz ⟨i,fun w hw => a ⟨w,hw⟩⟩
  obtain ⟨x,hx⟩ := ne
  have onto : (coordinate C i).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro b
    rcases Class32.bit b with rfl|rfl
    · exact ⟨0,map_zero _⟩
    · exact ⟨x,(Class32.bit _).resolve_left hx⟩
  have q := (coordinate C i).finrank_range_add_finrank_ker
  rw [onto,finrank_top,Module.finrank_self,h.2.1] at q
  rw [eq,Submodule.finrank_map_subtype_eq]
  exact Nat.add_left_cancel (show 1 + Module.finrank B (coordinate C i).ker = 1 + 9 from q)

open scoped Classical in
theorem finrank_span_low (C : Space 32) (h : Family C) :
    Module.finrank B (Submodule.span B (low C)) = if ZeroCol C then 10 else 9 := by
  split
  · rename_i z
    rw [span_low_zero C h z,h.2.1]
  · exact finrank_span_low_nozero C h (by assumption)

end
end LeanPool.ShortBinaryCodes.General.Rebuild32
