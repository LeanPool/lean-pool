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

public import LeanPool.ShortBinaryCodes.Rebuild32Diagram

/-! Every optimal parent of the closed span can be lifted back to an
actual code with exactly the given minimum words. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32
open Sharp32 Sharp32.Orbit32 Sep32 Pin32 Bisect32 Mark32
noncomputable section

open Mass32 Deep32 Peer32
variable {C E U V : Space 32} {i j : Fin 32} {p : P}

open scoped Classical in
theorem zero_parent (c : Family C) (a : uncovered C i) (z : ZeroCol C) :
    closure C = lift C i := by
  apply Submodule.eq_of_le_of_finrank_eq (closure_le c a)
  have b : ones ∉ EvenPart C := by
    intro h
    exact one_ne_zero ((span_low_at C c i a ones).mp h).2
  rw [closure,extension_finrank _ b,EvenPart,span_low_zero C c z,c.2.1,(opt c a).2]

open scoped Classical in
theorem extra (c : Family C) (a : uncovered C i) (v : Optimal V)
    (l : closure C ≤ V) (ne : V ≠ lift C i) :
    ¬ ZeroCol C ∧ ∃ w : W, w ∈ V ∧ w ∉ closure C ∧ w i = 0 := by
  have f : ¬ V ≤ closure C := by
    intro k
    exact ne (Submodule.eq_of_le_of_finrank_eq (k.trans (closure_le c a))
      (v.2.trans (opt c a).2.symm))
  refine ⟨fun z => ne (Submodule.eq_of_le_of_finrank_eq
    (show lift C i ≤ V by rw [← zero_parent c a z]; exact l)
    ((opt c a).2.trans v.2.symm)).symm,?_⟩
  obtain ⟨w,b,d⟩ : ∃ w ∈ V, w ∉ closure C := by
    by_contra! h
    exact f (fun {w} => h w)
  rcases Class32.bit (w i) with u|u
  · exact ⟨w,b,d,u⟩
  refine ⟨w + ones,V.add_mem b v.one,fun h => d ?_,?_⟩
  · have q := (closure C).add_mem h (ones_mem_extension _)
    rw [add_assoc,Class32.cancelFun,add_zero] at q
    exact q
  change w i + 1 = 0
  rw [u]
  decide

open scoped Classical in
/-- Replace the entry at the specified coordinate by one. -/
def raise (i : Fin 32) (w : W) : W := fun j => if j = i then 1 else w j

open scoped Classical in
theorem raise_self (i : Fin 32) (w : W) : raise i w i = 1 := ite_eq_left rfl

open scoped Classical in
theorem clear_raise {w : W} (z : w i = 0) : clear i (raise i w) = w := by
  funext j
  by_cases h : j = i
  · rw [h,clear_self,z]
  rw [clear_other h,raise,ite_eq_right h]

open scoped Classical in
theorem heavy_add (c : Family C) (a : uncovered C i) (v : Optimal V) (l : closure C ≤ V)
    {w : W} (hw : w ∈ V) (ho : w ∉ closure C) (z : w i = 0) (x : EvenPart C) :
    13 ≤ wt (x.val + raise i w) := by
  have k := ((span_low_at C c i a x.val).mp x.property).2
  have f := far_of_parent l v.1 w hw ho
  have g : 12 ≤ wt (x.val + w) := (dist_ge _ _ _).mp f ⟨_,le_extension _ x.property⟩
  have n : (x.val + raise i w) i ≠ 0 := by
    rw [Pi.add_apply,k,raise_self,zero_add]; exact one_ne_zero
  rw [wt_puncture i,ite_eq_right n,← wt_clear,map_add,clear_at k,clear_raise z]
  omega

open scoped Classical in
theorem insert_dichotomy {y w : W} (hw : w ∈ insertWord U y) :
    w ∈ U ∨ ∃ x : U, x.val + y = w := by
  obtain ⟨x,hx,b,hb,e⟩ := Submodule.mem_sup.mp hw
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hb
  rcases Class32.bit t with rfl|rfl
  · rw [zero_smul,add_zero] at e
    exact Or.inl (e ▸ hx)
  rw [one_smul] at e
  exact Or.inr ⟨⟨x,hx⟩,e⟩

end
end LeanPool.ShortBinaryCodes.General.Rebuild32
