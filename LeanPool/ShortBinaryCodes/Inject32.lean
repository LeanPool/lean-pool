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

public import LeanPool.ShortBinaryCodes.Grid32
import Mathlib.Tactic.FinCases

/-! Separate the projected columns and bound the weights of the associated rows. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Class32
open Finset Sharp32 Proj32
noncomputable section

variable {D : Space 32} {e : Frame} {p q : Fin 20 → Vec}

theorem heads_formula (hd : Good D) (hb : Blocks D e) (hp : First D e p) (hq : Second D e q)
    (x : D) : ∃ c : Bit, ∀ j,
    x.val (back e j) = dot (headsMap e x.val).1 (p j) + dot (headsMap e x.val).2.1 (q j) + c := by
  let u := (headsMap e x.val).1
  let v := (headsMap e x.val).2.1
  have h : Row D e (evenRow u) (evenRow v) (x.val ∘ back e) :=
    ⟨x,congrFun (heads (x:=x) hb).1,congrFun (heads (x:=x) hb).2,fun _ => rfl⟩
  have w := (hp.row u).add (hq.row v)
  rw [add_zero,zero_add] at w
  have r := h.add w
  rw [cancelFun,cancelFun] at r
  rcases residual hd hb.2.2 r with h₀|h₁
  · refine ⟨0, fun j => ?_⟩
    rw [add_zero]
    exact (sumzero _ _).mp (congrFun h₀ j)
  · refine ⟨1, fun j => ?_⟩
    have H : ∀ a b : ZMod 2, a+b=1 → a=b+1 := by decide
    exact H _ _ (congrFun h₁ j)

theorem right_inj (e : Frame) : Function.Injective (right e) := by
  intro u v h
  exact Sum.inl.inj (Sum.inr.inj (e.injective h))

theorem back_inj (e : Frame) : Function.Injective (back e) := by
  intro u v h
  exact Sum.inr.inj (Sum.inr.inj (e.injective h))

open scoped Classical in
theorem back_not_right (e : Frame) (i : Fin 20) (j : Fin 6) :
    back e i ≠ right e j := by
  intro h
  cases Sum.inr.inj (e.injective h)

open scoped Classical in
theorem check_bound (hd : Good D) {i j : Fin 20} (ij : i ≠ j) (S : Finset (Fin 6))
    (h : ∀ x : D, x.val (back e i) + x.val (back e j) = ∑ k ∈ S, x.val (right e k)) :
    4 ≤ S.card := by
  let T := S.image (right e)
  have ne : back e i ≠ back e j := (back_inj e).ne ij
  have out (k) : back e k ∉ T := by
    intro hk
    obtain ⟨l,_,hl⟩ := mem_image.mp hk
    exact back_not_right e k l hl.symm
  have hh : Check D (insert (back e i) (insert (back e j) T)) := by
    intro x
    rw [sum_insert (by simp [ne,out]),sum_insert (out j),← add_assoc,sumzero,h x]
    exact (sum_image (f := x.val) (right_inj e).injOn).symm
  have hv := check_min hd _ hh (insert_nonempty _ _)
  rw [card_insert_of_notMem (by simp [ne,out]),card_insert_of_notMem (out _),
    show T.card = S.card from card_image_of_injective _ (right_inj e)] at hv
  omega

open scoped Classical in
/-- A repeated outside column in the first projection would yield two
nonempty dual words whose total weight is only ten. -/
theorem injective_first (hd : Good D) (hb : Blocks D e) (hp : First D e p) :
    Function.Injective p := by
  obtain ⟨q,hq,_⟩ := (stars hd hb).2
  intro i j he
  by_contra ij
  let Y := univ.filter fun k => q i k + q j k ≠ 0
  let S := Y.image (Fin.castSucc : Fin 5 → Fin 6)
  have h (x : D) : x.val (back e i) + x.val (back e j) = ∑ k ∈ S, x.val (right e k) := by
    obtain ⟨c,hc⟩ := heads_formula hd hb hp hq x
    rw [hc i,hc j,he]
    have eq : ∀ a b d t : ZMod 2, a + b + t + (a + d + t) = b + d := by decide
    rw [eq]
    unfold S Y dot
    rw [sum_image (show Set.InjOn (Fin.castSucc : Fin 5 → Fin 6) _ from
       fun _ _ _ _ h => Fin.ext (congrArg (fun k : Fin 6 => k.val) h)),sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [← mul_add]
    change x.val (right e k.castSucc) * (q i k + q j k) = _
    rcases bit (q i k + q j k) with h|h <;> simp [h]
  have h' (x : D) : x.val (back e i) + x.val (back e j) = ∑ k ∈ Sᶜ, x.val (right e k) := by
    rw [h,← sumzero,sum_add_sum_compl]
    exact hb.2.1 x
  have u := check_bound hd ij S h
  have v := check_bound hd ij _ h'
  simp only [card_compl,Fintype.card_fin] at v
  omega

theorem row_bounds {x y : Half} {w : Tail} (hd : Good D) (hb : Row D e 0 0 full)
    (h : Row D e x y w) :
    (wt x + wt y = 2 → wt w = 10) ∧
    (wt x + wt y = 4 ∨ wt x + wt y = 8 → wt w = 8 ∨ wt w = 12) := by
  have h₁ := h.totals hd
  have h₂ := (h.add hb).totals hd
  have eq := wt_full w
  simp only [add_zero] at h₂
  constructor <;> intro hw <;> omega

theorem rows2 (hd : Good D) (hb : Blocks D e) (hp : First D e p) (u : Vec)
    (h : wt (evenRow u) = 2) : wt (fun j => dot u (p j)) = 10 :=
  (row_bounds hd hb.2.2 (hp.row u)).1 (by rw [wt_zero,h])

theorem rows4 (hd : Good D) (hb : Blocks D e) (hp : First D e p) (u : Vec)
    (h : wt (evenRow u) = 4) :
    wt (fun j => dot u (p j)) = 8 ∨ wt (fun j => dot u (p j)) = 12 :=
  (row_bounds hd hb.2.2 (hp.row u)).2 (.inl (by rw [wt_zero,h]))

end
end LeanPool.ShortBinaryCodes.General.Class32
