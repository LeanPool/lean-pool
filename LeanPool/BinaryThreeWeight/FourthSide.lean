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

public import LeanPool.BinaryThreeWeight.GetFrame
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.Ring

/-! The exceptional slice is fixed up to a linear character by cubicity. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Eight
open Finset Bias Slice

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
variable {g : V → ℤ} {a b l : Frequency} {u p q : V}
variable {e : X × Y ≃+ subgroup a b l} {A C : X → ℤ} {B D : Y → ℤ}

theorem Frame.fourth (h : Frame g u e p q A B C D) (s : Spectrum g) :
    ∃ r : Frequency, ∀ i j, g (embed e (i,j)) =
      -first i j * mixed A B i j * mixed C D i j * bitSign (r (embed e (i,j))) := by
  obtain ⟨f,pm,add,eq⟩ := s.cubic p q
  obtain ⟨r,hr⟩ := char_form (s:=f) ⟨pm,add⟩
  have origin : ((0 : X), (0 : Y)) = 0 := rfl
  have m : g p = -1 := by
    simpa [origin, first, pole] using h.main 0 0
  have n : g q = 1 := by
    simpa [origin, mixed, pole, h.chA.ch.zero, h.chB.ch.zero] using h.side 0 0
  have k : g (p + q) = 1 := by
    simpa [origin, mixed, pole, h.chC.ch.zero, h.chD.ch.zero] using h.last 0 0
  have z : diff (diff g p) q 0 = -1 := by
    simp only [diff,zero_add,s.zero,m,n,add_comm q p,k]; decide
  refine ⟨r,fun i j => ?_⟩
  let t := embed e (i,j)
  specialize eq t
  rw [z,hr,diff,diff,diff,add_comm t p,add_comm t q,add_right_comm q t p,add_comm q p] at eq
  rw [← h.main,← h.side,← h.last]
  change g t = -g (p+t) * g (q+t) * g (p+q+t) * bitSign (r t)
  rcases s.pm (p+t) with h|h <;> rcases s.pm (q+t) with j|j <;>
    rcases s.pm (p+q+t) with k|k <;> rw [h,j,k] at eq ⊢ <;> omega

open scoped Classical in
/-- The sign on each of the four pieces indexed by the first two binary coefficients. -/
noncomputable def pattern (A C : X → ℤ) (B D : Y → ℤ) (t : Space X Y) : ℤ :=
  let x := t.1.1
  let y := t.1.2
  if t.2.1 = 0 then
    if t.2.2.1 = 0 then -first x y * mixed A B x y * mixed C D x y * bitSign t.2.2.2
    else mixed A B x y
  else if t.2.2.1 = 0 then first x y else mixed C D x y

/-- The involution adding the frequency of the embedded point to the last bit. -/
def shear (e : X × Y ≃+ subgroup a b l) (r : Frequency) : Space X Y ≃+ Space X Y :=
  let f (t : Space X Y) := (t.1,t.2.1,t.2.2.1,r (embed e t.1) + t.2.2.2)
  have inv (t : Space X Y) : f (f t) = t := by
    dsimp [f]
    rw [← add_assoc,show ∀ i : Slice.Bit, i+i=0 by decide,zero_add]
  { toFun := f
    invFun := f
    left_inv := inv
    right_inv := inv
    map_add' := by
      intro t v
      simp only [f,Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk]
      rw [add_add_add_comm (r _)] }

open scoped Classical in
theorem Frame.uniform (h : Frame g u e p q A B C D) (s : Spectrum g)
    (plane : PlaneData g u a b) [Fintype X] [Fintype Y]
    (n : Fintype.card X = 8) (m : Fintype.card Y = 8) :
    ∃ E : Space X Y ≃+ V, ∀ t, g (E t) = pattern A C B D t := by
  obtain ⟨r,hr⟩ := h.fourth s
  refine ⟨(shear e r).trans (basisEquiv e h.basis n m),?_⟩
  rintro ⟨⟨x,y⟩,i,j,k⟩
  let v := embed e (x,y)
  change g (v + i • p + j • q + (r v + k) • u) = _
  rcases bit_cases i with rfl|rfl <;> rcases bit_cases j with rfl|rfl <;>
    simp only [pattern,zero_smul,one_smul,add_zero,ite_true,one_ne_zero,ite_false]
  · have aux (c : Slice.Bit) : g (v+c • u) = g v * bitSign c := by
      rcases bit_cases c with rfl|rfl
      · simp [bitSign]
      have t := toggle s plane v
      rw [show tag a b v = 0 from embed_tag e _,ite_eq_left rfl] at t
      rw [one_smul,show bitSign 1 = -1 by decide,mul_neg_one]; omega
    rw [aux,show g v = _ from hr x y,
        show bitSign (r v+k) = bitSign (r v) * bitSign k from sign_add _ _]
    have sq : bitSign (r v) * bitSign (r v) = 1 := (by decide : ∀ a, bitSign a * bitSign a = 1) _
    generalize -first x y * mixed A B x y * mixed C D x y = c
    change c * bitSign (r v) * (bitSign (r v) * bitSign k) = _
    rw [← mul_assoc _ _ (bitSign k),mul_assoc c,sq,mul_one]
  · rw [shift_ok s plane _ (by
      rw [tag_add,show tag a b v = 0 from embed_tag e _,zero_add]
      exact h.basis.nq),
      add_comm v q]
    exact h.side x y
  · rw [shift_ok s plane _ (by
      rw [tag_add,show tag a b v = 0 from embed_tag e _,zero_add]
      exact h.basis.np),
      add_comm v p]
    exact h.main x y
  rw [shift_ok s plane _ (by
    rw [tag_add,tag_add,show tag a b v = 0 from embed_tag e _,zero_add]
    exact tag_indep _ _ h.basis.np h.basis.nq h.basis.npq),add_assoc,add_comm v]
  exact h.last x y

end LeanPool.BinaryThreeWeight.Unrestricted.Eight
