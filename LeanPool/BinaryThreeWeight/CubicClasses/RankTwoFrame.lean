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

public import LeanPool.BinaryThreeWeight.CubicClasses.PairFrame

/-! The orthogonal nonzero offset pair in rank two gives one template. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Bias Eight

open scoped Classical in
theorem rank_two_basis {A : Mat} {l m : Dual} {v : Tri}
    (dim : Fintype.card (LinearMap.ker A) = 2)
    (inc : LinearMap.ker A ≤ LinearMap.ker l)
    (hl : l ≠ 0) (hm : m ≠ 0) (hv : A v = m) (lv : l v = 0) :
    ∃ L R : Tri ≃ₗ[B] Tri, ∀ x y,
      l (L x) = x.1 ∧ m (R y) = y.2.1 ∧
      A (L x) (R y) = x.1*y.1 + x.2.1*y.2.1 := by
  obtain ⟨u,hu⟩ := unit_at hl
  have : Nontrivial (LinearMap.ker A) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w,hw⟩ := exists_ne (0 : LinearMap.ker A)
  have aw : A w=0 := w.property
  have lw : l w=0 := inc w.property
  have nz : A u≠0 := by
    intro h
    have a : l u=0 := inc h
    exact one_ne_zero (hu.symm.trans a)
  have diff : A u≠m := by
    intro h
    have t : l (u+v)=0 := inc (by rw [LinearMap.mem_ker,map_add,h,hv,twice])
    rw [map_add,hu,lv,add_zero] at t
    exact one_ne_zero t
  obtain ⟨L,hL⟩ := frame l A u v w hu lv lw (by rwa [hv]) aw
    (fun e => hw (Subtype.ext e))
  obtain ⟨R,hR⟩ := pair_frame nz hm diff
  refine ⟨L,R,fun x y => ?_⟩
  simp only [hL,map_add,map_smul,hu,lv,lw,hv,aw,LinearMap.add_apply,
    LinearMap.smul_apply,(hR y).1,(hR y).2,smul_eq_mul]
  simp

theorem keep_pole (L : Tri ≃ₗ[B] Tri) (x : Tri) : pole (L x) = pole x := by
  simp [pole]

open scoped Classical in
theorem rank_two_template {A : Mat} {l m : Dual} {v : Tri}
    (dim : Fintype.card (LinearMap.ker A) = 2)
    (inc : LinearMap.ker A ≤ LinearMap.ker l)
    (hl : l ≠ 0) (hm : m ≠ 0) (hv : A v = m) (lv : l v = 0) :
    ∃ L R : Tri ≃ₗ[B] Tri, ∀ x y,
      pole (L x) * pole (R y) = pole x * pole y ∧
      A (L x) (R y) + (l (L x) + m (R y)) =
        x.1*y.1 + x.2.1*y.2.1 + (x.1 + y.2.1) := by
  obtain ⟨L,R,h⟩ := rank_two_basis dim inc hl hm hv lv
  refine ⟨L,R,fun x y => ?_⟩
  obtain ⟨a,b,c⟩ := h x y
  rw [keep_pole,keep_pole,a,b,c]
  exact ⟨rfl,rfl⟩

end LeanPool.BinaryThreeWeight.Unrestricted.Four
