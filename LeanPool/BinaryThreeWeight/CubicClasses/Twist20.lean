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

public import LeanPool.BinaryThreeWeight.CubicClasses.SignedShapes

/-! There are at most three marked templates for the profile -36, -36, -20. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Bias Eight

theorem shape20 {q : Plane → ℤ} (quad : IsQuad q) (pm : IsSign q) (t : total q = -20) :
    ∃ (a b : Tri) (E : Change) (r : Fin 3), keeps E ∧
      ∀ z, shifted q a b (E z)=diag r z.1 z.2 := by
  obtain ⟨a,b,l,m,c,A,v,e,hv,inc,ty,hs⟩ := five_types quad pm (.inr (.inr t))
  rw [t] at hs
  have s := sign_options c
  have w (x y : Tri) : shifted q a b (x,y) =
      pole x * pole y * bitSign (A x y+(l x+m y)) * bitSign c := by
    change twist q (x+a) (y+b) = _
    rw [e,← add_assoc,sign_mul _ c,mul_assoc (pole x * pole y)]
  refine ⟨a,b,?_⟩
  unfold table at ty
  rcases ty with ⟨r,_⟩|⟨r,_⟩|⟨r,n,off⟩|⟨r,n,hl,hm,lv⟩|⟨r,n,h0,h1⟩
  · rw [r] at hs; omega
  · rw [r] at hs; omega
  · rw [r] at hs
    have hc : bitSign c= -1 := by omega
    rcases off with ⟨rfl,hm⟩|⟨hl,rfl⟩
    · obtain ⟨p,hp,eq⟩ := rank_one_right n hm hv
      obtain ⟨L,hL⟩ := single hp
      obtain ⟨R,hR⟩ := single hm
      refine ⟨swapAxes L R,0,keep_swap L R,fun z => ?_⟩
      change shifted q a b (L z.2,R z.1) = _
      rw [w,hc,eq,hL,hR,keep_pole,keep_pole]
      simp only [LinearMap.zero_apply,zero_add,mul_neg_one,diag]
      rw [mul_comm (pole z.2),mul_comm z.2.1]
    · obtain ⟨u,hu⟩ := unit_at hl
      obtain ⟨hp,eq⟩ := one_factor n inc hl hu
      obtain ⟨L,hL⟩ := single hl
      obtain ⟨R,hR⟩ := single hp
      refine ⟨axes L R,0,keep_axes L R,fun z => ?_⟩
      change shifted q a b (L z.1,R z.2) = _
      rw [w,hc,eq,hL,hR,keep_pole,keep_pole]
      simp [diag]
  · rw [r] at hs
    have hc : bitSign c= -1 := by omega
    obtain ⟨L,R,eq⟩ := rank_two_template n inc hl hm hv lv
    refine ⟨axes L R,1,keep_axes L R,fun z => ?_⟩
    change shifted q a b (L z.1,R z.2) = _
    rw [w,hc,(eq _ _).1,(eq _ _).2,mul_neg_one]
    rfl
  · rw [r] at hs
    have hc : bitSign c=1 := by omega
    obtain ⟨L,eq⟩ := rank_three n
    refine ⟨axes L (.refl B Tri),2,keep_axes _ _,fun z => ?_⟩
    change shifted q a b (L z.1,z.2) = _
    rw [w,hc,eq,keep_pole,h0,h1]
    simp [diag]

end LeanPool.BinaryThreeWeight.Unrestricted.Four
