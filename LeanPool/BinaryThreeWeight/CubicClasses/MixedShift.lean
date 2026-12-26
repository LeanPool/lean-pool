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

public import LeanPool.BinaryThreeWeight.CubicClasses.AxisShift
import Mathlib.Tactic.Ring

/-! Factor both axes of an arbitrary quadratic twist at once. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Bias Eight

theorem factor {q : Tri × Tri → ℤ} (h : IsQuad q) (s : IsSign q) :
    ∃ M : Tri → Tri → ℤ, Bi M ∧ ∀ x y, q (x,y) = q (x,0) * q (0,y) * q 0 * M x y := by
  obtain ⟨M,b,r⟩ := rectangles h s
  refine ⟨M,b,fun x y => ?_⟩
  have t := r 0 0 x y
  simp only [zero_add,twist,show pole (0 : Tri) = 1 by simp [pole],
    show ((0 : Tri),(0 : Tri))=0 from rfl] at t
  rw [← t]
  symm
  calc
    _ = q (x,y) * (q (x,0) * q (x,0)) * (q (0,y) * q (0,y)) *
        (q 0 * q 0) * pole x^2 * pole y^2 := by ring
    _ = _ := by rw [sq (s _),sq (s _),sq (s _),psq,psq]; ring

theorem normalized {q : Tri × Tri → ℤ} (h : IsQuad q) (s : IsSign q) :
    ∃ (a b : Tri) (l m : Tri →ₗ[B] B) (c : B) (M : Tri → Tri → ℤ), Bi M ∧
      ∀ x y, twist q (x+a) (y+b) =
        pole x * pole y * bitSign (l x + m y + c) * M x y := by
  obtain ⟨M,p,e⟩ := factor h s
  let L : Tri →+ Tri × Tri := ⟨⟨fun x => (x,0),rfl⟩,fun _ _ => by simp⟩
  let R : Tri →+ Tri × Tri := ⟨⟨fun y => (0,y),rfl⟩,fun _ _ => by simp⟩
  have hl : IsQuad (fun x => q (x,0)) := by simpa [L] using compose_quad h L 0
  have hr : IsQuad (fun y => q (0,y)) := by simpa [R] using compose_quad h R 0
  obtain ⟨a,l,c,el⟩ := absorb (q:=fun x => q (x,0)) (fun x => s _) hl
  obtain ⟨b,m,d,er⟩ := absorb (q:=fun y => q (0,y)) (fun y => s _) hr
  obtain ⟨u,hu⟩ := to_linear (χ:=fun x => M x b) (fun x => p.pm x b) (fun x y => p.addX x y b)
  obtain ⟨v,hv⟩ := to_linear (χ:=M a) (p.pm a) (p.addY a)
  obtain ⟨z,hz⟩ := code (s 0)
  refine ⟨a,b,l+u,m+v,l a+c+(m b+d)+z+u a+1,M,p,fun x y => ?_⟩
  have ex := el (x+a)
  have ey := er (y+b)
  rw [add_assoc,twice,add_zero,map_add] at ex ey
  have val : M (x+a) (y+b) = M x y * bitSign (u x) * (bitSign (v y) * bitSign (u a)) := by
    rw [p.addX,p.addY,p.addY,hu x,hu a,hv y]
  rw [twist,e,val]
  calc
    _ = -(q (x+a,0)*pole (x+a)) * (q (0,y+b)*pole (y+b)) * q 0 *
        (M x y * bitSign (u x) * (bitSign (v y) * bitSign (u a))) := by ring
    _ = _ := by
      rw [ex,ey,hz]
      simp only [LinearMap.add_apply,sign_mul,show bitSign 1 = -1 by decide]
      ring

theorem matrix {M : Tri → Tri → ℤ} (p : Bi M) :
    ∃ A : Tri →ₗ[B] (Tri →ₗ[B] B), ∀ x y, M x y = bitSign (A x y) := by
  choose a ha using (fun x => to_linear (p.pm x) (p.addY x))
  have inj : ∀ x y : B, bitSign x = bitSign y → x=y := by decide
  have z : a 0 = 0 := by
    apply LinearMap.ext; intro y
    apply inj
    rw [← ha,p.at_zero]
    rfl
  let A : Tri →ₗ[B] (Tri →ₗ[B] B) := {
    toFun := a
    map_add' := by
      intro x u
      apply LinearMap.ext; intro y
      apply inj
      rw [← ha,p.addX,ha x,ha u,LinearMap.add_apply,sign_mul]
    map_smul' := by
      intro r x
      rcases (by decide : ∀ r : B, r=0 ∨ r=1) r with rfl|rfl <;> simp [z] }
  exact ⟨A,ha⟩

theorem normal_form {q : Tri × Tri → ℤ} (h : IsQuad q) (s : IsSign q) :
    ∃ (a b : Tri) (l m : Tri →ₗ[B] B) (c : B) (A : Tri →ₗ[B] (Tri →ₗ[B] B)),
      ∀ x y, twist q (x+a) (y+b) =
        pole x * pole y * bitSign (A x y + (l x + m y + c)) := by
  obtain ⟨a,b,l,m,c,M,p,t⟩ := normalized h s
  obtain ⟨A,e⟩ := matrix p
  refine ⟨a,b,l,m,c,A,fun x y => ?_⟩
  rw [t,e,sign_mul (A x y)]
  ring

end LeanPool.BinaryThreeWeight.Unrestricted.Four
