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

public import LeanPool.BinaryThreeWeight.BiSign
public import LeanPool.BinaryThreeWeight.CubicClasses.Shear
import Mathlib.Tactic.Ring

/-! Translate the punctured three-space to absorb every pure quadratic term. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Bias Eight

/-- Three binary coordinates in product form. -/
abbrev Tri := B × B × B

/-- First standard basis vector of the three-dimensional binary space. -/
def i : Tri := (1,0,0)

/-- Second standard basis vector of the three-dimensional binary space. -/
def j : Tri := (0,1,0)

/-- Third standard basis vector of the three-dimensional binary space. -/
def k : Tri := (0,0,1)

/-- Determinant of three binary triples, with both signs equal in characteristic two. -/
def det (a x y : Tri) : B :=
  a.1*(x.2.1*y.2.2+x.2.2*y.2.1) + a.2.1*(x.1*y.2.2+x.2.2*y.1) +
    a.2.2*(x.1*y.2.1+x.2.1*y.1)

open scoped Classical in
/-- Computable sign on triples that is positive exactly at zero. -/
def punct (x : Tri) : ℤ := if x = 0 then 1 else -1

open scoped Classical in
theorem punct_eq (x : Tri) : punct x = pole x := by
  by_cases h : x = 0 <;> simp [punct,pole,h]

/-- Multiplicative difference of the sign concentrated at the origin. -/
def delta (a x : Tri) := punct x * punct (x+a)

theorem delta_polar : ∀ a x y, Eight.polar (delta a) x y = bitSign (det a x y) := by
  decide +kernel

theorem det_add (a x y z : Tri) : det a x (y+z) = det a x y + det a x z := by
  simp only [det,Prod.fst_add,Prod.snd_add]
  ring

theorem det_symm (a x y : Tri) : det a x y = det a y x := by
  unfold det
  ring

theorem span3 {g h : Tri → ℤ} (ag : ∀ x y, g (x + y) = g x * g y)
    (ah : ∀ x y, h (x + y) = h x * h y) (z : g 0 = h 0)
    (x : g i = h i) (y : g j = h j) (w : g k = h k) : ∀ v, g v = h v := by
  rintro ⟨a,b,c⟩
  have part (v : B) (u : Tri) (e : g u = h u) : g (v • u) = h (v • u) := by
    rcases (by decide : ∀ v : B, v=0 ∨ v=1) v with rfl|rfl <;> simp [z,e]
  rw [show (a,b,c) = a • i + b • j + c • k by simp [i,j,k,Prod.smul_mk,Prod.mk_add_mk]]
  rw [ag,ag,ah,ah,part _ i x,part _ j y,part _ k w]

theorem code {v : ℤ} (s : v = 1 ∨ v = -1) : ∃ b : B, v = bitSign b := by
  rcases s with h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩

theorem sq {v : ℤ} (s : v = 1 ∨ v = -1) : v*v=1 := by
  rcases s with h|h <;> rw [h] <;> decide

theorem shifted_polar {q : Tri → ℤ} (s : IsSign q) (h : IsQuad q) :
    ∃ a : Tri, ∀ x y, Eight.polar q x y = Eight.polar (delta a) x y := by
  obtain ⟨a,ha⟩ := code (polar_sign s j k)
  obtain ⟨b,hb⟩ := code (polar_sign s i k)
  obtain ⟨c,hc⟩ := code (polar_sign s i j)
  let u : Tri := (a,b,c)
  let P := Eight.polar q
  let D := fun x y => bitSign (det u x y)
  have check (x : Tri) (e : P x i = D x i) (f : P x j = D x j) (g : P x k = D x k) :
      ∀ y, P x y = D x y := by
    refine span3 (polar_values h s x).2 (fun r t => ?_) ?_ e f g
    · simp only [D,det_add,sign_mul]
    · simp only [P,Eight.polar,diff,zero_add,add_zero,D,det,Prod.fst_zero,Prod.snd_zero,
        mul_zero,zero_add,show bitSign 0 = 1 by rfl]
      simpa only [diff,zero_add] using sq (s.diff_sign x 0)
  have diag (x : Tri) : P x x = D x x := by
    have r : ∀ v x, det v x x = 0 := by decide +kernel
    simp only [P,Eight.polar,diff,zero_add,twice,D,r,show bitSign 0 = 1 by rfl]
    rw [mul_comm (q x)]
    simpa only [diff,zero_add] using sq (s.diff_sign x 0)
  have swap (x y : Tri) (e : P x y = D x y) : P y x = D y x := by
    simpa only [P,D,polar_comm q x y,det_symm u x y] using e
  have ij : P i j = D i j := by simpa [P,D,det,i,j,u] using hc
  have ik : P i k = D i k := by simpa [P,D,det,i,k,u] using hb
  have jk : P j k = D j k := by simpa [P,D,det,j,k,u] using ha
  have a1 := check i (diag i) ij ik
  have a2 := check j (swap _ _ ij) (diag j) jk
  have a3 := check k (swap _ _ ik) (swap _ _ jk) (diag k)
  refine ⟨u,fun x y => ?_⟩
  rw [delta_polar]
  exact check x (swap _ _ (a1 x)) (swap _ _ (a2 x)) (swap _ _ (a3 x)) y

theorem absorb {q : Tri → ℤ} (s : IsSign q) (h : IsQuad q) :
    ∃ (a : Tri) (l : Tri →ₗ[B] B) (c : B), ∀ x,
      q x * pole x = pole (x+a) * bitSign (l x+c) := by
  obtain ⟨a,pa⟩ := shifted_polar s h
  let f := fun x => q x * delta a x
  have ds (x : Tri) : delta a x = 1 ∨ delta a x = -1 := by
    rw [delta,punct_eq,punct_eq]
    rcases pole_sign x with e|e <;> rcases pole_sign (x+a) with t|t <;> rw [e,t] <;> decide
  have fs : IsSign f := by
    intro x
    dsimp [f]
    rcases s x with e|e <;> rcases ds x with t|t <;> rw [e,t] <;> decide
  have pol (x y : Tri) : f 0 * f x * (f y * f (x+y)) = 1 := by
    have t : Eight.polar q x y * Eight.polar (delta a) x y = 1 := by
      rw [← pa]; exact sq (polar_sign s _ _)
    simp only [Eight.polar,diff,zero_add,add_comm y x] at t
    dsimp [f]
    convert t using 1
    ring
  let χ (x : Tri) := f x * f 0
  have ch : IsSign χ := by
    intro x
    dsimp [χ]
    rcases fs x with e|e <;> rcases fs 0 with t|t <;> rw [e,t] <;> decide
  have add (x y : Tri) : χ (x+y) = χ x * χ y := by
    dsimp [χ]
    calc
      _ = f (x+y) * f 0 * (f 0 * f x * (f y * f (x+y))) := by rw [pol,mul_one]
      _ = f x * f 0 * (f y * f 0) * (f (x+y)*f (x+y)) := by ring
      _ = _ := by rw [sq (fs _),mul_one]
  obtain ⟨l,hl⟩ := to_linear ch add
  obtain ⟨c,hc⟩ := code (fs 0)
  refine ⟨a,l,c,fun x => ?_⟩
  rw [sign_mul,← hl,← hc,show χ x = f x * f 0 from rfl,mul_assoc (f x),sq (fs 0),mul_one]
  simp only [f,delta,punct_eq]
  rw [show pole (x+a) * (q x * (pole x * pole (x+a))) =
    q x * pole x * pole (x+a)^2 by ring,psq,mul_one]

end LeanPool.BinaryThreeWeight.Unrestricted.Four
