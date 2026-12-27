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

public import LeanPool.BinaryThreeWeight.Cubic64
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A degree bound in terms of iterated finite differences in characteristic two. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Twist
open Finset Bias

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

/-- Additive first difference in the given direction over the binary field. -/
def delta (u : G) (f : G → Bit) (x : G) := f (x+u) + f x

/-- All iterated differences of the indicated order vanish. -/
def Van : ℕ → (G → Bit) → Prop
  | 0, f => ∀ x, f x = 0
  | n+1, f => ∀ u, Van n (delta u f)

theorem vzero (n : ℕ) : Van n (fun _ : G => 0) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro v
    change Van n (fun x => (0:Bit)+(0:Bit))
    simpa only [add_zero] using ih

theorem vsum {n : ℕ} {f g : G → Bit} (hf : Van n f) (hg : Van n g) :
    Van n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero =>
    intro x
    simp [hf x,hg x]
  | succ n ih =>
    intro u
    have e : delta u (fun x => f x+g x) = fun x => delta u f x + delta u g x := by
      funext x; simp only [delta]; ac_rfl
    rw [e]
    exact ih (hf _) (hg _)

theorem vshift {n : ℕ} {f : G → Bit} (hf : Van n f) (v : G) :
    Van n (fun x => f (x+v)) := by
  induction n generalizing f with
  | zero => exact fun x => hf _
  | succ n ih =>
    intro u
    have e : delta u (fun x => f (x+v)) = fun x => delta u f (x+v) := by
      funext x; unfold delta; rw [add_right_comm]
    rw [e]
    exact ih (hf _)

theorem vprod {m n : ℕ} {f g : G → Bit} (hf : Van m f) (hg : Van n g) :
    Van (m+n-1) (fun x => f x*g x) := by
  induction m generalizing f n g with
  | zero =>
    have eq : f = fun _ => 0 := funext hf
    simp only [eq,zero_mul]
    exact vzero _
  | succ m ih =>
    induction n generalizing g with
    | zero =>
      have eq : g = fun _ => 0 := funext hg
      simp only [eq,mul_zero]
      exact vzero _
    | succ n jh =>
      rw [show m+1+(n+1)-1=m+n+1 by omega]
      intro u
      have e : delta u (fun x => f x*g x) =
          fun x => delta u f x * g (x+u) + f x * delta u g x := by
        funext x
        unfold delta
        exact (by decide : ∀ a b c d : Bit, a*b+c*d = (a+c)*b+c*(b+d)) _ _ _ _
      rw [e]
      apply vsum
      · simpa only [show m+(n+1)-1=m+n by omega] using ih (hf u) (vshift hg u)
      · simpa only [show m+1+n-1=m+n by omega] using jh (hg u)

theorem vpull {n : ℕ} {f : G → Bit} (hf : Van n f) (l : H → G)
    (add : ∀ x y, l (x + y) = l x + l y) : Van n (fun x => f (l x)) := by
  induction n generalizing f with
  | zero => exact fun x => hf _
  | succ n ih =>
    intro u
    unfold delta
    simpa only [delta,add] using ih (hf (l u))

open scoped Classical in
theorem vanish_sum {n : ℕ} {f : Cube n → Bit} (hf : Van n f) :
    ∑ x, f x = 0 := by
  induction n with
  | zero =>
    exact sum_eq_zero fun x _ => hf x
  | succ n ih =>
    let incl (x : Cube n) : Cube (n+1) := Fin.cons 0 x
    let u : Cube (n+1) := Fin.cons 1 (0 : Cube n)
    have add (x y : Cube n) : incl (x+y) = incl x + incl y := by
      funext i
      cases i using Fin.cases <;> simp [incl]
    have step (x : Cube n) : incl x + u = Fin.cons 1 x := by
      funext i
      cases i using Fin.cases <;> simp [incl,u]
    have h := ih (vpull (hf u) incl add)
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bit)) f,
      Fintype.sum_prod_type_right]
    have all : (univ : Finset Bit) = {1,0} := by decide
    rw [← h]
    apply sum_congr rfl
    intro x _
    rw [all,sum_insert (by simp),sum_singleton,delta,step]
    rfl

end LeanPool.BinaryThreeWeight.Unrestricted.Twist
