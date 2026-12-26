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

public import LeanPool.BinaryThreeWeight.RankTwo
import all LeanPool.BinaryThreeWeight.Moments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact restrictions at a marked derivative of polar rank two.
On its two-dimensional annihilator, the nonzero Walsh coefficients
are 40, 72 and 72, in some order. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted
open Finset Bias

/-- The difference is negative on the common kernel and the three transforms are 40, 72 and 72. -/
def PlaneData (g : V → ℤ) (u : V) (a b : Frequency) : Prop :=
  (∀ c d : ZMod 2, ∃ x, a x = c ∧ b x = d) ∧
  a u = 0 ∧ b u = 0 ∧
  (∀ x, diff g u x = -1 ↔ a x = 0 ∧ b x = 0) ∧
  ((transform g a = 40 ∧ transform g b = 72 ∧ transform g (a+b) = 72) ∨
   (transform g a = 72 ∧ transform g b = 40 ∧ transform g (a+b) = 72) ∨
   (transform g a = 72 ∧ transform g b = 72 ∧ transform g (a+b) = 40))

namespace Spectrum
variable {g : V → ℤ} (s : Spectrum g)
include s

open scoped Classical in
theorem plane_sum {u : V} {a b : Frequency} (au : a u = 0) (bu : b u = 0)
    (neg : ∀ x, diff g u x = -1 ↔ a x = 0 ∧ b x = 0) :
    transform g a + transform g b + transform g (a+b) = 184 := by
  let H (x : V) := g x + g x * bitSign (a x) + g x * bitSign (b x) +
    g x * bitSign ((a+b) x)
  have anti (x : V) : H (x+u) = -H x := by
    simp only [H,LinearMap.add_apply,map_add,au,bu,add_zero]
    by_cases e : a x = 0 ∧ b x = 0
    · have r := (neg x).mpr e
      rw [diff] at r
      have f : g (x+u) = -g x := by
        rcases s.pm x with k|k <;> rw [k] at r ⊢ <;> omega
      rw [f]; ring
    have vanish : 1 + bitSign (a x) + bitSign (b x) + bitSign (a x + b x) = 0 :=
      (by decide : ∀ c d : ZMod 2, ¬(c = 0 ∧ d = 0) →
        1 + bitSign c + bitSign d + bitSign (c+d) = 0) _ _ e
    have k (n : ℤ) : n + n * bitSign (a x) + n * bitSign (b x) +
        n * bitSign (a x + b x) = 0 := by
      simpa only [mul_add,mul_one,mul_zero] using congrArg (n * ·) vanish
    rw [k,k,neg_zero]
  have eq : ∑ x, H (x+u) = ∑ x, H x := Equiv.sum_comp (Equiv.addRight u) H
  simp only [anti,sum_neg_distrib] at eq
  have z : ∑ x, H x = 0 := by omega
  simp only [H,sum_add_distrib,s.total] at z
  unfold transform
  omega

theorem rank_two_plane {u : V} (m : Marked g u 128) :
    ∃ a b, PlaneData g u a b := by
  obtain ⟨p,sur,ker⟩ := quotient_pair _ m.2.2
  let a : Frequency := (LinearMap.proj 0).comp p
  let b : Frequency := (LinearMap.proj 1).comp p
  have neg (x : V) : diff g u x = -1 ↔ a x = 0 ∧ b x = 0 := by
    rw [s.rank_two_radical m,← ker]
    constructor
    · intro e
      exact ⟨congrFun e 0,congrFun e 1⟩
    intro h
    funext j
    rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) j with rfl|rfl
    · exact h.1
    exact h.2
  have v : u+u = 0 := by
    funext i
    exact (by decide : ∀ t : ZMod 2, t+t=0) _
  obtain ⟨au,bu⟩ := (neg u).mp (by rw [diff,v,s.zero,mul_one,s.rank_two_negative m])
  refine ⟨a,b,?_,au,bu,neg,?_⟩
  · intro c d
    obtain ⟨x,e⟩ := sur ![c,d]
    exact ⟨x,congrFun e 0,congrFun e 1⟩
  have z := s.plane_sum au bu neg
  obtain ⟨i,hi,fi⟩ := s.frequencies a
  obtain ⟨j,hj,fj⟩ := s.frequencies b
  obtain ⟨k,hk,fk⟩ := s.frequencies (a+b)
  omega

end Spectrum
end LeanPool.BinaryThreeWeight.Unrestricted
