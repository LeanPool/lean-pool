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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Equiv.Basic

/-! Pairwise parity of the weight-24 messages of a binary three-weight code. -/

@[expose] public section
namespace FlatOrth
open Finset
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Hamming weight of a message under the given list of binary coordinate forms. -/
def wt {n : ℕ} (i : Fin n → (V →ₗ[ZMod 2] ZMod 2)) (x : V) : ℕ :=
  (univ.filter fun j => i j x ≠ 0).card

variable [Fintype V]

/-- Natural number equal to one exactly when the binary input is one. -/
private def bit (u : ZMod 2) : ℕ := if u = 1 then 1 else 0

private theorem linear_count (size : 64 ∣ Fintype.card V) (f : V →ₗ[ZMod 2] ZMod 2) :
    32 ∣ ∑ x, bit (f x) := by
  by_cases h : ∀ x, f x = 0
  · simp [h, bit]
  obtain ⟨y, hy⟩ := Classical.not_forall.mp h
  have one : f y = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hy
  have perm := Equiv.sum_comp (Equiv.addRight y) (fun x => bit (f x))
  change (∑ x, bit (f (x + y))) = ∑ x, bit (f x) at perm
  have paired : (∑ x, (bit (f x) + bit (f (x + y)))) = Fintype.card V := by
    have flip : ∀ a : ZMod 2, bit a + bit (a + 1) = 1 := by decide
    simp [map_add, one, flip]
  rw [sum_add_distrib, perm] at paired
  omega

private theorem triple_count (size : 64 ∣ Fintype.card V)
    (f g h : V →ₗ[ZMod 2] ZMod 2) :
    8 ∣ (univ.filter fun x => (f x = 1 ∧ g x = 1) ∧ h x ≠ 0).card := by
  have identity : ∀ a b c : ZMod 2,
      4 * (if (a = 1 ∧ b = 1) ∧ c ≠ 0 then (1 : ℕ) else 0) +
        bit (a+b) + bit (a+c) + bit (b+c) =
      bit a + bit b + bit c + bit (a+b+c) := by decide
  have sums := sum_congr (s₁ := (univ : Finset V)) rfl
    (fun x _ => identity (f x) (g x) (h x))
  simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id] at sums
  have af := linear_count size f
  have ag := linear_count size g
  have ah := linear_count size h
  have ab := linear_count size (f+g)
  have ac := linear_count size (f+h)
  have bc := linear_count size (g+h)
  have abc := linear_count size (f+g+h)
  simp only [LinearMap.add_apply] at ab ac bc abc
  omega

/-- The number of weight-24 messages on any two simultaneous one-slices is even.
The forms can be dependent or zero. Neither the length nor full support matters. -/
theorem even_filter_of_dvd {n : ℕ} (size : 64 ∣ Fintype.card V)
    (i : Fin n → (V →ₗ[ZMod 2] ZMod 2))
    (hw : ∀ x, x ≠ 0 → wt i x = 20 ∨ wt i x = 24 ∨ wt i x = 28)
    (f g : V →ₗ[ZMod 2] ZMod 2) :
    Even (((univ.filter (fun x => wt i x = 24)).filter
      (fun x => f x = 1 ∧ g x = 1)).card) := by
  let S := univ.filter fun x => f x = 1 ∧ g x = 1
  have sc : 8 ∣ S.card := by
    have eq : (univ.filter fun x => (f x = 1 ∧ g x = 1) ∧ g x ≠ 0) = S := by
      ext x
      simp only [mem_filter, S, mem_univ, true_and]
      exact ⟨And.left, fun h => ⟨h, by rw [h.2]; decide⟩⟩
    rw [← eq]
    exact triple_count size f g g
  have total : 8 ∣ ∑ x ∈ S, wt i x := by
    have count (x : V) : wt i x = ∑ j, if i j x ≠ 0 then (1 : ℕ) else 0 := by
      rw [sum_boole, Nat.cast_id]
      rfl
    simp_rw [count]
    rw [sum_comm]
    apply dvd_sum
    intro j _
    rw [sum_boole, Nat.cast_id]
    unfold S
    rw [filter_filter]
    exact triple_count size f g (i j)
  have div : 8 ∣ ∑ x ∈ S,
      (wt i x + 4 + 4 * (if wt i x = 24 then (1 : ℕ) else 0)) := by
    apply dvd_sum
    intro x hx
    have hx0 : x ≠ 0 := by
      have h1 := (mem_filter.mp hx).2.1
      rintro rfl
      simp at h1
    rcases hw x hx0 with e | e | e <;> rw [e] <;> decide
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, sum_boole, Nat.cast_id] at div
  have move : ((univ.filter (fun x => wt i x = 24)).filter
      (fun x => f x = 1 ∧ g x = 1)) = S.filter (fun x => wt i x = 24) := by
    ext x
    simp only [S, mem_filter, mem_univ, true_and, and_comm]
  rw [move, even_iff_two_dvd]
  omega

theorem even_filter (size : Fintype.card V = 64)
    (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))
    (hw : ∀ x, x ≠ 0 → wt i x = 20 ∨ wt i x = 24 ∨ wt i x = 28)
    (f g : V →ₗ[ZMod 2] ZMod 2) :
    Even (((univ.filter (fun x => wt i x = 24)).filter
      (fun x => f x = 1 ∧ g x = 1)).card) :=
  even_filter_of_dvd (by rw [size]) i hw f g

end FlatOrth
