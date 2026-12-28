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

public import LeanPool.Distance42.HighSupport
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# A word of weight 35 together with one of weight 28

The sum of the two words has weight 21. On its 21 zero positions the
weight-35 word is all ones. In the kernel of weight parity on these
positions, two messages restrict to zero and all the others have weight
ten. Counting their total weight by columns rules out dimension five
or higher.
-/

@[expose] public section
namespace Heavy35
open Finset FlatMoments FlatGap.HighSupport
noncomputable section

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

section
variable [Fintype V]

open scoped Classical in
/-- A nonzero linear functional is one on half the messages. -/
private theorem support_dvd (hd : 32 ∣ Fintype.card V) (a : V →ₗ[ZMod 2] ZMod 2) :
    16 ∣ (univ.filter fun x => a x ≠ 0).card := by
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨u,hu⟩ := Classical.not_forall.mp (show ¬∀ x, a x = 0 from
    fun h => ha (LinearMap.ext h))
  have shift := Equiv.sum_comp (Equiv.addRight u) (fun x => (if a x ≠ 0 then 1 else 0 : ℕ))
  change (∑ x, if a (x + u) ≠ 0 then 1 else 0) = ∑ x, if a x ≠ 0 then 1 else 0 at shift
  have pair (x : V) :
      (if a (x + u) ≠ 0 then 1 else 0 : ℕ) + (if a x ≠ 0 then 1 else 0) = 1 := by
    rw [map_add]
    exact (by decide : ∀ p q : ZMod 2, q ≠ 0 →
      (if p + q ≠ 0 then 1 else 0 : ℕ) + (if p ≠ 0 then 1 else 0) = 1) _ _ hu
  have h := sum_congr (s₁ := univ) rfl (fun x _ => pair x)
  rw [sum_add_distrib, shift, ← card_filter] at h
  simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at h
  omega

open scoped Classical in
/-- Count the ones of a column inside the kernel of another form. -/
private theorem column_dvd (hd : 32 ∣ Fintype.card V) (a c : V →ₗ[ZMod 2] ZMod 2) :
    8 ∣ (univ.filter fun x => a x = 0 ∧ c x ≠ 0).card := by
  have pair (x : V) :
      (if (a + c) x ≠ 0 then 1 else 0 : ℕ) + (if c x ≠ 0 then 1 else 0) =
      (if a x ≠ 0 then 1 else 0) + 2 * (if a x = 0 ∧ c x ≠ 0 then 1 else 0) := by
    exact (by decide : ∀ p q : ZMod 2,
      (if p+q ≠ 0 then 1 else 0 : ℕ) + (if q ≠ 0 then 1 else 0) =
      (if p ≠ 0 then 1 else 0) + 2 * (if p = 0 ∧ q ≠ 0 then 1 else 0)) (a x) (c x)
  have h := sum_congr (s₁ := univ) rfl (fun x _ => pair x)
  simp only [sum_add_distrib, ← mul_sum, ← card_filter] at h
  have h₁ := support_dvd hd a
  have h₂ := support_dvd hd c
  have h₃ := support_dvd hd (a+c)
  omega
end

variable (i : Fin 42 → (V →ₗ[ZMod 2] ZMod 2))

open scoped Classical in
/-- Coordinates where the given message evaluates to zero. -/
private def block (b : V) : Finset (Fin 42) := univ.filter fun j => i j b = 0

open scoped Classical in
/-- Weight of a message restricted to the zero positions of the first message. -/
private def restricted (b x : V) : ℕ := ((block i b).filter fun j => i j x ≠ 0).card

private theorem complement (b x : V) :
    (zeros i b x).card + restricted i b x = (block i b).card := by
  have h := card_filter_add_card_filter_not (s := block i b) (fun j => i j x = 0)
  simpa only [block, zeros, restricted, filter_filter] using h

open scoped Classical in
private theorem parity (b : V) :
    ∃ a : V →ₗ[ZMod 2] ZMod 2, ∀ x : V, (restricted i b x : ZMod 2) = a x := by
  refine ⟨∑ j ∈ block i b, i j, fun x => ?_⟩
  rw [restricted, card_filter, Nat.cast_sum, LinearMap.sum_apply]
  exact sum_congr rfl fun j _ =>
    (by decide : ∀ z : ZMod 2, ((if z ≠ 0 then 1 else 0 : ℕ) : ZMod 2) = z) _

open scoped Classical in
/-- A parity kernel cannot have two zero restrictions and weight ten
on every other message when the whole space has size divisible by 32. -/
private theorem kernel_obstruction [Fintype V] (hd : 32 ∣ Fintype.card V)
    (b : V) (hb : b ≠ 0) (a : V →ₗ[ZMod 2] ZMod 2) (ab : a b = 0)
    (ten : ∀ x, a x = 0 → x ≠ 0 → x ≠ b → restricted i b x = 10) : False := by
  let K := univ.filter fun x => a x = 0
  have k0 : (0 : V) ∈ K := mem_filter.mpr ⟨mem_univ _,map_zero a⟩
  have kb : b ∈ K := mem_filter.mpr ⟨mem_univ _,ab⟩
  have size : 16 ∣ K.card := by
    have h := card_filter_add_card_filter_not (s := univ) (fun x => a x = 0)
    rw [card_univ] at h
    change K.card + (univ.filter fun x => a x ≠ 0).card = Fintype.card V at h
    have := support_dvd hd a
    omega
  have cols : 8 ∣ ∑ x ∈ K, restricted i b x := by
    simp only [restricted, card_filter]
    rw [sum_comm]
    apply dvd_sum
    intro j _
    rw [← card_filter]
    simpa only [K, filter_filter] using column_dvd hd a (i j)
  have row (x : V) (hx : x ∈ K) :
      restricted i b x + (if x = 0 then 10 else 0) + (if x = b then 10 else 0) = 10 := by
    by_cases h : x = 0
    · subst x
      simp [restricted,hb.symm]
    by_cases g : x = b
    · subst x
      simp [restricted,block,filter_filter,hb]
    rw [ten x (mem_filter.mp hx).2 h g, ite_eq_right h, ite_eq_right g]
  have rows := sum_congr (s₁ := K) rfl row
  simp only [sum_add_distrib, sum_ite_eq', k0, kb, ite_true, sum_const,
    nsmul_eq_mul, Nat.cast_id] at rows
  omega

open scoped Classical in
/-- In a binary linear code of length 42 with minimum distance at least 20,
a word of weight 35 and one of weight 28 force dimension at most four. -/
theorem finrank_le_four (hw : ∀ x, x ≠ 0 → 20 ≤ weight i x)
    (u : V) (hu : weight i u = 35) (y : V) (hy : weight i y = 28) :
    Module.finrank (ZMod 2) V ≤ 4 := by
  let enc (x : V) (j : Fin 42) := i j x
  have inj : Function.Injective enc := by
    intro x z h
    by_contra ne
    have w := hw (x+z) (fun e => ne (eq_of_add_zero e))
    have zero (j : Fin 42) : i j (x+z) = 0 := by
      rw [map_add, show i j x = i j z from congrFun h j]
      exact (by decide : ∀ p : ZMod 2, p+p = 0) _
    simp [weight,zero] at w
  let _ := Fintype.ofInjective enc inj
  by_contra! large
  have hd : 32 ∣ Fintype.card V := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    exact Nat.pow_dvd_pow 2 (show 5 ≤ Module.finrank (ZMod 2) V by omega)
  let b := y + u
  have hb : b ≠ 0 := by
    intro h
    have e : y = u := eq_of_add_zero h
    rw [e] at hy
    omega
  have wb : weight i b = 21 := by
    have d := double i u y
    have w := hw b hb
    change weight i y + weight i b + weight i u + 2 * (zeros i u y).card = 84 at d
    omega
  have size : (block i b).card = 21 := by
    have t := card_filter_add_card_filter_not (s := univ) (fun j => i j b = 0)
    rw [card_univ,Fintype.card_fin] at t
    change (block i b).card + weight i b = 42 at t
    omega
  have cover : (zeros i b u).card = 0 := by
    have d := double i b u
    have h : u + b = y := by
      have uu : u + u = 0 := by
        rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
      rw [show b = y + u from rfl, add_comm u, add_assoc, uu, add_zero]
    rw [h] at d
    omega
  obtain ⟨a,pa⟩ := parity i b
  have ab : a b = 0 := by
    rw [← pa]
    simp [restricted,block,filter_filter]
  have au : a u ≠ 0 := by
    have w : restricted i b u = 21 := by
      have := complement i b u
      omega
    rw [← pa, w]
    decide
  apply kernel_obstruction i hd b hb a ab
  intro x ax x0 xb
  have xu : a (x+u) ≠ 0 := by
    rw [map_add,ax,zero_add]
    exact au
  have wx := hw x x0
  have wxb := hw (x+b) fun h => xb (eq_of_add_zero h)
  have wxu := hw (x+u) fun h => xu ((congrArg a h).trans (map_zero a))
  have wxub := hw (x+u+b) fun h => xu ((congrArg a (eq_of_add_zero h)).trans ab)
  have d := double i b x
  have t := triple i b x u
  have c := complement i b x
  have w : restricted i b x = 10 ∨ restricted i b x = 11 := by omega
  rcases w with h | h
  · exact h
  rw [← pa,h] at ax
  exact False.elim ((by decide : ((11 : ℕ) : ZMod 2) ≠ 0) ax)

end
end Heavy35
