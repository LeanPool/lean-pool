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

public import LeanPool.BinaryThreeWeight.Moments
public import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.Ring

/-! Swapping the first two positions pairs ordered dual triples. A fixed-point-free
involution also pairs the possible third positions, forcing divisibility by four. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight
open Finset

private theorem swap_indicator (C : Code) (i j k : Position) :
    indicator C j i k = indicator C i j k := by
  have h : Triple C j i k ↔ Triple C i j k := by
    constructor
    · intro t x
      simpa only [add_comm (x.val j) (x.val i)] using t x
    · intro t x
      simpa only [add_comm (x.val i) (x.val j)] using t x
  unfold indicator
  by_cases t : Triple C i j k
  · rw [ite_eq_left (h.mpr t), ite_eq_left t]
  · rw [ite_eq_right (mt h.mp t), ite_eq_right t]

private theorem diagonal (C : Code) (hs : FullSupport C) (i k : Position) :
    indicator C i i k = 0 := by
  have ⟨w, hw⟩ := hs k
  have twice : ∀ b : ZMod 2, b+b = 0 := by decide
  have no : ¬ Triple C i i k := by
    intro t
    have h := t w
    rw [twice, zero_add] at h
    exact hw h
  simp [indicator, no]

open scoped Classical in
private noncomputable def halfPairs (C : Code) (k : Position) : ℤ :=
  ∑ i, ∑ j, if i < j then indicator C i j k else 0

open scoped Classical in
private theorem pairs_even (C : Code) (hs : FullSupport C) (k : Position) :
    pairCount C k = 2 * halfPairs C k := by
  let f (i j : Position) : ℤ := if i < j then indicator C i j k else 0
  have split (i j : Position) : indicator C i j k = f i j + f j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [f, h, not_lt.mpr h.le]
    · subst j; simp [f, diagonal C hs]
    · simp [f, h, not_lt.mpr h.le, swap_indicator C i j k]
  have reverse : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  unfold pairCount
  simp_rw [split]
  simp only [Finset.sum_add_distrib, reverse]
  change _ = 2 * (∑ i, ∑ j, f i j)
  ring

private theorem invariant_indicator (C : Code) (p : Equiv.Perm Position) (hp : Preserves C p)
    (h₂ : ∀ i, p (p i) = i) (i j k : Position) :
    indicator C (p i) (p j) (p k) = indicator C i j k := by
  have step (u v w : Position) (t : Triple C u v w) : Triple C (p u) (p v) (p w) :=
    fun x => t ⟨fun l => x.val (p l), hp x⟩
  have h : Triple C (p i) (p j) (p k) ↔ Triple C i j k :=
    ⟨fun t => by simpa only [h₂] using step _ _ _ t, step _ _ _⟩
  unfold indicator
  by_cases t : Triple C i j k
  · rw [ite_eq_left (h.mpr t), ite_eq_left t]
  · rw [ite_eq_right (mt h.mp t), ite_eq_right t]

open scoped Classical in
private theorem invariant_pairs (C : Code) (p : Equiv.Perm Position) (hp : Preserves C p)
    (h₂ : ∀ i, p (p i) = i) (k : Position) : pairCount C (p k) = pairCount C k := by
  unfold pairCount
  calc
    _ = ∑ i, ∑ j, indicator C (p i) (p j) (p k) := by
      rw [Equiv.sum_comp p (fun i => ∑ j, indicator C i (p j) (p k))]
      apply Finset.sum_congr rfl
      intro i _
      exact (Equiv.sum_comp p (fun j => indicator C i j (p k))).symm
    _ = _ := by simp only [invariant_indicator C p hp h₂]

open scoped Classical in
/-- Every involutory coordinate automorphism fixes a position. -/
theorem fixed_position (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (hs : FullSupport C) (hw : AllowedWeights C) (p : Equiv.Perm Position)
    (hp : Preserves C p) (h₂ : ∀ i, p (p i) = i) : ∃ i, p i = i := by
  by_contra! free
  let g (i : Position) : ℤ := if i < p i then halfPairs C i else 0
  have invariant (i : Position) : halfPairs C (p i) = halfPairs C i := by
    have h := invariant_pairs C p hp h₂ i
    rw [pairs_even C hs, pairs_even C hs] at h
    omega
  have split (i : Position) : halfPairs C i = g i + g (p i) := by
    rcases lt_trichotomy i (p i) with h | h | h
    · simp [g, h₂, h, not_lt.mpr h.le]
    · exact (free i h.symm).elim
    · simp [g, h₂, h, not_lt.mpr h.le, invariant]
  have total := ordered_triples C dim hs hw
  simp only [pairs_even C hs, ← Finset.mul_sum] at total
  have evens : (∑ i, halfPairs C i) = 2 * ∑ i, g i := by
    calc
      _ = ∑ i, (g i + g (p i)) := Finset.sum_congr rfl (fun i _ => split i)
      _ = _ := by rw [Finset.sum_add_distrib, Equiv.sum_comp p g]; ring
  rw [evens] at total
  omega

private theorem preserves_pow (C : Code) (p : Equiv.Perm Position) (hp : Preserves C p)
    (n : ℕ) : Preserves C (p ^ n) := by
  induction n with
  | zero => exact fun x => by simp
  | succ n ih =>
    intro x
    let y : C := ⟨fun i => x.val ((p ^ n) i), ih x⟩
    simpa only [pow_succ, Equiv.Perm.mul_apply] using hp y

/-- Uniform cycles of any positive even length are excluded. The cases m = 6
and m = 4 are four 12-cycles and six 8-cycles on the 48 positions. -/
theorem no_uniform_even_cycles (C : Code) (dim : Module.finrank (ZMod 2) C = 9)
    (hs : FullSupport C) (hw : AllowedWeights C) (p : Equiv.Perm Position)
    (hp : Preserves C p) (m : ℕ) (positive : 0 < m) :
    ¬ ∀ i : Position, Function.minimalPeriod p i = 2 * m := by
  intro periods
  have invol (i : Position) : (p ^ m) ((p ^ m) i) = i := by
    have t := Function.isPeriodicPt_minimalPeriod p i
    rw [periods i] at t
    change (p : Position → Position)^[2*m] i = i at t
    rw [two_mul, Function.iterate_add_apply] at t
    simpa only [Equiv.Perm.coe_pow] using t
  obtain ⟨i, hi⟩ := fixed_position C dim hs hw (p^m) (preserves_pow C p hp m) invol
  have short : Function.IsPeriodicPt p m i := by
    change (p : Position → Position)^[m] i = i
    simpa only [Equiv.Perm.coe_pow] using hi
  have large := short.minimalPeriod_dvd
  rw [periods i] at large
  have := Nat.le_of_dvd positive large
  omega

end LeanPool.BinaryThreeWeight
