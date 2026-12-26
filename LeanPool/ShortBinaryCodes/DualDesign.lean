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

public import LeanPool.ShortBinaryCodes.DualDistance
public import LeanPool.ShortBinaryCodes.DualIncidence
import all LeanPool.ShortBinaryCodes.DualProfiles
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
The minimum dual supports of all binary linear [31,10,≥12] and [32,11,≥12]
codes give simple 2-(31,5,4) and 3-(32,6,4) designs, respectively.
The proof counts completions of each prescribed subset directly.
-/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.BinaryDual
open Finset
noncomputable section

/-- For length 31 take a = 1. For length 32 take a = 0.
These choices annihilate all three intermediate weights. -/
private def test (n w : ℕ) (a : ℤ) : ℤ :=
  kraw n w 3 + 5 * kraw n w 1 + a * kraw n w 2 + (5*a) * kraw n w 0

open scoped Classical in
private theorem weighted_sum {n : ℕ} (C : Space n) [Fintype C] (d : ℕ)
    (hd : ∀ x : dual C, x ≠ 0 → d ≤ wt x.val) (T : Finset (Fin n))
    (ht : T.card = 2 ∨ T.card = 3) (he : T.card + 3 = d) (a : ℤ) :
    (∑ x : C, character T x.val * test n (wt x.val) a) =
      (2 : ℤ)^Module.finrank (ZMod 2) C *
        ((blocksThrough C d T).card + if T.card = 2 then a else 1) := by
  have row (x : C) :
      character T x.val * test n (wt x.val) a =
        character T x.val * kraw n (wt x.val) 3 +
        5 * (character T x.val * kraw n (wt x.val) 1) +
        a * (character T x.val * kraw n (wt x.val) 2) +
        (5*a) * (character T x.val * kraw n (wt x.val) 0) := by
    unfold test
    ring
  simp only [row,sum_add_distrib,← mul_sum]
  have loc := local_incidence C d hd (by omega) T
  rw [loc 3 (by omega),loc 1 (by omega),loc 2 (by omega),loc 0 (by omega)]
  rcases ht with ht|ht <;> rw [← he,ht] <;> norm_num <;> ring

private theorem test31 :
    test 31 0 1 = 5120 ∧ test 31 12 1 = 0 ∧ test 31 16 1 = 0 ∧ test 31 20 1 = 0 := by
  simp only [test,eval_row]
  decide +kernel

private theorem test32 :
    test 32 0 0 = 5120 ∧ test 32 32 0 = -5120 ∧
    test 32 12 0 = 0 ∧ test 32 16 0 = 0 ∧ test 32 20 0 = 0 := by
  simp only [test,eval_row]
  decide +kernel

open scoped Classical in
/-- Every two positions lie in exactly four minimum dual supports. -/
theorem design31 (C : Space 31) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 10) (T : Finset (Fin 31)) (ht : T.card = 2) :
    (blocksThrough C 5 T).card = 4 := by
  let : Fintype C := Fintype.ofFinite _
  obtain ⟨z,a,b,c⟩ := test31
  have row (x : C) : character T x.val * test 31 (wt x.val) 1 =
      if x = 0 then 5120 else 0 := by
    by_cases hx : x = 0
    · subst x
      simp [character,Class32.wt_zero,z]
    rcases Base31.forced C hd hk x hx with e|e|e <;> rw [e,ite_eq_right hx]
    · rw [a,mul_zero]
    · rw [b,mul_zero]
    · rw [c,mul_zero]
  have id := weighted_sum C 5 (dual31 C hd hk).1 T (.inl ht) (by omega) 1
  simp only [row,sum_ite_eq',mem_univ,ite_true,hk,ht] at id
  omega

open scoped Classical in
/-- Every three positions lie in exactly four minimum dual supports. -/
theorem design32 (C : Space 32) (hd : ∀ x : C, x ≠ 0 → 12 ≤ wt x.val)
    (hk : Module.finrank (ZMod 2) C = 11) (T : Finset (Fin 32)) (ht : T.card = 3) :
    (blocksThrough C 6 T).card = 4 := by
  let : Fintype C := Fintype.ofFinite _
  have hw := Parent32.forced C hd hk
  let u : C := ⟨Sharp32.ones,hw.1⟩
  have hu : u ≠ 0 := by
    intro h
    have e : wt u.val = 32 := Sharp32.wt_ones
    rw [h] at e
    simp [wt] at e
  have neg : character T u.val = -1 := by
    change (if ∑ _i ∈ T, (1 : ZMod 2) = 0 then (1 : ℤ) else -1) = -1
    rw [sum_const,ht]
    decide
  obtain ⟨z,t,a,b,c⟩ := test32
  have row (x : C) : character T x.val * test 32 (wt x.val) 0 =
      (if x = 0 then 5120 else 0) + (if x = u then 5120 else 0) := by
    by_cases hx : x = 0
    · subst x
      simp [character,Class32.wt_zero,z,Ne.symm hu]
    by_cases hu' : x = u
    · subst x
      have e : wt u.val = 32 := Sharp32.wt_ones
      rw [neg,e,t,ite_eq_right hu,ite_eq_left rfl]
      decide
    have ne : x.val ≠ Sharp32.ones := fun h => hu' (Subtype.ext h)
    rcases hw.2 x hx ne with e|e|e <;> rw [e,ite_eq_right hx,ite_eq_right hu',add_zero]
    · rw [a,mul_zero]
    · rw [b,mul_zero]
    · rw [c,mul_zero]
  have id := weighted_sum C 6 (dual32 C hd hk).1 T (.inr ht) (by omega) 0
  simp only [row,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,hk,ht] at id
  omega

end
end LeanPool.ShortBinaryCodes.General.BinaryDual
