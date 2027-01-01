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

public import LeanPool.ShortBinaryCodes.Inject32
public import LeanPool.ShortBinaryCodes.Clique32Defs
import Mathlib.Tactic.FinCases

/-! Pack and unpack twenty-bit rows and count their nonzero coordinates. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Class32
open Finset Sharp32 Proj32
noncomputable section

open Clique32

open scoped Classical in
/-- Read the lowest twenty bits of a natural number. -/
def tail (r : ℕ) : Tail := fun j => if r.testBit j.val then 1 else 0

open scoped Classical in
theorem tail_xor (x y : ℕ) : tail (x ^^^ y) = tail x + tail y := by
  funext j
  simp only [tail, Nat.testBit_xor, Pi.add_apply]
  exact (by decide : ∀ a b : Bool, (if a ^^ b then (1 : ZMod 2) else 0) =
    (if a then 1 else 0) + (if b then 1 else 0)) _ _

theorem high_zero {x n i : ℕ} (hx : x < 2 ^ n) (hi : n ≤ i) : x.testBit i = false := by
  have eq := Nat.testBit_mod_two_pow x n i
  simpa [Nat.mod_eq_of_lt hx,not_lt.mpr hi] using eq

open scoped Classical in
theorem eq_tail {x y : ℕ} (hx : x < 2 ^ 20) (hy : y < 2 ^ 20) (h : tail x = tail y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 20
  · have eq := congrFun h ⟨j,hj⟩
    change (if x.testBit j then (1 : Bit) else 0) = (if y.testBit j then 1 else 0) at eq
    exact (by decide : ∀ a b : Bool, (if a then (1 : Bit) else 0) =
      (if b then 1 else 0) → a=b) _ _ eq
  · rw [high_zero hx (le_of_not_gt hj),high_zero hy (le_of_not_gt hj)]

open scoped Classical in
theorem biject_tail : Function.Bijective (fun x : Fin (2^20) => tail x.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨fun x y h => Fin.ext (eq_tail x.isLt y.isLt h),by simp [Tail,Bit,ZMod.card]⟩

/-- Natural number in the twenty-bit range representing a given tail. -/
def pack (w : Tail) := ((Equiv.ofBijective _ biject_tail).symm w).val
theorem unpack (w : Tail) : tail (pack w) = w :=
  (Equiv.ofBijective _ biject_tail).apply_symm_apply w

theorem pack_bound (w : Tail) : pack w < 2^20 := Fin.isLt _
theorem pack_tail {r : ℕ} (hr : r < 2 ^ 20) : pack (tail r) = r :=
  eq_tail (pack_bound _) hr (unpack _)

open scoped Classical in
theorem pack_small {w : Tail} (h : w 19 = 0) : pack w < 2^19 := by
  have hb := pack_bound w
  have hz : (pack w).testBit 19 = false := by
    have he := (congrFun (unpack w) 19).trans h
    change (if (pack w).testBit 19 then (1:Bit) else 0) = 0 at he
    simpa using he
  have eq : pack w % 2^19 = pack w := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow]
    rcases lt_trichotomy j 19 with hj|rfl|hj
    · simp [hj]
    · simp [hz]
    · rw [high_zero hb (by omega)]
      simp
  exact eq ▸ (Nat.mod_lt (pack w) (show 0 < 2^19 by decide))

theorem pack_add (w v : Tail) : pack (w+v) = pack w ^^^ pack v := by
  apply eq_tail (pack_bound _) (Nat.xor_lt_two_pow (pack_bound _) (pack_bound _))
  rw [tail_xor,unpack,unpack,unpack]

open scoped Classical in
/-- Count the set bits among the first `n` bits of a natural number. -/
def onesIn (n r : ℕ) : ℕ := ∑ j ∈ range n, if r.testBit j then 1 else 0
theorem onesIn_add (n m r : ℕ) :
    onesIn (n+m) r = onesIn n (r % 2^n) + onesIn m (r / 2^n) := by
  simp only [onesIn, sum_range_add, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp [Nat.testBit_mod_two_pow,mem_range.mp hi]

theorem pop5_ok (r : ℕ) (hr : r < 32) : pop5 r = onesIn 5 r :=
  (by decide +kernel : ∀ u : Fin 32, pop5 u.val = onesIn 5 u.val) ⟨r,hr⟩

theorem pop10_ok (r : ℕ) (hr : r < 1024) : pop10 r = onesIn 10 r := by
  rw [onesIn_add 5 5, pop10, pop5_ok _ (Nat.mod_lt r (by decide)),pop5_ok _ (by omega)]
  rfl

theorem pop_ok (r : ℕ) (hr : r < 2 ^ 20) : pop r = wt (tail r) := by
  have h : wt (tail r) = onesIn 20 r := by
    unfold wt onesIn
    rw [card_filter,← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl (fun i _ => ?_)
    cases h : r.testBit i.val <;> simp [tail,h]
  rw [h,onesIn_add 10 10,pop,pop10_ok _ (Nat.mod_lt r (by decide)),pop10_ok _ (by omega)]
  rfl

end
end LeanPool.ShortBinaryCodes.General.Class32
