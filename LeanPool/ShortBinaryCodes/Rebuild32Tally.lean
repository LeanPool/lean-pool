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

public import LeanPool.ShortBinaryCodes.Rebuild32Two
public import LeanPool.ShortBinaryCodes.Rebuild32Q2Bits

/-! Deletion and inclusion of the last coordinate count every four-set once. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Rebuild32.Q2
open Finset Sep32 Sharp32 Mass32
open Odd32 (I idx)
noncomputable section

theorem two_iff (x : ℕ) : two x = true ↔ ExactlyTwo (fun j => x.testBit j = true) := by
  simpa [two] using drop_twice x

open scoped Classical in
/-- Exactly two indices survive the initial mask and every chosen coordinate. -/
def matchesTwo (m : I → ℕ) (a : ℕ) (s : Finset I) :=
  ExactlyTwo (fun j => a.testBit j = true ∧ ∀ i ∈ s, (m i).testBit j = true)

theorem empty_match (m : I → ℕ) (a : ℕ) : matchesTwo m a ∅ ↔ two a = true := by
  simp [matchesTwo,two_iff]

open scoped Classical in
theorem insert_match (m : I → ℕ) (a : ℕ) (s : Finset I) (i : I) :
    matchesTwo m a (insert i s) ↔ matchesTwo m (a &&& m i) s := by
  simp only [matchesTwo,forall_mem_insert,Nat.testBit_and,Bool.and_eq_true,and_assoc]

open scoped Classical in
/-- The initial segment of coordinates of index less than the bound. -/
def positions (n : ℕ) := (univ : Finset I).filter (fun i => i.val < n)

open scoped Classical in
private theorem idx_law (n : ℕ) (h : n < 32) :
    positions (n + 1) = insert (idx n) (positions n) ∧ idx n ∉ positions n := by
  constructor
  · ext i
    simp only [positions,mem_filter,mem_univ,true_and,mem_insert,idx,Fin.ext_iff,
      Nat.mod_eq_of_lt h]
    omega
  · simp [positions,idx,Nat.mod_eq_of_lt h]

open scoped Classical in
private theorem step (m : I → ℕ) (a : ℕ) (s : Finset I) (i : I) (h : i ∉ s) (k : ℕ) :
    ((powersetCard (k+1) (insert i s)).filter (matchesTwo m a)).card =
    ((powersetCard (k+1) s).filter (matchesTwo m a)).card +
    ((powersetCard k s).filter (matchesTwo m (a &&& m i))).card := by
  rw [powersetCard_succ_insert h,filter_union,filter_image]
  have dis : Disjoint
      ((powersetCard (k+1) s).filter (matchesTwo m a))
      (((powersetCard k s).filter fun t => matchesTwo m a (insert i t)).image (insert i)) := by
    refine disjoint_left.mpr ?_
    intro t ht ht'
    obtain ⟨r,_,rfl⟩ := mem_image.mp ht'
    exact h ((mem_powersetCard.mp (mem_filter.mp ht).1).1 (mem_insert_self _ _))
  rw [card_union_of_disjoint dis,card_image_of_injOn]
  · simp only [insert_match]
  · intro u hu v hv he
    have nu : i ∉ u := fun hi => h ((mem_powersetCard.mp (mem_filter.mp hu).1).1 hi)
    have nv : i ∉ v := fun hi => h ((mem_powersetCard.mp (mem_filter.mp hv).1).1 hi)
    simpa [nu,nv] using congrArg (fun t : Finset I => t.erase i) he

open scoped Classical in
theorem tally_eq (m : I → ℕ) (n : ℕ) (hn : n ≤ 32) (k a : ℕ) :
    tally m n k a = ((powersetCard k (positions n)).filter (matchesTwo m a)).card := by
  induction n generalizing k a with
  | zero =>
    have h0 : positions 0 = ∅ := by simp [positions]
    rw [h0]
    cases k with
    | zero => by_cases h : two a = true <;> simp [tally,filter_singleton,empty_match,h]
    | succ k =>
      rw [show powersetCard (k + 1) (∅ : Finset I) = ∅ from
        powersetCard_eq_empty.mpr (by simp)]
      simp [tally]
  | succ n ih =>
    cases k with
    | zero => by_cases h : two a = true <;> simp [tally,filter_singleton,empty_match,h]
    | succ k =>
      obtain ⟨e,he⟩ := idx_law n hn
      rw [e,step m a _ _ he,tally,ih (by omega),ih (by omega)]

end
end LeanPool.ShortBinaryCodes.General.Rebuild32.Q2
