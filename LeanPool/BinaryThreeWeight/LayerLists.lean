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

public import LeanPool.BinaryThreeWeight.PairAtlas
import Mathlib.Tactic.FinCases

/-! Recover an ordered word for each of the six cells without assuming
that the projection is injective. Repeated cells consume separate points. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
open Finset Anchor

/-- The base-four encoding of a cell outside block `i`. -/
def cellNo (i : Block) (v : Point) : ℕ :=
  (atBlock (left i) v).val + 4*(atBlock (right i) v).val

theorem cell_lt (i : Block) (v : Point) : cellNo i v < 16 := by unfold cellNo; omega

open scoped Classical in
private theorem count_map {α : Type} (xs : List α) (f : α → ℕ) (n : ℕ) :
    (((xs.map f).count n) : ℤ) = (xs.map fun v => if f v = n then (1:ℤ) else 0).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases h : f a = n
    · simp [h,ih,add_comm]
    simp [h,ih]

open scoped Classical in
theorem cell_mult (S : Finset Point) (i : Block) (x y : J) :
    (((S.toList.map (cellNo i)).count (x.val + 4*y.val)) : ℤ) = table i S x y := by
  rw [count_map,Finset.sum_map_toList,table]
  apply sum_congr rfl
  intro v _
  unfold cellNo
  have eq : ∀ a b c d : J, a.val + 4*b.val = c.val + 4*d.val ↔ c = a ∧ d = b := by decide +kernel
  simp only [eq,ite_and]

private theorem lift_order {α : Type} (f : α → ℕ) (xs : List α) (ys : List ℕ)
    (hp : (xs.map f).Perm ys) :
    ∃ zs : List α, zs.Perm xs ∧ zs.map f = ys := by
  induction ys generalizing xs with
  | nil =>
    have : xs = [] := by simpa using hp.length_eq
    exact ⟨xs,.refl _,by simp [this]⟩
  | cons a ys ih =>
    classical
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp (hp.mem_iff.mpr (List.mem_cons_self ..))
    have k := ((List.perm_cons_erase hx).map f).symm.trans hp
    rw [List.map_cons,eq] at k
    obtain ⟨zs,perm,e⟩ := ih _ k.cons_inv
    exact ⟨x::zs,(perm.cons _).trans (List.perm_cons_erase hx).symm,by simp [e,eq]⟩

/-- Check that every cell number is below sixteen. -/
def smallCells (cells : List ℕ) : Bool := cells.all (fun c => decide (c < 16))

open scoped Classical in
theorem ordered {S : Finset Point} {i : Block} {cells : List ℕ}
    (valid : smallCells cells = true) (eq : table i S = counted cells) :
    ∃ vs : List Point, vs.Perm S.toList ∧ vs.map (cellNo i) = cells := by
  apply lift_order
  apply List.perm_iff_count.mpr
  intro n
  by_cases hn : n < 16
  · let x : J := ⟨n%4,by omega⟩
    let y : J := ⟨n/4,by omega⟩
    have h := cell_mult S i x y
    rw [eq,counted,show x.val + 4*y.val = n by unfold x y; dsimp; omega] at h
    omega
  have na : n ∉ S.toList.map (cellNo i) := by
    intro mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact hn (cell_lt i v)
  have nb : n ∉ cells := fun m => hn (of_decide_eq_true (List.all_eq_true.mp valid n m))
  simp [List.count_eq_zero_of_not_mem na,List.count_eq_zero_of_not_mem nb]

open scoped Classical in
/-- Insert digit `a` at block `i` of the encoded cell. -/
def fillDigit (i : Block) (c a : ℕ) : ℕ :=
  if i = 0 then a + 4*c else if i = 1 then c%4 + 4*a + 16*(c/4) else c + 16*a

theorem number_cell (i : Block) (v : Point) :
    fillDigit i (cellNo i v) (atBlock i v).val = value v := by
  obtain ⟨n,rfl⟩ := onto_pt v
  rw [value_pt]
  revert n i
  decide +kernel

/-- All lists obtained by filling each missing block with a digit from zero through three. -/
def choices4 (i : Block) : List ℕ → List (List ℕ)
  | [] => [[]]
  | c::cs => [0,1,2,3].flatMap fun a => (choices4 i cs).map (fillDigit i c a :: ·)

/-- Lists with the first missing digit fixed to zero and the others arbitrary. -/
def anchored4 (i : Block) : List ℕ → List (List ℕ)
  | [] => [[]]
  | c::cs => (choices4 i cs).map (fillDigit i c 0 :: ·)

open scoped Classical in
theorem all_fills (vs : List Point) (i : Block) :
    vs.map value ∈ choices4 i (vs.map (cellNo i)) := by
  induction vs with
  | nil => simp [choices4]
  | cons v vs ih =>
    have h : (atBlock i v).val ∈ ([0,1,2,3] : List ℕ) := by
      simp only [List.mem_cons,List.not_mem_nil]
      omega
    rw [List.map_cons, List.map_cons,choices4]
    exact List.mem_flatMap.mpr ⟨_,h,List.mem_map.mpr ⟨_,ih,by rw [number_cell]⟩⟩

open scoped Classical in
theorem anchored_fills {i : Block} {v : Point} {vs : List Point}
    (z : atBlock i v = 0) :
    (v::vs).map value ∈ anchored4 i ((v::vs).map (cellNo i)) := by
  have h := number_cell i v
  rw [z] at h
  rw [List.map_cons,List.map_cons,anchored4]
  exact List.mem_map.mpr ⟨_,all_fills vs i,congrArg (· :: vs.map value) h⟩

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Grid
