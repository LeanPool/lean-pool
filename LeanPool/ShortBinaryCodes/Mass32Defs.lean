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

public import LeanPool.ShortBinaryCodes.All32
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.GetD

/-! Hamming layers of a binary linear code of length 32. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Mass32
open Finset
open Class32 (supp cancelFun)
noncomputable section

/-- Binary words on the 32 coordinates. -/
abbrev Vec32 := Class32.Word

/-- Hamming distance exactly j from the original linear subspace. -/
def layer (D : Space 32) (y : Vec32) (j : ℕ) : Prop :=
  (∀ x : D, j ≤ wt (x.val + y)) ∧ ∃ x : D, wt (x.val + y) = j

/-- Counts per 2048 ambient vectors, in increasing distance order. -/
def profile : List ℕ :=
  [1,32,496,4960,35960,201376,691920,842208,320199]

/-- Local intersection data for the words of weight 12. -/
def Intersections (D : Space 32) : Prop :=
  ∀ a : D, wt a.val = 12 →
    Nat.card {b : D // wt b.val = 12 ∧ (supp a.val ∩ supp b.val).card = 6} = 180

/-- Admissible odd centres comprise the entire odd-weight part of the cube. -/
def OddBound (D : Space 32) : Prop :=
  ∀ y : Vec32, wt y % 2 = 1 → ∃ x : D, wt (x.val + y) ≤ 7

open scoped Classical in
/-- The number of actual codewords at a fixed Hamming distance from a centre. -/
def near (D : Space 32) (y : Vec32) (j : ℕ) : Finset D :=
  letI : Fintype D := Fintype.ofFinite _
  univ.filter fun x : D => wt (x.val + y) = j

open scoped Classical in
theorem mem_near {D : Space 32} {x : D} {y : Vec32} {j : ℕ} :
    x ∈ near D y j ↔ wt (x.val + y) = j := by simp [near]

open scoped Classical in
theorem hamming (x y : Vec32) :
    wt (x + y) = (univ.filter fun i => x i ≠ y i).card := by
  have bit : ∀ a b : ZMod 2, a+b ≠ 0 ↔ a ≠ b := by decide
  simp only [wt,Pi.add_apply,bit]

theorem attained (D : Space 32) (y : Vec32) : ∃ j : ℕ, ∃ x : D, wt (x.val + y) = j :=
  ⟨_,0,rfl⟩

open scoped Classical in
/-- Minimum Hamming distance from the given word to a codeword. -/
def distance (D : Space 32) (y : Vec32) : ℕ := Nat.find (attained D y)

open scoped Classical in
theorem nearest (D : Space 32) (y : Vec32) : ∃ x : D, wt (x.val + y) = distance D y :=
  Nat.find_spec (attained D y)

open scoped Classical in
theorem distance_le (D : Space 32) (y : Vec32) (x : D) :
    distance D y ≤ wt (x.val + y) := Nat.find_min' (attained D y) ⟨x,rfl⟩

theorem layer_iff (D : Space 32) (y : Vec32) (j : ℕ) :
    layer D y j ↔ distance D y = j := by
  constructor
  · rintro ⟨l,x,hx⟩
    obtain ⟨z,hz⟩ := nearest D y
    exact le_antisymm ((distance_le D y x).trans_eq hx) ((l z).trans_eq hz)
  · rintro rfl
    exact ⟨distance_le D y,nearest D y⟩

open scoped Classical in
/-- A common cardinality identity, with no large finite enumeration. -/
theorem nat_card_eq_sum {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Nat.card {x : α // P x} = ∑ x : α, if P x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]

open scoped Classical in
theorem layer_card (D : Space 32) (j : ℕ) :
    Nat.card {y : Vec32 // layer D y j} = ∑ y : Vec32, if distance D y = j then 1 else 0 := by
  rw [nat_card_eq_sum]
  apply sum_congr rfl
  intro y _
  exact if_congr (layer_iff D y j) rfl rfl

theorem total_words (D : Space 32) (hk : Module.finrank (ZMod 2) D = 11) :
    Nat.card D = 2048 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),hk,Nat.card_eq_fintype_card,ZMod.card]
  decide

end
end LeanPool.ShortBinaryCodes.General.Mass32
