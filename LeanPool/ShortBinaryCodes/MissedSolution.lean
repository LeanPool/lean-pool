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

public import LeanPool.ShortBinaryCodes.Sieve32Outer
public import LeanPool.ShortBinaryCodes.Sieve32Penultimate

/-! Binary linear codes of dimension ten with a position missed by every
word of weight twelve. All coordinates are permutable, including the missed
position. The length-31 statements need no specified position or weight set. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.Missed
open Finset
noncomputable section

/-- Binary words of length n. -/
abbrev W (n : ℕ) := Fin n → ZMod 2
/-- Linear subspaces of the binary word space. -/
abbrev Code (n : ℕ) := Submodule (ZMod 2) (W n)

open scoped Classical in
/-- Hamming weight, counted by the nonzero positions. -/
def wt {n : ℕ} (w : W n) := (univ.filter fun i => w i ≠ 0).card
open scoped Classical in
/-- All nonzero codewords have weight at least twelve. -/
def far {n : ℕ} (C : Code n) := ∀ x : C, x ≠ 0 → 12 ≤ wt x.val
/-- The binary dimension is ten. -/
def ten {n : ℕ} (C : Code n) := Module.finrank (ZMod 2) C = 10

open scoped Classical in
/-- All words in the code of weight twelve vanish at this position. -/
def gap (C : Code 32) (i : Fin 32) : Prop := ∀ w ∈ C, wt w = 12 → w i = 0
/-- Ten-dimensional length-32 codes of distance at least twelve with a missed position. -/
def Family (C : Code 32) : Prop := far C ∧ ten C ∧ ∃ i, gap C i

open scoped Classical in
/-- Coordinate pullback by the permutation identifies the two codes. -/
def Carries (C D : Code 32) (p : Equiv.Perm (Fin 32)) :=
  ∀ w : W 32, w ∈ C ↔ (fun i => w (p i)) ∈ D

/-- The two codes are equivalent under a permutation of all 32 positions. -/
def Equivalent (C D : Code 32) := ∃ p, Carries C D p
/-- Order of the group of coordinate permutations preserving the code. -/
def order (C : Code 32) := Nat.card {p // Carries C C p}

open scoped Classical in
/-- Some coordinate vanishes on the whole code. -/
def ZeroCol (C : Code 32) := ∃ i, ∀ w ∈ C, w i = 0
open scoped Classical in
/-- Two distinct positions agree on every word of the code. -/
def Repeated (C : Code 32) := ∃ i j, i ≠ j ∧ ∀ w ∈ C, w i = w j
open scoped Classical in
/-- All coordinate functionals are nonzero and pairwise distinct. -/
def Projective (C : Code 32) :=
  (∀ i : Fin 32, ∃ x : C, x.val i ≠ 0) ∧
  (∀ i j : Fin 32, i ≠ j → ∃ x : C, x.val i ≠ x.val j)

open scoped Classical in
/-- Three distinct coordinate functionals sum to zero. -/
def Triple (C : Code 32) :=
  ∃ a b c : Fin 32, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ w ∈ C, w a = w b + w c

open scoped Classical in
/-- A pair in increasing order, avoiding the marked position, sums to its functional. -/
def PairAt (C : Code 32) (i : Fin 32) (p : Fin 32 × Fin 32) :=
  p.1 < p.2 ∧ p.1 ≠ i ∧ p.2 ≠ i ∧ ∀ w ∈ C, w i = w p.1 + w p.2

open scoped Classical in
/-- Number of codewords having the specified weight. -/
def countAt (C : Code 32) (t : ℕ) :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun x : C => wt x.val = t).card

/-- The six frequencies at weights 12, 13, 16, 17, 20 and 21, in that order. -/
def Counts (C : Code 32) (a b c d e f : ℕ) :=
  countAt C 12 = a ∧ countAt C 13 = b ∧ countAt C 16 = c ∧
  countAt C 17 = d ∧ countAt C 20 = e ∧ countAt C 21 = f

/-- The all-ones word of length 32. -/
def one : W 32 := fun _ => 1
open scoped Classical in
/-- The binary unit vector supported at a given position. -/
def unit (i : Fin 32) : W 32 := fun j => if j = i then 1 else 0

/-- Every codeword has distance at least d from the specified word. -/
def AtLeast {n : ℕ} (C : Code n) (y : W n) (d : ℕ) : Prop :=
  ∀ x : C, d ≤ wt (x.val + y)

/-- The minimum distance from the word to the code is d. -/
def Exact {n : ℕ} (C : Code n) (y : W n) (d : ℕ) : Prop :=
  AtLeast C y d ∧ ∃ x : C, wt (x.val + y) = d

open scoped Classical in
/-- Predicted covering radius, twelve with a zero column and eleven otherwise. -/
def R (C : Code 32) := if ZeroCol C then 12 else 11
open scoped Classical in
/-- Predicted number of farthest cosets according to the column type. -/
def N (C : Code 32) := if ZeroCol C then 1 else if Repeated C then 3 else 2

/-- Complement a length-31 binary word. -/
def anti (y : W 31) : W 31 := fun i => y i + 1

/-- The two base types with ten choices of inserted column up to the base action. -/
abbrev Index := Bool × Fin 10

open scoped Classical in
/-- An exhaustive disjoint set of representatives with column invariants and group orders. -/
def Pattern (r : Index → Code 32) : Prop :=
  (∀ C, Family C ↔ ∃! j, Equivalent C (r j)) ∧
  ∀ j : Index, Family (r j) ∧
    (ZeroCol (r j) ↔ j.2 = 0) ∧ (Repeated (r j) ↔ j.2 = 3) ∧
    (Projective (r j) ↔ j.2 ≠ 0 ∧ j.2 ≠ 3) ∧
    (Triple (r j) ↔ j.2 = 5 ∨ j.2 = 7 ∨ j.2 = 8) ∧
    order (r j) = ![155,5,5,10,1,1,1,1,1,1] j.2

private theorem at_end (C : Code 32) (h : Family C) (y : W 32) :
    AtLeast C y (R C) ↔ General.Mass32.distance C y =
    General.Mass32.distance C General.Sharp32.ones := by
  obtain ⟨a,b,_⟩ := General.Sieve32.outer C h
  change General.Mass32.distance C General.Sharp32.ones = R C at b
  constructor
  · intro l
    exact le_antisymm (a y)
      (b.le.trans ((General.Deep32.dist_ge _ _ _).mpr l))
  · intro z
    exact (General.Deep32.dist_ge _ _ _).mp (z.trans b).ge

theorem classification :
    ∃ r, Pattern r :=
  by
  refine ⟨General.Mark32.rep,General.Mark32.class_iff,?_⟩
  intro j
  have g := General.Sharp32.Equivalent.refl (General.Mark32.rep j)
  obtain ⟨z,t,k⟩ := General.Mark32.kind j _ g
  exact ⟨General.Mark32.valid j,z,t,k,General.Bisect32.triple_shape j _ g,
    (General.Mark32.model_order j.1 j.2).trans
      (General.Mark32.size_formula j.2)⟩

open scoped Classical in
theorem gap_iff (C : Code 32) (d : far C) (k : ten C) (i : Fin 32) :
    gap C i ↔ ∀ w ∈ C, w i = 0 ↔ wt w % 2 = 0 :=
  General.Pin32.uncovered_iff C d k i

open scoped Classical in
theorem positions (C : Code 32) (h : Family C) :
    Nat.card {i : Fin 32 // gap C i} = if Repeated C then 2 else 1 :=
  General.Bisect32.number_uncovered C h

theorem triple_test (C : Code 32) (h : Family C) (i : Fin 32) (g : gap C i) :
    Triple C ↔ ∃! p, PairAt C i p :=
  General.Bisect32.pair_test h g

theorem mass :
    Nat.card {C : Code 32 // Family C} * 155 = 2017 * Nat.factorial 32 :=
  General.Mark32.labelled

theorem mass_by_type :
    Nat.card {C : Code 32 // Family C ∧ ZeroCol C} * 155 = 2 * Nat.factorial 32 ∧
    Nat.card {C : Code 32 // Family C ∧ Repeated C} * 155 = 31 * Nat.factorial 32 ∧
    Nat.card {C : Code 32 // Family C ∧ Projective C} * 155 = 1984 * Nat.factorial 32 :=
  General.Mark32.labelled_types

theorem mass_by_triple :
    Nat.card {C : Code 32 // Family C ∧ Triple C} * 155 = 930 * Nat.factorial 32 ∧
    Nat.card {C : Code 32 // Family C ∧ Projective C ∧ ¬Triple C} * 155 =
      1054 * Nat.factorial 32 :=
  General.Bisect32.triple_mass

open scoped Classical in
theorem weights (C : Code 32) (h : Family C) (w : W 32) (hw : w ∈ C) :
    wt w = 0 ∨ wt w = 12 ∨ wt w = 13 ∨ wt w = 16 ∨ wt w = 17 ∨
    wt w = 20 ∨ wt w = 21 :=
  General.Bisect32.all_weights C h w hw

theorem enumerator (C : Code 32) (h : Family C) :
    (ZeroCol C ∧ Counts C 310 0 527 0 186 0) ∨
    (Repeated C ∧ Counts C 190 120 255 272 66 120) ∨
    (Projective C ∧ Triple C ∧ Counts C 158 152 255 272 98 88) ∨
    (Projective C ∧ ¬Triple C ∧ Counts C 150 160 271 256 90 96) :=
  General.Bisect32.inventory C h

theorem radius (C : Code 32) (h : Family C) :
    (∀ y : W 32, ∃ x : C, wt (x.val + y) ≤ R C) ∧ Exact C one (R C) :=
  by
  obtain ⟨a,b,_⟩ := General.Sieve32.outer C h
  change General.Mass32.distance C General.Sharp32.ones = R C at b
  constructor
  · intro y
    obtain ⟨x,e⟩ := General.Mass32.nearest C y
    exact ⟨x,e.le.trans ((a y).trans_eq b)⟩
  · obtain ⟨x,e⟩ := General.Mass32.nearest C one
    exact ⟨(General.Deep32.dist_ge _ _ _).mp b.ge,x,e.trans b⟩

open scoped Classical in
theorem farthest (C : Code 32) (h : Family C) (y : W 32) :
    AtLeast C y (R C) ↔ y + one ∈ C ∨
      (¬ZeroCol C ∧ ∃ i, gap C i ∧ y + one + unit i ∈ C) :=
  (at_end C h y).trans ((General.Sieve32.outer C h).2.2.1 y)

open scoped Classical in
theorem farthest_count (C : Code 32) (h : Family C) :
    Nat.card {y : W 32 // AtLeast C y (R C)} = N C * 1024 :=
  by
  exact (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (at_end C h))).trans
    (General.Sieve32.outer C h).2.2.2

theorem last_pair (D : Code 31) (d : far D) (k : ten D) (y : W 31) :
    AtLeast D y 10 ↔ ∃ x : D, wt (x.val + anti y) ≤ 1 :=
  General.Sieve32.last_pair d k y

theorem penultimate (D : Code 31) (d : far D) (k : ten D) (y : W 31) :
    Exact D y 10 ↔ ∃ x : D, wt (x.val + anti y) = 1 :=
  General.Sieve32.ten_iff d k y

theorem layer_count (D : Code 31) (d : far D) (k : ten D) :
    Nat.card {y : W 31 // Exact D y 10} = 31 * 1024 :=
  General.Sieve32.ten_count d k

end
end LeanPool.ShortBinaryCodes.Missed
