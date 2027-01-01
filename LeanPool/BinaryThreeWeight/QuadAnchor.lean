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

public import LeanPool.BinaryThreeWeight.PairAnchor
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-! A canonical enumeration of four-point origin layers. -/
@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Anchor
open Finset Grid

/-- The point encoded by the six least significant bits of `n`. -/
def readPt (n : ℕ) := ptOf ⟨n%64,Nat.mod_lt _ (by decide)⟩

theorem read_value (v : Point) : readPt (value v) = v := by
  obtain ⟨n,rfl⟩ := onto_pt v
  rw [value_pt,readPt]
  exact congrArg ptOf (Fin.ext (Nat.mod_eq_of_lt n.isLt))

theorem value_lt (v : Point) : value v < 64 := by
  obtain ⟨n,rfl⟩ := onto_pt v
  rw [value_pt]
  exact n.isLt

theorem injective_value : Function.Injective value := Function.LeftInverse.injective read_value

theorem value_zero : value 0 = 0 := by rfl

theorem value_bit (v : Point) (j : Fin 6) :
    (value v).testBit j.val = decide (v (unit j) = 1) := by
  obtain ⟨n,rfl⟩ := onto_pt v
  rw [value_pt,ptOf,word_unit]
  revert n j
  decide +kernel

open scoped Classical in
theorem value_add (u v : Point) : value (u + v) = value u ^^^ value v := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_xor]
  by_cases hn : n < 6
  · let j : Fin 6 := ⟨n,hn⟩
    rw [value_bit _ j,value_bit _ j,value_bit _ j,LinearMap.add_apply]
    exact (by decide : ∀ a b : F, decide (a+b=1) =
      (decide (a=1) ^^ decide (b=1))) _ _
  have h (x : Point) : (value x).testBit n = false := by
    apply Nat.testBit_lt_two_pow
    exact lt_of_lt_of_le (value_lt _) (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 6 ≤ n from by omega))
  rw [h,h,h]
  rfl

/-- Reject exactly those pairs whose bitwise exclusive-or is 1, 2, 4, 8, 16 or 32. -/
def far (x y : ℕ) : Bool := !(4295033110 : ℕ).testBit (x ^^^ y)
open scoped Classical in
/-- The sign read from the first diagonal mask for `a = 1`, and the second mask otherwise. -/
def light (a : J) (x : ℕ) : ℤ :=
  if (if a = 1 then 11936045732788001370 else 14714328927833961420 : ℕ).testBit x
  then -1 else 1

theorem light_value (a : J) (ha : a = 1 ∨ a = 2) (v : Point) :
    bitSign (v (diag a)) = light a (value v) := by
  obtain ⟨n,rfl⟩ := onto_pt v
  rw [value_pt]
  rcases ha with rfl|rfl <;> revert n <;> decide +kernel

open scoped Classical in
theorem far_of_units {P : Prefix} (c : Candidate 1 P)
    (x y : ℕ) (hx : x ∈ (P 0).image value) (hy : y ∈ (P 0).image value) :
    far x y = true := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  rw [far,← value_add]
  have check : ∀ n : Word, (4295033110 : ℕ).testBit n.val →
      ∃ j : Fin 6, n.val = value (LinearMap.proj j) := by decide +kernel
  by_contra h
  have f : (4295033110 : ℕ).testBit (value (u+v)) = true := by simpa using h
  obtain ⟨j,hj⟩ := check ⟨_,value_lt (u+v)⟩ f
  exact c.units 0 (.inl rfl) _ hu _ hv j (injective_value hj)

/-- The power of two with exponent `x`. -/
def weight (x : ℕ) := (1 : ℕ) <<< x
open scoped Classical in
/-- The sum of the bit weights of the points in the zero layer. -/
def score (P : Prefix) := ∑ v ∈ P 0, weight (value v)

open scoped Classical in
/-- Apply the selected permutation of the six bits to an encoded point. -/
def shuffle (i : Fin 3) (x : ℕ) : ℕ :=
  if i = 0 then (x &&& 48) ||| ((x &&& 12) >>> 2) ||| ((x &&& 3) <<< 2)
  else if i = 1 then (x &&& 3) ||| ((x &&& 48) >>> 2) ||| ((x &&& 12) <<< 2)
  else ((x &&& 21) <<< 1) ||| ((x &&& 42) >>> 1)

theorem value_moved (i : Fin 3) (v : Point) : value (moved i v) = shuffle i (value v) := by
  obtain ⟨n,rfl⟩ := onto_pt v
  rw [value_pt]
  revert i n
  decide +kernel

/-- Compose the listed block transformations with the fixed shear. -/
def rotate (L : List (Fin 3)) : Sym :=
  L.foldr (fun i g => g.after (Sym.changeBlock i)) (Sym.shear 0)
/-- Apply the listed coordinate shuffles by a right fold. -/
def permute (L : List (Fin 3)) (x : ℕ) := L.foldr shuffle x

theorem permute_eq (L : List (Fin 3)) (v : Point) :
    value (v.comp (rotate L).E.toLinearMap) = permute L (value v) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change value (moved i (v.comp (rotate L).E.toLinearMap)) = shuffle i _
    rw [value_moved,ih]
    rfl

open scoped Classical in
theorem origin_score (P : Prefix) (v : Point) (L : List (Fin 3)) :
    score ((rotate L).act v P) =
      ∑ x ∈ (P 0).image value, weight (permute L (x ^^^ value v)) := by
  let g := rotate L
  have z : g.back 0 = 0 := by ext; simp [Sym.back]
  have eq (u : Point) : g.move v 0 u = (u+v).comp g.E.toLinearMap := by
    ext t
    simp [Sym.move,Sym.delta,z]
  have inj : Function.Injective (g.move v 0) := by
    intro u w e
    rw [eq,eq] at e
    have t : u+v = w+v := by
      apply LinearMap.ext
      intro x
      simpa using DFunLike.congr_fun e (g.E.symm x)
    exact add_right_cancel t
  unfold score
  change (∑ x ∈ g.act v P 0, weight (value x)) = _
  rw [Sym.act,z,sum_image inj.injOn,sum_image injective_value.injOn]
  apply sum_congr rfl
  intro u _
  rw [eq,permute_eq,value_add]

/-- The twelve sequences of block moves tested in the minimality check. -/
def group : List (List (Fin 3)) :=
  [[],[0],[1],[2],[0,1],[1,0],[0,1,0],[0,2],[1,2],[0,1,2],[1,0,2],[0,1,0,2]]

/-- The four encoded points `0`, `x`, `y` and `z` in this order. -/
def quad (x y z : ℕ) := [0,x,y,z]
/-- Check that the four signs for the given diagonal character sum to zero. -/
def okLight (x y z : ℕ) (i : J) : Bool :=
  decide (1 + (light i x + (light i y + light i z)) = 0)
/-- Check both sign sums and separation of all six pairs of points. -/
def sparse (x y z : ℕ) : Bool :=
  okLight x y z 1 && okLight x y z 2 && far 0 x && far 0 y && far 0 z &&
    far x y && far x z && far y z
/-- Check the origin layer score against the listed permutations and translations. -/
def isMin (x y z : ℕ) : Bool :=
  let base := weight 0 + (weight x + (weight y + weight z))
  group.all fun g => (quad x y z).all fun a =>
    decide (base ≤ weight (permute g a) + (weight (permute g (x ^^^ a)) +
      (weight (permute g (y ^^^ a)) + weight (permute g (z ^^^ a)))))

/-- Require both the sparsity and minimality checks to succeed. -/
def possible (x y z : ℕ) : Bool := sparse x y z && isMin x y z

open scoped Classical in
/-- Accepted origin lists `[0, x, y, z]` with `x < y < z < 64`. -/
def anchorsAt (x : ℕ) : List (List ℕ) :=
  (List.range' (x+1) (63-x)).flatMap fun y =>
    (List.range' (y+1) (63-y)).flatMap fun z =>
      if possible x y z then [quad x y z] else []
/-- Collect the accepted origin lists for each first positive value below 64. -/
def anchors : List (List ℕ) := (List.range' 1 63).flatMap anchorsAt

open scoped Classical in
private theorem sum_four {α : Type} [AddCommMonoid α] {x y z : ℕ}
    (hx : 0 < x) (hy : x < y) (hz : y < z) (f : ℕ → α) :
    ∑ t ∈ ({0,x,y,z} : Finset ℕ), f t = f 0 + (f x + (f y + f z)) := by
  rw [sum_insert (by simp; omega),sum_insert (by simp; omega),sum_insert (by simp; omega),
    sum_singleton]

open scoped Classical in
private theorem form_four {P : Prefix} (c : Candidate 1 P) :
    ∃ x y z : ℕ, 0 < x ∧ x < y ∧ y < z ∧ z < 64 ∧ (P 0).image value = {0,x,y,z} := by
  let S := (P 0).image value
  have h := c.number 0 (.inl rfl)
  change ((P 0).card : ℤ) = 4 at h
  have zero : 0 ∈ S := mem_image.mpr ⟨0,c.origin,value_zero⟩
  have sz : S.card = 4 := by rw [show S = (P 0).image value from rfl,
    card_image_of_injOn injective_value.injOn]; omega
  let E := S.erase 0
  have N : E.sort.length = 3 := by
    unfold E; rw [length_sort,card_erase_of_mem zero,sz]
  have exists_list (L : List ℕ) (hL : L.length = 3) : ∃ x y z, L = [x,y,z] := by
    rcases L with _|⟨x,L⟩
    · simp at hL
    rcases L with _|⟨y,L⟩
    · simp at hL
    rcases L with _|⟨z,L⟩
    · simp at hL
    have tail_nil : L = [] := by simpa using hL
    exact ⟨x, y, z, by rw [tail_nil]⟩
  obtain ⟨x,y,z,e⟩ := exists_list E.sort N
  have l := E.sortedLT_sort
  rw [e,List.sortedLT_iff_pairwise] at l
  have a : x < y := (List.pairwise_cons.mp l).1 y (by simp)
  have b : y < z := (List.pairwise_cons.mp (List.pairwise_cons.mp l).2).1 z (by simp)
  have ne : x ≠ 0 := (mem_erase.mp (show x ∈ E by rw [← E.mem_sort (· ≤ ·),e]; simp)).1
  have eq : S = {0,x,y,z} := by
    have t : E = {x,y,z} := by rw [← E.sort_toFinset (· ≤ ·),e]; simp
    rw [← insert_erase zero]
    exact congrArg (insert 0) t
  obtain ⟨v,_,ev⟩ := mem_image.mp (show z ∈ S by simp [eq])
  exact ⟨x,y,z,Nat.pos_of_ne_zero ne,a,b,ev ▸ value_lt v,eq⟩

open scoped Classical in
theorem four_point_coverage {P : Prefix} (c : Candidate 1 P)
    (mn : ∀ (g : Sym) (a : Point), a ∈ P 0 → score P ≤ score (g.act a P)) :
    ∃ L ∈ anchors, (P 0).image value = L.toFinset := by
  obtain ⟨x,y,z,hx,hy,hz,h64,eq⟩ := form_four c
  have hl (a : J) (ha : a = 1 ∨ a = 2) : okLight x y z a = true := by
    have t := balance c 0 (.inl rfl) a ha
    have e : (∑ n ∈ (P 0).image value, light a n) = 0 := by
      rw [sum_image injective_value.injOn]
      simp_rw [← light_value _ ha]
      exact t
    have z0 : light a 0 = 1 := by rcases ha with rfl|rfl <;> decide
    rw [eq,sum_four hx hy hz,z0] at e
    exact decide_eq_true e
  have sh : sparse x y z = true := by
    have a : 0 ∈ (P 0).image value := by simp [eq]
    have b : x ∈ (P 0).image value := by simp [eq]
    have d : y ∈ (P 0).image value := by simp [eq]
    have f : z ∈ (P 0).image value := by simp [eq]
    simp only [sparse,hl 1 (.inl rfl),hl 2 (.inr rfl),far_of_units c _ _ a b,
      far_of_units c _ _ a d,far_of_units c _ _ a f,far_of_units c _ _ b d,
      far_of_units c _ _ b f,far_of_units c _ _ d f,Bool.and_self]
  have low : isMin x y z = true := by
    simp only [isMin,List.all_eq_true,decide_eq_true_eq]
    intro L _ a ha
    have hm : a ∈ (P 0).image value := by simpa [quad,eq] using ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    have m := mn (rotate L) u hu
    have base : score P = ∑ n ∈ (P 0).image value, weight n :=
      (sum_image injective_value.injOn).symm
    rw [base,origin_score,eq,sum_four hx hy hz,sum_four hx hy hz,Nat.zero_xor] at m
    exact m
  have ok : possible x y z = true := by rw [possible,sh,low]; rfl
  refine ⟨quad x y z,?_,by simp [quad,eq]⟩
  refine List.mem_flatMap.mpr ⟨x,List.mem_range'_1.mpr ⟨hx,by omega⟩,?_⟩
  refine List.mem_flatMap.mpr ⟨y,List.mem_range'_1.mpr ⟨hy,by omega⟩,?_⟩
  refine List.mem_flatMap.mpr ⟨z,List.mem_range'_1.mpr ⟨hz,by omega⟩,?_⟩
  rw [ite_eq_left ok]
  exact List.mem_singleton_self _

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Anchor
