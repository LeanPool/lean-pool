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

public import LeanPool.ShortBinaryCodes.Universal
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
import all LeanPool.ShortBinaryCodes.Universal
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Binary dual codes and the coefficient form of the MacWilliams identity.
The character is evaluated on every subset of a fixed cardinality, without
any restriction on the columns or on the weights of the original code.
-/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.BinaryDual
open Finset
noncomputable section
variable {n : ℕ}

open scoped Classical in
/-- Orthogonality for the standard dot product over the binary field. -/
def dual (C : Space n) : Space n where
  carrier := {v | ∀ x : C, ∑ i, v i * x.val i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw x
    simp only [Pi.add_apply, add_mul, sum_add_distrib, hv x, hw x, add_zero]
  smul_mem' := by
    intro a v hv x
    change ∑ i, a * v i * x.val i = 0
    calc
      _ = ∑ i, a * (v i * x.val i) := sum_congr rfl fun i _ => mul_assoc _ _ _
      _ = a * ∑ i, v i * x.val i := (Finset.mul_sum _ _ _).symm
      _ = 0 := (congrArg (a * ·) (hv x)).trans (mul_zero a)

open scoped Classical in
/-- Count actual words in the subspace. -/
def weightCount (C : Space n) (k : ℕ) : ℕ :=
  letI : Fintype C := Fintype.ofFinite C
  (univ.filter fun x : C => wt x.val = k).card

open scoped Classical in
/-- Count the actual codewords at a given distance from the centre. -/
def neighbours (D : Space n) (y : Fin n → ZMod 2) (k : ℕ) : ℕ :=
  letI : Fintype D := Fintype.ofFinite _
  (univ.filter fun x : D => wt (x.val + y) = k).card

open scoped Classical in
/-- The support formulation used in the character sum. -/
def checks (C : Space n) (T : Finset (Fin n)) : Prop :=
  ∀ x : C, ∑ i ∈ T, x.val i = 0

open scoped Classical in
/-- The binary indicator word of a subset of positions. -/
def binaryWord (T : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ T then 1 else 0

open scoped Classical in
theorem word_mem_iff (C : Space n) (T : Finset (Fin n)) :
    binaryWord T ∈ dual C ↔ checks C T := by
  change (∀ x : C, ∑ i, binaryWord T i * x.val i = 0) ↔ _
  simp only [binaryWord, ite_mul, one_mul, zero_mul, ← sum_filter, checks]
  simp

open scoped Classical in
theorem word_support (T : Finset (Fin n)) :
    (univ.filter fun i => binaryWord T i ≠ 0) = T := by
  ext i
  by_cases hi : i ∈ T <;> simp [binaryWord,hi]

open scoped Classical in
theorem support_word (v : Fin n → ZMod 2) :
    binaryWord (univ.filter fun i => v i ≠ 0) = v := by
  funext i
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (v i) with h|h <;>
    simp [binaryWord,h]

open scoped Classical in
/-- Every dual word has a unique support, including the empty support. -/
theorem count_supports (C : Space n) (k : ℕ) :
    weightCount (dual C) k =
      ((univ.powersetCard k).filter (checks C)).card := by
  let : Fintype (dual C) := Fintype.ofFinite _
  unfold weightCount
  refine card_bij' (fun x _ => univ.filter fun i => x.val i ≠ 0)
    (fun T h => ⟨binaryWord T,(word_mem_iff C T).mpr (mem_filter.mp h).2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    refine mem_filter.mpr ⟨mem_powersetCard_univ.mpr (mem_filter.mp hx).2,?_⟩
    rw [← word_mem_iff,support_word]
    exact x.property
  · intro T hT
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change wt (binaryWord T) = k
    rw [wt,word_support]
    exact mem_powersetCard_univ.mp (mem_filter.mp hT).1
  · exact fun x _ => Subtype.ext (support_word x.val)
  · exact fun T _ => word_support T

open scoped Classical in
/-- The coefficient of X^k in (1-X)^w (1+X)^(n-w). -/
def kraw (n w k : ℕ) : ℤ :=
  ∑ r ∈ range (k+1), (w.choose r : ℤ) * ((n-w).choose (k-r) : ℤ) * (-1)^r

open scoped Classical in
private theorem split_card (p : Fin n → Prop) [DecidablePred p] (k r : ℕ) (hr : r ≤ k) :
    ((univ.powersetCard k).filter fun T => (T.filter p).card = r).card =
      (univ.filter p).card.choose r * (n - (univ.filter p).card).choose (k-r) := by
  let q := fun i => ¬ p i
  let X := (univ.filter p).powersetCard r
  let Y := (univ.filter q).powersetCard (k-r)
  have eq : (X ×ˢ Y).card =
      (univ.filter p).card.choose r * (n - (univ.filter p).card).choose (k-r) := by
    have h := card_filter_add_card_filter_not (s := univ) p
    rw [card_univ,Fintype.card_fin] at h
    have hq : (univ.filter q).card = n - (univ.filter p).card := by
      unfold q
      omega
    dsimp only [X,Y]
    rw [card_product,card_powersetCard,card_powersetCard,hq]
  have split (a : Finset (Fin n) × Finset (Fin n)) (ha : a ∈ X ×ˢ Y) :
      Disjoint a.1 a.2 ∧ (a.1 ∪ a.2).filter p = a.1 ∧ (a.1 ∪ a.2).filter q = a.2 := by
    obtain ⟨ha,hb⟩ := mem_product.mp ha
    have hp : ∀ i ∈ a.1, p i :=
      fun _ hi => (mem_filter.mp ((mem_powersetCard.mp ha).1 hi)).2
    have hq : ∀ i ∈ a.2, ¬ p i :=
      fun _ hi => (mem_filter.mp ((mem_powersetCard.mp hb).1 hi)).2
    refine ⟨disjoint_left.mpr (fun i hi hj => hq i hj (hp i hi)),?_,?_⟩
    · rw [filter_union,filter_true_of_mem hp,filter_false_of_mem hq,union_empty]
    · have nh : ∀ i ∈ a.1, ¬ q i := fun i hi h => h (hp i hi)
      rw [filter_union,filter_false_of_mem nh,filter_true_of_mem hq,empty_union]
  rw [← eq]
  refine card_bij' (fun T _ => (T.filter p,T.filter q)) (fun a _ => a.1 ∪ a.2)
    ?_ ?_ (fun T _ => filter_union_filter_not_eq p T) ?_
  · intro T hT
    obtain ⟨hT,hp⟩ := mem_filter.mp hT
    have ht := mem_powersetCard_univ.mp hT
    have hq : (T.filter q).card = k-r := by
      have h := card_filter_add_card_filter_not (s := T) p
      unfold q
      omega
    exact mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨filter_subset_filter p (subset_univ _),hp⟩,
       mem_powersetCard.mpr ⟨filter_subset_filter q (subset_univ _),hq⟩⟩
  · intro a ha
    obtain ⟨dis,hp,_⟩ := split a ha
    obtain ⟨ha,hb⟩ := mem_product.mp ha
    have h1 := (mem_powersetCard.mp ha).2
    have h2 := (mem_powersetCard.mp hb).2
    refine mem_filter.mpr ⟨mem_powersetCard_univ.mpr ?_,by rw [hp,h1]⟩
    rw [card_union_of_disjoint dis,h1,h2,Nat.add_sub_of_le hr]
  · intro a ha
    exact Prod.ext (split a ha).2.1 (split a ha).2.2

open scoped Classical in
private theorem sign_word (w : Fin n → ZMod 2) (T : Finset (Fin n)) :
    sign (∑ i ∈ T, w i) = (-1 : ℤ)^(T.filter fun i => w i ≠ 0).card := by
  induction T using Finset.induction_on with
  | empty => simp [sign]
  | @insert i T hi ih =>
    rw [sum_insert hi,sign_add,ih,filter_insert]
    by_cases h : w i = 0
    · simp [h,sign]
    · have hu : i ∉ T.filter fun j => w j ≠ 0 := fun hv => hi (mem_filter.mp hv).1
      rw [ite_eq_left h,card_insert_of_notMem hu,pow_succ',show sign (w i) = -1 by simp [sign,h]]

open scoped Classical in
private theorem sign_sum (w : Fin n → ZMod 2) (k : ℕ) :
    (∑ T ∈ univ.powersetCard k, sign (∑ i ∈ T, w i)) = kraw n (wt w) k := by
  let r := fun T : Finset (Fin n) => (T.filter fun i => w i ≠ 0).card
  have maps (T) (hT : T ∈ univ.powersetCard k) : r T ∈ range (k+1) := by
    rw [mem_range,← mem_powersetCard_univ.mp hT]
    exact Nat.lt_succ_of_le (card_filter_le _ _)
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl ?_
  intro i hi
  have row (T) (hT : T ∈ (univ.powersetCard k).filter fun T => r T = i) :
      sign (∑ j ∈ T, w j) = (-1 : ℤ)^i :=
    (sign_word _ _).trans (congrArg ((-1 : ℤ)^·) (mem_filter.mp hT).2)
  rw [sum_eq_card_nsmul row,nsmul_eq_mul]
  unfold r wt
  rw [split_card _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi)),Nat.cast_mul]

open scoped Classical in
/-- All binary linear codes, all weights, including weight zero. -/
theorem macWilliams (C : Space n) [Fintype C] (k : ℕ) :
    (∑ x : C, kraw n (wt x.val) k) =
      (2 : ℤ)^Module.finrank (ZMod 2) C * weightCount (dual C) k := by
  have column (T : Finset (Fin n)) :
      (∑ x : C, sign (∑ i ∈ T, x.val i)) =
        if checks C T then (Fintype.card C : ℤ) else 0 := by
    let f : C →+ ZMod 2 :=
      { toFun := fun x => ∑ i ∈ T, x.val i
        map_zero' := by simp
        map_add' := fun x y => by simp [sum_add_distrib] }
    refine (orthogonal f).trans ?_
    exact if_congr Iff.rfl rfl rfl
  simp_rw [← sign_sum]
  rw [sum_comm]
  simp only [column,← sum_filter,sum_const,nsmul_eq_mul,← count_supports]
  rw [mul_comm,Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,Nat.cast_pow,Nat.cast_ofNat]

end
end LeanPool.ShortBinaryCodes.General.BinaryDual
