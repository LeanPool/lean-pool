/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.Energy
import all LeanPool.ColumnGeometry.Energy
import all LeanPool.ColumnGeometry.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Column triples with a prescribed sum

For each additive functional on an eight-dimensional code we count ordered triples
of positions whose evaluations add to that functional. Repetitions are allowed.
A second count uses increasing positions and excludes the target from all three slots.

The cubic character sum gives the first count. For the second, fixing a slot to
the target forces the two remaining labels to agree. Inclusion-exclusion then
leaves six orders for every increasing triple.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry.PairEnergy

open Finset

noncomputable section

variable (C : Code) (u : Label C)

open scoped Classical in
/-- Number of positions with the target label. -/
private def targetMultiplicity : ℤ := ∑ i, if col C i = u then (1 : ℤ) else 0

open scoped Classical in
/-- Indicator for an ordered triple whose labels sum to the target. -/
private def tripleHit (i j k : Position) : ℤ :=
  if col C i + col C j + col C k = u then 1 else 0

/-- Count all triples, including repeated positions. -/
private def orderedCount := ∑ i, ∑ j, ∑ k, tripleHit C u i j k

open scoped Classical in
/-- Indicator for a hit in increasing order with no target column. -/
private def increasingHit (i j k : Position) : ℤ :=
  if i < j ∧ j < k ∧ col C i ≠ u ∧ col C j ≠ u ∧ col C k ≠ u then
    tripleHit C u i j k
  else 0

/-- Count increasing triples avoiding the target at every position. -/
private def increasingCount := ∑ i, ∑ j, ∑ k, increasingHit C u i j k

private theorem label_twice (a : Label C) : a + a = 0 := by
  apply AddMonoidHom.ext
  intro x
  exact (by decide : ∀ b : ZMod 2, b + b = 0) (a x)

private theorem label_sum_zero (a b : Label C) : a + b = 0 ↔ a = b := by
  rw [← label_twice C b]
  exact add_right_cancel_iff

open scoped Classical in
private theorem character_product [Fintype C] (size : Fintype.card C = 256) (a : Label C) :
    (∑ x : C, sign (a x) * sign (u x)) = 256 * (if a = u then (1 : ℤ) else 0) := by
  simp only [← sign_add, ← AddMonoidHom.add_apply]
  rw [char, size, label_sum_zero]
  split <;> norm_num

open scoped Classical in
private theorem linear_transform [Fintype C] (size : Fintype.card C = 256) :
    (∑ x : C, signedWeight x.val * sign (u x)) = 256 * targetMultiplicity C u := by
  unfold signedWeight targetMultiplicity
  simp only [sum_mul]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun i _ => character_product C u size (col C i)

open scoped Classical in
private theorem cubic_transform [Fintype C] (size : Fintype.card C = 256) :
    (∑ x : C, signedWeight x.val ^ 3 * sign (u x)) = 256 * orderedCount C u := by
  have row (x : C) : signedWeight x.val ^ 3 * sign (u x) =
      ∑ i, ∑ j, ∑ k, sign (x.val i) * sign (x.val j) * sign (x.val k) * sign (u x) := by
    simp only [← sum_mul, ← mul_sum, signedWeight]
    ring
  simp_rw [row]
  unfold orderedCount
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro k _
  have h := character_product C u size (col C i + col C j + col C k)
  simp only [AddMonoidHom.add_apply, sign_add] at h
  exact h

open scoped Classical in
private theorem translation_ordered (dim : Module.finrank (ZMod 2) C = 8)
    (hw : AllowedWeights C) :
    orderedCount C u = 420 + 64 * targetMultiplicity C u := by
  let : Fintype C := Fintype.ofFinite C
  have size : Fintype.card C = 256 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), dim, ZMod.card]
    decide
  have one := linear_transform C u size
  have cube := cubic_transform C u size
  have eq (x : C) : signedWeight x.val ^ 3 * sign (u x) =
      64 * (signedWeight x.val * sign (u x)) + if x = 0 then 107520 else 0 := by
    by_cases z : x = 0
    · subst x; simp [signed_eq, weight, sign]
    rw [ite_eq_right z, signed_eq]
    rcases hw x z with h | h | h <;> rw [h] <;> norm_num <;> ring
  simp_rw [eq] at cube
  rw [sum_add_distrib, ← mul_sum, one] at cube
  simp at cube
  omega

open scoped Classical in
private theorem equal_pair_sum :
    (∑ i, ∑ j, if col C i = col C j then (1 : ℤ) else 0) = 48 + 2 * count C 0 := by
  let b (i j : Position) : ℤ := if i < j ∧ col C i = col C j then 1 else 0
  have row (i j : Position) : (if col C i = col C j then (1 : ℤ) else 0) =
      (if i = j then 1 else 0) + b i j + b j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [b, h, h.ne, not_lt.mpr h.le]
    · subst j; simp [b]
    · simp [b, h, h.ne', not_lt.mpr h.le, eq_comm]
  have rev : (∑ i, ∑ j, b j i) = ∑ i, ∑ j, b i j := sum_comm
  have pairs : count C 0 = ∑ i, ∑ j, b i j := by simp [count, label_sum_zero, b]
  simp_rw [row]
  simp only [sum_add_distrib, rev, pairs]
  simp [Position, two_mul, add_assoc]

/-- Sum a function over the full cube of positions. -/
private def sumPositions (g : Position → Position → Position → ℤ) :=
  ∑ i, ∑ j, ∑ k, g i j k

private theorem sum_rotate (g : Position → Position → Position → ℤ) :
    sumPositions (fun i j k => g j k i) = sumPositions g := by
  unfold sumPositions
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem sum_flip (g : Position → Position → Position → ℤ) :
    sumPositions (fun i j k => g j i k) = sumPositions g := sum_comm

open scoped Classical in
/-- A hit avoiding the target in every slot, with no order restriction. -/
private def avoidingHit (i j k : Position) : ℤ :=
  if col C i ≠ u ∧ col C j ≠ u ∧ col C k ≠ u then tripleHit C u i j k else 0

private theorem one_increasing_order (i j k : Position) (x : i ≠ j) (y : j ≠ k) (z : i ≠ k) :
    1 = (if i < j ∧ j < k then (1 : ℤ) else 0) +
      (if j < k ∧ k < i then 1 else 0) + (if k < i ∧ i < j then 1 else 0) +
      (if j < i ∧ i < k then 1 else 0) + (if k < j ∧ j < i then 1 else 0) +
      (if i < k ∧ k < j then 1 else 0) := by
  rcases lt_or_gt_of_ne x with a | a <;>
    rcases lt_or_gt_of_ne y with b | b <;>
    rcases lt_or_gt_of_ne z with c | c <;>
    first
    | exact (lt_asymm (lt_trans a b) c).elim
    | exact (lt_asymm (lt_trans b a) c).elim
    | simp [a, b, c, not_lt.mpr a.le, not_lt.mpr b.le, not_lt.mpr c.le]

open scoped Classical in
private theorem avoiding_row (i j k : Position) :
    avoidingHit C u i j k =
      increasingHit C u i j k + increasingHit C u j k i + increasingHit C u k i j +
      increasingHit C u j i k + increasingHit C u k j i + increasingHit C u i k j := by
  have ij : col C j + col C i = col C i + col C j := add_comm _ _
  have jk : col C j + col C k + col C i = col C i + col C j + col C k := by ac_rfl
  have ki : col C k + col C i + col C j = col C i + col C j + col C k := by ac_rfl
  have ik : col C i + col C k + col C j = col C i + col C j + col C k := by ac_rfl
  have kj : col C k + col C j + col C i = col C i + col C j + col C k := by ac_rfl
  simp only [avoidingHit, increasingHit, tripleHit, jk, ki, ik, kj, ij]
  by_cases h : col C i + col C j + col C k = u
  · rw [ite_eq_left h]
    by_cases a : col C i = u
    · simp [a]
    by_cases b : col C j = u
    · simp [b]
    by_cases c : col C k = u
    · simp [c]
    -- Equal positions would force the remaining column to be the target.
    have x : i ≠ j := by rintro rfl; rw [label_twice, zero_add] at h; exact c h
    have y : j ≠ k := by rintro rfl; rw [add_assoc, label_twice, add_zero] at h; exact a h
    have z : i ≠ k := by rintro rfl; rw [← ik, label_twice, zero_add] at h; exact b h
    simp only [a, b, c, ne_eq, not_false_eq_true, and_true, ite_true]
    exact one_increasing_order i j k x y z
  · simp [h]

private theorem avoiding_sum :
    sumPositions (avoidingHit C u) = 6 * increasingCount C u := by
  have r1 := sum_rotate (increasingHit C u)
  have r2 := (sum_rotate (fun i j k => increasingHit C u j k i)).trans r1
  have r3 := sum_flip (increasingHit C u)
  have r4 := (sum_rotate (fun i j k => increasingHit C u j i k)).trans r3
  have r5 := (sum_rotate (fun i j k => increasingHit C u k j i)).trans r4
  unfold sumPositions at *
  simp only [avoiding_row, sum_add_distrib, r1, r2, r3, r4, r5]
  unfold increasingCount
  ring

open scoped Classical in
/-- Indicator for an individual target column. -/
private def targetHit (i : Position) : ℤ := if col C i = u then 1 else 0

open scoped Classical in
/-- A hit with its first column equal to the target. -/
private def firstHit (i j k : Position) : ℤ :=
  targetHit C u i * (if col C j = col C k then 1 else 0)

open scoped Classical in
private theorem ordered_row (i j k : Position) :
    tripleHit C u i j k = avoidingHit C u i j k +
      firstHit C u i j k + firstHit C u j k i + firstHit C u k i j -
        2 * targetHit C u i * targetHit C u j * targetHit C u k := by
  have t : col C i + col C j + col C k = u ↔ col C i + col C j + col C k + u = 0 :=
    (label_sum_zero C _ _).symm
  simp only [tripleHit, avoidingHit, firstHit, targetHit, t]
  by_cases a : col C i = u
  · have s : col C i + col C j + col C k + u = col C j + col C k := by
      rw [a]
      calc
        _ = u + u + (col C j + col C k) := by ac_rfl
        _ = _ := by rw [label_twice, zero_add]
    simp only [s, label_sum_zero]
    by_cases b : col C j = u
    · by_cases c : col C k = u
      · norm_num [a, b, c]
      · simp [a, b, c]
    simp [a, b, Ne.symm b]
  by_cases b : col C j = u
  · have s : col C i + col C j + col C k + u = col C k + col C i := by
      rw [b]
      calc
        _ = u + u + (col C k + col C i) := by ac_rfl
        _ = _ := by rw [label_twice, zero_add]
    simp only [s, label_sum_zero]
    simp [a, b]
  by_cases c : col C k = u
  · simp [a, b, c, add_assoc, label_twice, label_sum_zero]
  simp [a, b, c]

open scoped Classical in
private theorem first_hit_sum :
    sumPositions (firstHit C u) = targetMultiplicity C u * (48 + 2 * count C 0) := by
  simp only [sumPositions, firstHit, ← mul_sum, ← sum_mul, equal_pair_sum,
    targetMultiplicity, targetHit]

open scoped Classical in
private theorem translation_distinct (dim : Module.finrank (ZMod 2) C = 8)
    (hw : AllowedWeights C) :
    6 * increasingCount C u = 420 - 80 * targetMultiplicity C u -
      6 * targetMultiplicity C u * count C 0 + 2 * targetMultiplicity C u ^ 3 := by
  have r1 := sum_rotate (firstHit C u)
  have r2 := (sum_rotate (fun i j k => firstHit C u j k i)).trans r1
  have p := first_hit_sum C u
  have m := avoiding_sum C u
  have r := translation_ordered C u dim hw
  unfold sumPositions at *
  unfold orderedCount at r
  simp only [ordered_row, sum_add_distrib, sum_sub_distrib, r1, r2, p, m] at r
  -- A hit with two target slots has three. The three slot counts overcount it by two.
  have j : (∑ i, ∑ j, ∑ k, 2 * targetHit C u i * targetHit C u j * targetHit C u k) =
      2 * targetMultiplicity C u ^ 3 := by
    simp only [← mul_sum, ← sum_mul, targetMultiplicity, targetHit]
    ring
  rw [j] at r
  linarith

end

end LeanPool.ColumnGeometry.PairEnergy

namespace Triple48

open LeanPool.ColumnGeometry Finset

noncomputable section

/-- Evaluation at a position, in the notation of the translated triple problem. -/
def label (C : Code) (i : Position) : C →+ ZMod 2 where
  toFun v := v.val i
  map_zero' := rfl
  map_add' _ _ := rfl

open scoped Classical in
/-- Count ordered position triples summing to any target, then increasing triples
with the same sum and with each of their three labels different from the target.
Here `m` counts target positions and `p` counts pairs of positions with equal labels. -/
theorem totals (C : Code) (u : C →+ ZMod 2) (d : Module.finrank (ZMod 2) C = 8)
    (hw : AllowedWeights C) :
    let m := ∑ i, if label C i = u then (1 : ℤ) else 0
    let p := ∑ i, ∑ j, if i < j ∧ label C i + label C j = 0 then (1 : ℤ) else 0
    let hit := fun i j k => if label C i + label C j + label C k = u then (1 : ℤ) else 0
    (∑ i, ∑ j, ∑ k, hit i j k) = 420 + 64 * m ∧
    6 * (∑ i, ∑ j, ∑ k, if i < j ∧ j < k ∧ label C i ≠ u ∧ label C j ≠ u ∧ label C k ≠ u
      then hit i j k else 0) = 420 - 80 * m - 6 * m * p + 2 * m ^ 3 :=
  ⟨PairEnergy.translation_ordered C u d hw, PairEnergy.translation_distinct C u d hw⟩

end

end Triple48
