/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6MergedNativeModel
public import LeanPool.ConservedThermalRegister.C200P6CompactPostGreedy

/-! # storage and readout Compact Post Rank -/

@[expose] public section

namespace C200.P6.Public.Post
open Finset U3 C200.Coding C200.Coding.InnerScan
open C200.Coding.InnerBits hiding value
open C200.P6.Denotation

theorem merge_exact {A : Type*} (le : A → A → Bool) (xs ys : List A) :
    merge le xs ys = mergeMeter le xs ys := by
  induction xs, ys using mergeMeter.induct le with
  | case1 ys => simp [merge, mergeMeter]
  | case2 x xs => simp [merge, mergeMeter]
  | case3 x xs y ys e ih => simp [merge, mergeMeter, e, ih]
  | case4 x xs y ys e ih => simp [merge, mergeMeter, e, ih]

theorem mergeSort_exact {A : Type*} (le : A → A → Bool) (xs : List A) :
    mergeSort le xs = sortMeter le xs := by
  match xs with
  | [] => simp [mergeSort, sortMeter]
  | [x] => simp [mergeSort, sortMeter]
  |
  a :: b :: l =>
    let split := List.MergeSort.Internal.splitInTwo ⟨a :: b :: l, rfl⟩
    have leftShort : split.1.val.length < (a :: b :: l).length := by simp [split.1.property]; omega
    have rightShort : split.2.val.length < (a :: b :: l).length := by simp [split.2.property]; omega
    unfold mergeSort sortMeter
    change
      (merge le (mergeSort le split.1).1 (mergeSort le split.2).1 |>.1,
          (mergeSort le split.1).2 + (mergeSort le split.2).2 +
            (merge le (mergeSort le split.1).1 (mergeSort le split.2).1).2) =
        _
    rw [mergeSort_exact le split.1, mergeSort_exact le split.2, merge_exact]
termination_by xs.length

theorem anyWire_exact {A : Type*} (p : A → Bool × ℕ) (xs : List A) :
    anyWire p xs = (xs.any (fun x => (p x).1), (xs.map fun x => (p x).2 + 1).sum) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [anyWire, ih, List.any_cons, List.map_cons, List.sum_cons]
    congr 1
    omega

theorem eqWire_exact {L : ℕ} (x y : Cyclic L) : eqWire x y = (decide (x = y), 12 * L + 1) :=
  by
  apply Prod.ext (eqWire_spec x y).1
  simp only [eqWire, (leWire_spec ..).2, (inWord_spec _).2, max_self]
  omega

theorem rankCell_exact {L k H cap : ℕ} (t : Fin (reportCount L k) → List Bool)
    (width : ∀ i, (t i).length = H) (v : Reports L k) :
    rankCell H cap t v = rankQuery H cap t v :=
  by
  have sideFee : (sideW v).2 = k * (9 * L + 1) := by
    simp [sideW, minusMod_fee (inWord_spec _).2 (inWord_spec _).2]
  have cmp :
    (fun a b : Cyclic L => (keyCmp H t (sideW v).1 a b).1) = fun a b =>
      decide
        (value (t (reportIndex (Fin.cons b (fun j : Fin k => b + (v j.succ - v 0))))) ≤
          value (t (reportIndex (Fin.cons a (fun j : Fin k => a + (v j.succ - v 0)))))) :=
    by
    funext a b
    rw [(sideW_spec v).1, (keyCmp_spec H t width _ _ _).1]
    simp only [← value_eq]
    rfl
  unfold rankCell rankQuery
  simp only [mergeSort_exact, cmp, sideFee, anyWire_exact, eqWire_exact, rankPrice]
  have r : residues L = C200.Coding.residues L := rfl
  simp [r, reportCount, nativeAlphabet, Nat.add_assoc]

theorem fibers_exact {L k H cap : ℕ} (t : Fin (reportCount L k) → List Bool)
    (width : ∀ i, (t i).length = H) : fibers H cap t = rankBitmap H cap t :=
  by
  have lab (i : Fin (reportCount L k)) : reportLabel i = (nativeAlphabet L k).label i := rfl
  simp [fibers, rankBitmap, rankCell_exact t width, lab, Function.comp_def]; rfl

end C200.P6.Public.Post
