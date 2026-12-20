/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! # Global Bubble -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf

open scoped Classical in
/-- Count true entries strictly before position `j` in the indexed sequence. -/
def globalX {n : ℕ} (one : Fin n → Prop) (j : ℕ) : ℕ :=
  ∑ i : Fin n, if i.val < j ∧ one i then 1 else 0

open scoped Classical in
/-- Count false entries at or after position `j` in the indexed sequence. -/
def globalP {n : ℕ} (one : Fin n → Prop) (j : ℕ) : ℕ :=
  ∑ i : Fin n, if j ≤ i.val ∧ ¬ one i then 1 else 0

open scoped Classical in
/-- Count false entries strictly after position `i` in the indexed sequence. -/
def globalL {n : ℕ} (one : Fin n → Prop) (i : Fin n) : ℕ :=
  globalP one (i.val + 1)

open scoped Classical in
private theorem globalFinPrefix (n j : ℕ) (hj : j ≤ n) :
    (∑ i : Fin n, if i.val < j then (1 : ℕ) else 0) = j := by
  induction n generalizing j with
  | zero =>
      have h0 : j = 0 := by omega
      simp [h0]
  | succ n ih =>
      cases j with
      | zero => simp
      | succ j =>
          have h0 : j ≤ n := by omega
          rw [Fin.sum_univ_succ]
          simp [Fin.val_succ, ih j h0, Nat.add_comm]

open scoped Classical in
private theorem globalP_lb {n : ℕ} (one : Fin n → Prop) (j : ℕ) (hj : j ≤ n) :
    globalX one j < globalP one j ↔ j < globalP one 0 := by
  let t : ℕ := ∑ i : Fin n, if i.val < j ∧ ¬ one i then 1 else 0
  have hx : globalX one j + t = j := by
    calc
      _ = ∑ i : Fin n, if i.val < j then (1 : ℕ) else 0 := by
        unfold globalX t
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by
          by_cases hi : i.val < j <;> by_cases ho : one i <;> simp [hi, ho]
      _ = j := globalFinPrefix n j hj
  have hp : globalP one j + t = globalP one 0 := by
    unfold globalP t
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      by_cases hi : i.val < j
      · have hni : ¬ j ≤ i.val := by omega
        by_cases ho : one i <;> simp [hi, hni, ho]
      · have hni : j ≤ i.val := by omega
        by_cases ho : one i <;> simp [hi, hni, ho]
  omega

open scoped Classical in
private theorem globalSumIndicator (r k : ℕ) :
    (∑ j ∈ range r, if j < k then (1 : ℕ) else 0) = min r k := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [sum_range_succ, ih]
      split <;> omega

open scoped Classical in
theorem globalBubble {n : ℕ} (one : Fin n → Prop) (r : ℕ) (hr : r ≤ n) :
    (∑ j ∈ range r, min (globalX one j) (globalP one j)) =
      ∑ i : Fin n, if one i then min (r - 1 - i.val) (globalL one i) else 0 := by
  induction n generalizing r with
  | zero =>
      have h0 : r = 0 := by omega
      simp [h0]
  | succ n ih =>
      cases r with
      | zero => simp
      | succ r =>
          let tail : Fin n → Prop := fun i => one i.succ
          have hr0 : r ≤ n := by omega
          have hX (j : ℕ) :
              globalX one (j + 1) = (if one 0 then 1 else 0) + globalX tail j := by
            unfold globalX
            rw [Fin.sum_univ_succ]
            simp [tail, Fin.val_succ]
          have hP (j : ℕ) : globalP one (j + 1) = globalP tail j := by
            unfold globalP
            rw [Fin.sum_univ_succ]
            simp [tail, Fin.val_succ]
          have hL (i : Fin n) : globalL one i.succ = globalL tail i := by
            simpa [globalL, Fin.val_succ] using hP (i.val + 1)
          have hL0 : globalL one 0 = globalP tail 0 := by
            simpa [globalL] using hP 0
          have hCost (i : Fin n) :
              (if one i.succ then min (r - (i.succ).val) (globalL one i.succ) else 0) =
              (if tail i then min (r - 1 - i.val) (globalL tail i) else 0) := by
            rw [hL]
            dsimp [tail]
            have he : r - (i.val + 1) = r - 1 - i.val := by omega
            rw [he]
          rw [sum_range_succ', Fin.sum_univ_succ]
          simp only [hL0, Nat.add_sub_cancel, Fin.val_zero, Nat.sub_zero]
          rw [sum_congr rfl fun i _ => hCost i]
          have hz : globalX one 0 = 0 := by simp [globalX]
          rw [hz, zero_min, add_zero]
          rw [← ih tail r hr0]
          by_cases h0 : one 0
          · simp only [h0, ↓reduceIte, hX, hP]
            have hc (j : ℕ) (hj : j ∈ range r) :
                min (1 + globalX tail j) (globalP tail j) =
                  min (globalX tail j) (globalP tail j) +
                    (if j < globalP tail 0 then 1 else 0) := by
              have hj' : j ≤ n := by
                have := mem_range.mp hj
                omega
              have he := globalP_lb tail j hj'
              split <;> omega
            rw [sum_congr rfl hc, sum_add_distrib, globalSumIndicator]
            omega
          · simp [h0, hX, hP]

end Fdf
