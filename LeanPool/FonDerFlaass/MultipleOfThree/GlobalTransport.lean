/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.GlobalBubble
public import LeanPool.FonDerFlaass.MultipleOfThree.FerrersFinish
public import LeanPool.FonDerFlaass.MultipleOfThree.FerrersNesting

/-! # Global Transport -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf

variable {V : Type}

open scoped Classical in
/-- The index of a member of `A` under its given enumeration, with default zero outside `A`. -/
def globalIdx (A : Finset V) (e : Fin A.card ≃ ↥A) (a : V) : ℕ :=
  if ha : a ∈ A then (e.symm ⟨a, ha⟩).val else 0

open scoped Classical in
theorem globalIdx_get (A : Finset V) (e : Fin A.card ≃ ↥A) (i : Fin A.card) :
    globalIdx A e (e i).val = i.val := by
  simp [globalIdx, (e i).prop]

open scoped Classical in
private theorem globalCarry (A : Finset V) (e : Fin A.card ≃ ↥A) (q : V → ℤ) :
    (∑ i : Fin A.card, q (e i).val) = ∑ a ∈ A, q a := by
  calc
    _ = ∑ a : ↥A, q a.val := e.sum_comp (fun a => q a.val)
    _ = _ := sum_coe_sort A q

open scoped Classical in
private theorem globalFillBit (G : V → V → Prop) (a b : V) :
    bit (G a b ∨ ¬ adj G a b) = bit (G a b) + bit (¬ adj G a b) := by
  by_cases h : G a b <;> simp [bit, adj, h]

open scoped Classical in
private theorem globalFillNot (G : V → V → Prop) (ho : oriented G) (a b : V) :
    (¬ (G a b ∨ ¬ adj G a b)) ↔ G b a := by
  by_cases h : G a b
  · simp [h, ho.2 _ _ h]
  · simp [h, adj]

open scoped Classical in
private theorem globalColumn (G : V → V → Prop) (ho : oriented G)
    (A : Finset V) (e : Fin A.card ≃ ↥A) (b : V) (r : ℕ) (hr : r ≤ A.card) :
    (∑ j ∈ range r, min (fIn G (fPrefix A (globalIdx A e) j) b)
      (deg G (A \ fPrefix A (globalIdx A e) j) b)) =
      ∑ a ∈ A, if G a b ∨ ¬ adj G a b then
        min ((r - 1 - globalIdx A e a : ℕ) : ℤ)
          (deg G (A.filter (fun v => globalIdx A e a < globalIdx A e v)) b)
      else 0 := by
  let idx := globalIdx A e
  let one : Fin A.card → Prop := fun i => G (e i).val b ∨ ¬ adj G (e i).val b
  have hx (j : ℕ) : (globalX one j : ℤ) = fIn G (fPrefix A idx j) b := by
    unfold globalX fIn fPrefix
    simp only [Nat.cast_sum, apply_ite, Nat.cast_one, Nat.cast_zero]
    calc
      (∑ i : Fin A.card, if i.val < j ∧ one i then (1 : ℤ) else 0) =
          ∑ a ∈ A, if idx a < j ∧ (G a b ∨ ¬ adj G a b) then 1 else 0 := by
        simpa only [idx, one, globalIdx_get] using
          globalCarry A e (fun a => if idx a < j ∧ (G a b ∨ ¬ adj G a b) then 1 else 0)
      _ = ∑ a ∈ A.filter (fun a => idx a < j), (bit (G a b) + bit (¬adj G a b)) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro a ha
        by_cases h : idx a < j
        · rw [ite_eq_left h, ← globalFillBit]
          simp [h, bit]
        · simp [h]
  have hp (j : ℕ) : (globalP one j : ℤ) = deg G (A \ fPrefix A idx j) b := by
    have hf : A \ fPrefix A idx j = A.filter (fun a => j ≤ idx a) := by
      ext a
      by_cases ha : a ∈ A <;> simp [fPrefix, ha, not_lt]
    rw [hf]
    unfold globalP deg
    simp only [Nat.cast_sum, apply_ite, Nat.cast_one, Nat.cast_zero]
    calc
      (∑ i : Fin A.card, if j ≤ i.val ∧ ¬ one i then (1 : ℤ) else 0) =
          ∑ a ∈ A, if j ≤ idx a ∧ G b a then 1 else 0 := by
        simpa only [idx, one, globalIdx_get, globalFillNot G ho] using
          globalCarry A e (fun a => if j ≤ idx a ∧ G b a then 1 else 0)
      _ = ∑ a ∈ A.filter (fun a => j ≤ idx a), bit (G b a) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro a _
        by_cases h : j ≤ idx a <;> simp [h, bit]
  have hl (i : Fin A.card) :
      (globalL one i : ℤ) = deg G (A.filter (fun v => idx (e i).val < idx v)) b := by
    unfold globalL
    rw [hp]
    congr 2
    ext a
    by_cases ha : a ∈ A <;> simp [fPrefix, ha, idx, globalIdx_get, not_lt, Nat.succ_le_iff]
  have h := congrArg (fun k : ℕ => (k : ℤ)) (globalBubble one r hr)
  simp only [Nat.cast_sum, Nat.cast_min, apply_ite, Nat.cast_zero, hx, hp, hl] at h
  calc
    _ = ∑ i : Fin A.card, if one i then
          min ((r - 1 - i.val : ℕ) : ℤ)
            (deg G (A.filter (fun v => idx (e i).val < idx v)) b) else 0 := h
    _ = _ := by
      simpa only [one, idx, globalIdx_get] using globalCarry A e (fun a =>
        if G a b ∨ ¬ adj G a b then min ((r - 1 - idx a : ℕ) : ℤ)
          (deg G (A.filter (fun v => idx a < idx v)) b) else 0)

open scoped Classical in
theorem ferrers_cut_sum_eq (G : V → V → Prop) (A B : Finset V)
    (e : Fin A.card ≃ ↥A) (r : ℕ) (hr : r ≤ A.card) (ho : oriented G) :
    (∑ j ∈ range r, ∑ b ∈ B, min (fIn G (fPrefix A (globalIdx A e) j) b)
      (deg G (A \ fPrefix A (globalIdx A e) j) b)) =
      ∑ a ∈ A, ∑ b ∈ fFill G B a, min ((r - 1 - globalIdx A e a : ℕ) : ℤ)
        (deg G (A.filter (fun v => globalIdx A e a < globalIdx A e v)) b) := by
  rw [sum_comm]
  calc
    _ = ∑ b ∈ B, ∑ a ∈ A, if G a b ∨ ¬ adj G a b then
          min ((r - 1 - globalIdx A e a : ℕ) : ℤ)
            (deg G (A.filter (fun v => globalIdx A e a < globalIdx A e v)) b) else 0 :=
      sum_congr rfl fun b _ => globalColumn G ho A e b r hr
    _ = _ := by
      rw [sum_comm]
      simp only [fFill, sum_filter]

end Fdf
