/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.SharpWidthDrop
import Mathlib.Data.Nat.Choose.Basic

/-! # Binomial test with the actual first and second row lengths -/
public section
namespace LiebAll.Rank
open Lieb

/-- Checks the falling-factorial comparison at the even part of the selected width. -/
@[expose] def binCheck (r q b : ℕ) : Bool :=
  let k := 2*(b/2)
  decide ((r+k-1).descFactorial k * (q+b-2).descFactorial k ≤
    q.descFactorial k * (r+2*q+b-2).descFactorial k)

theorem binCheck_sound {r q b : ℕ} (ht : binCheck r q b = true) :
    let k := 2*(b/2)
    (r+k-1).choose k * (q+b-2).choose k ≤ q.choose k * (r+2*q+b-2).choose k := by
  unfold binCheck at ht
  have h := of_decide_eq_true ht
  simp only [Nat.descFactorial_eq_factorial_mul_choose] at h
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ (q.choose _)] at h
  exact le_of_mul_le_mul_left h (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))

/-- Screens widths and strip sizes, setting aside the given exceptional cases. -/
@[expose] def screen (r : ℕ) (exc : List ℕ) : Bool :=
  (List.range 42).all fun q => decide (q ≤ r) ||
    (List.range (q+1)).all fun b => (exc.contains q && q == b) || binCheck r q b

theorem screen_sound {r q b : ℕ} {exc : List ℕ} (hr : 1 ≤ r) (hr' : r ≤ 10)
    (hq : r < q) (hb : b ≤ q) (ht : screen r exc = true)
    (hn : ¬(q ∈ exc ∧ q = b)) :
    let k := 2*(b/2)
    k = 0 ∨ (r+k-1).choose k * (q+b-2).choose k ≤ q.choose k * (r+2*q+b-2).choose k := by
  by_cases h : q < 42
  · have hh := List.all_eq_true.mp ht q (List.mem_range.mpr h)
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hh
    have h' := hh.resolve_left (not_le.mpr hq) b (List.mem_range.mpr (by omega))
    exact Or.inr (binCheck_sound (by simpa [hn] using h'))
  exact (binomial_test_of_sharp_width r q b hr hb (by omega)).2

theorem screen_ten : screen 10 [11,12,13,14,16,18,20,22,24,26] = true := by decide +kernel

end LiebAll.Rank
