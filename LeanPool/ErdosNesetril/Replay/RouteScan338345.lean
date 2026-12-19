/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions

/-! Scan the stored routes with the certificate predicate and verify the selected cells. -/
@[expose] public section

namespace EN.Certificate.VerifiedFlagAction.Scan338345

/-- Test each stored route at its own column, advancing once through the row. -/
def scan {n : ℕ} (p : ℕ → Route n → Bool) : ℕ → List (Route n) → Bool
  | _, [] => true
  | i, x :: xs => p i x && scan p (i+1) xs

theorem scan_spec {n : ℕ} (p : ℕ → Route n → Bool) (i : ℕ) (xs : List (Route n))
    (h : scan p i xs = true) (j : ℕ) (hj : j < xs.length) :
    p (i+j) (xs[j]?.getD default) = true := by
  induction xs generalizing i j with
  | nil => simp at hj
  | cons x xs ih =>
    simp only [scan, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have e : i + j.succ = i + 1 + j := by omega
      rw [e]
      simpa using ih (i+1) h.2 j (by simpa using hj)

/-- A successful scan certifies every indexed lookup used by the gluing proof. -/
theorem checkRow {n w : ℕ} (xs : Array (Route n)) (p : ℕ → Route n → Bool)
    (hl : xs.size = w) (h : scan p 0 xs.toList = true) (j : Fin w) :
    p j.val (xs[j.val]?.getD default) = true := by
  have hj : j.val < xs.toList.length := by simp [hl]
  simpa using scan_spec p 0 xs.toList h j.val hj

end EN.Certificate.VerifiedFlagAction.Scan338345
