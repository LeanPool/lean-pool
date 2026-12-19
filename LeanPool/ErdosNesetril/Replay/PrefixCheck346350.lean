/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayMergePageWindow

/-! Check a prefix of the coefficient accumulation using its certified input slices. -/

@[expose] public section
namespace EN.Certificate.PrefixCheck346350

/-- The requested slice is already determined, even if more pages follow. -/
def Covers (xs : ReplayTerms) (k n : ℕ) (out : ReplayTerms) : Prop :=
  ∀ tail : ReplayTerms, ((xs ++ tail).drop k).take n = out

theorem add {xs ys : ReplayTerms} {a b : ℕ}
    (h : xs.length = a) (i : ys.length = b) : (xs ++ ys).length = a + b := by
  rw [List.length_append, h, i]

theorem start {ys : ReplayTerms} (k n : ℕ) {b : ℕ}
    (i : ys.length = b) (bound : k + n ≤ b) :
    Covers ys k n ((ys.drop k).take n) := by
  intro tail
  rw [List.drop_append_of_le_length (by omega)]
  exact List.take_append_of_le_length (by rw [List.length_drop]; omega)

theorem one {xs ys : ReplayTerms} (k n : ℕ) {a b : ℕ}
    (h : xs.length = a) (i : ys.length = b) (bound : k + n ≤ b) :
    Covers (xs ++ ys) (a + k) n ((ys.drop k).take n) := by
  intro tail
  rw [List.append_assoc]
  exact replayTakeDrop_from_window xs ys tail a k n h (by omega)

theorem two {xs ys zs : ReplayTerms} (k n : ℕ) {a b c : ℕ}
    (h : xs.length = a) (i : ys.length = b) (j : zs.length = c) (bound : k + n ≤ b + c) :
    Covers ((xs ++ ys) ++ zs) (a + k) n (((ys ++ zs).drop k).take n) := by
  rw [List.append_assoc xs ys zs]
  exact one k n h (add i j) bound

theorem more {xs out : ReplayTerms} {k n : ℕ}
    (h : Covers xs k n out) (ys : ReplayTerms) : Covers (xs ++ ys) k n out := by
  intro tail
  rw [List.append_assoc]
  exact h _

theorem finish {xs out : ReplayTerms} {k n : ℕ} (h : Covers xs k n out) :
    (xs.drop k).take n = out := by
  simpa only [List.append_nil] using h []

end EN.Certificate.PrefixCheck346350
