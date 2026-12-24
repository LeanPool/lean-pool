/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.RouteScan000325

/-! Keep the RouteScan338345 replay names for the shared RouteScan implementation. -/

@[expose] public section
namespace EN.Certificate.VerifiedFlagAction.Scan338345

@[inherit_doc EN.Certificate.VerifiedFlagAction.Scan000325.scan]
abbrev scan := @EN.Certificate.VerifiedFlagAction.Scan000325.scan

theorem scan_spec {n : ℕ} (p : ℕ → Route n → Bool) (i : ℕ) (xs : List (Route n))
    (h : scan p i xs = true) (j : ℕ) (hj : j < xs.length) :
    p (i+j) (xs[j]?.getD default) = true :=
  EN.Certificate.VerifiedFlagAction.Scan000325.scan_spec p i xs h j hj

@[inherit_doc EN.Certificate.VerifiedFlagAction.Scan000325.checkRow]
theorem checkRow {n w : ℕ} (xs : Array (Route n)) (p : ℕ → Route n → Bool)
    (hl : xs.size = w) (h : scan p 0 xs.toList = true) (j : Fin w) :
    p j.val (xs[j.val]?.getD default) = true :=
  EN.Certificate.VerifiedFlagAction.Scan000325.checkRow xs p hl h j

end EN.Certificate.VerifiedFlagAction.Scan338345
