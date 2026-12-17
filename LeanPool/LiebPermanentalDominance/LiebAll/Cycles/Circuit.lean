/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.SignedHypothesis
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.Group.Fin.Basic

/-! # A canonical collection of disjoint circuits -/

public section

namespace LiebAll.Cycles

open Equiv

/-- Each short circuit has two letters. Long circuit `i` has `k i + 3` letters. -/
abbrev Circuit (a : ℕ) {b : ℕ} (k : Fin b → ℕ) :=
  Sum (Fin a × Bool) (Σ i : Fin b, Fin (k i + 3))

/-- Exchange the letters in each pair and advance by one around each long
circuit. -/
@[expose] def circuitPerm (a : ℕ) {b : ℕ} (k : Fin b → ℕ) : Perm (Circuit a k) :=
  Perm.sumCongr (Equiv.prodCongr (Equiv.refl _) (Function.Involutive.toPerm Bool.not
    (by intro t; cases t <;> rfl))) (Perm.sigmaCongrRight (fun i => Equiv.addRight 1))

@[simp] theorem circuitPerm_inl (a : ℕ) {b : ℕ} (k : Fin b → ℕ) (i : Fin a) (t : Bool) :
    circuitPerm a k (Sum.inl (i,t)) = Sum.inl (i,!t) := rfl

@[simp] theorem circuitPerm_inr (a : ℕ) {b : ℕ} (k : Fin b → ℕ)
    (i : Fin b) (j : Fin (k i + 3)) :
    circuitPerm a k (Sum.inr ⟨i,j⟩) = Sum.inr ⟨i,j+1⟩ := rfl

end LiebAll.Cycles
