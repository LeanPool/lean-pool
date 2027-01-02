/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Algebra
public import LeanPool.EllipticCurveModularity.RankCircuits.EC.Torus

/-!
Internal Grid type. Limited notation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open NSA

/-- The internal object of grids of side `n`. -/
@[internal] def HGrid (n : ℕˢ) : Obj := ★(Grid n)

variable (n : ℕˢ)

instance : Zero (HGrid n) := ⟨★(0)⟩
instance : Add (HGrid n) := ⟨fun x y => ★(x + y)⟩
instance : Neg (HGrid n) := ⟨fun x => ★(-x)⟩
instance : Sub (HGrid n) := ⟨fun x y => ★(x - y)⟩

instance : Nonempty (HGrid n) := ⟨0⟩

theorem HGrid.finite (h : n ≠ 0) : HFinite (HGrid n) := by
  standardize with h
  let : NeZero n := ⟨h⟩
  infer_instance

instance [h : NeZero n] : HFinite (HGrid n) :=
  HGrid.finite n (NeZero.ne _)

/-- The internal point underlying a grid element. -/
@[internal] def HGrid.val {n : ℕˢ} (x : HGrid n) : Hy Pt := ★((x : Pt))

theorem HGrid.card (h : n ≠ 0) : hcard (HGrid n) = n ^ 2 := by
  standardize with h
  let : NeZero n := ⟨h⟩
  exact Nat.card_eq_fintype_card.trans Grid.card

end OAI.NumberTheory.RankCircuits.EC
