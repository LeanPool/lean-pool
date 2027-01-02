/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Algebra
public import Mathlib.Data.ZMod.Basic

/-!
Internal ZMod type. Limited notation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

/-- The internal object of integers modulo `n`. -/
@[internal] def HZMod (n : ℕˢ) : Obj := ★(ZMod n)

variable (n : ℕˢ)

instance : Zero (HZMod n) := ⟨★(0)⟩
instance : Add (HZMod n) := ⟨fun x y => ★(x + y)⟩
instance : Neg (HZMod n) := ⟨fun x => ★(-x)⟩
instance : Sub (HZMod n) := ⟨fun x y => ★(x - y)⟩

instance : Nonempty (HZMod n) := ⟨0⟩

theorem HZMod.finite (h : n ≠ 0) : HFinite (HZMod n) := by
  standardize with h
  let : NeZero n := ⟨h⟩
  infer_instance

instance [h : NeZero n] : HFinite (HZMod n) :=
  HZMod.finite n (NeZero.ne _)

instance : One (HZMod n) := ⟨★(1)⟩
instance : Mul (HZMod n) := ⟨fun x y => ★(x * y)⟩

/-- The internal natural number representative of an element of `ZMod n`. -/
@[internal] def HZMod.val {n : ℕˢ} (x : HZMod n) : ℕˢ := ★(x.val)

theorem HZMod.card (h : n ≠ 0) : hcard (HZMod n) = n := by
  standardize with h
  let : NeZero n := ⟨h⟩
  exact Nat.card_eq_fintype_card.trans (ZMod.card _)

end OAI.NumberTheory.RankCircuits.NSA
