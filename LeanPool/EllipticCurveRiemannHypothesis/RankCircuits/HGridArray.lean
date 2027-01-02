/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HGrid

/-! Grid array notation. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open NSA

variable {n : ℕˢ}

instance : SMul ℤˢ (HGrid n) := ⟨fun x y => ★(x • y)⟩
instance : SMul ℕˢ (HGrid n) := ⟨fun x y => ★(x • y)⟩

variable {I : Obj}

instance : Zero (I ⟶ᵢ HGrid n) := ⟨★(0)⟩
instance : Add (I ⟶ᵢ HGrid n) := ⟨fun x y => ★(x+y)⟩
instance : Sub (I ⟶ᵢ HGrid n) := ⟨fun x y => ★(x-y)⟩
instance : Neg (I ⟶ᵢ HGrid n) := ⟨fun x => ★(-x)⟩
instance : SMul ℤˢ (I ⟶ᵢ HGrid n) := ⟨fun x y => ★(x • y)⟩
instance : SMul ℕˢ (I ⟶ᵢ HGrid n) := ⟨fun x y => ★(x • y)⟩

instance : Nonempty (I ⟶ᵢ HGrid n) := ⟨0⟩

end OAI.NumberTheory.RankCircuits.EC
