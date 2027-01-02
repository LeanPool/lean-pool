/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HGridArray

/-! Grid array notation, two indices. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open NSA

variable {n : ℕˢ} {I : Obj} {J : Obj}

instance : Zero (I ⟶ᵢ J ⟶ᵢ HGrid n) := ⟨★(0)⟩
instance : Add (I ⟶ᵢ J ⟶ᵢ HGrid n) := ⟨fun x y => ★(x+y)⟩
instance : Sub (I ⟶ᵢ J ⟶ᵢ HGrid n) := ⟨fun x y => ★(x-y)⟩
instance : Neg (I ⟶ᵢ J ⟶ᵢ HGrid n) := ⟨fun x => ★(-x)⟩
instance : SMul ℤˢ (I ⟶ᵢ J ⟶ᵢ HGrid n) := ⟨fun x y => ★(x • y)⟩
instance : SMul ℕˢ (I ⟶ᵢ J ⟶ᵢ HGrid n) := ⟨fun x y => ★(x • y)⟩

instance : Nonempty (I ⟶ᵢ J ⟶ᵢ HGrid n) := ⟨0⟩

end OAI.NumberTheory.RankCircuits.EC
