/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.RowCheck000325

/-! Keep the RowCheck326337 replay names for the shared RowCheck implementation. -/

@[expose] public section
namespace EN.Certificate.RowCheck326337

@[inherit_doc EN.Certificate.RowCheck000325.sound]
theorem sound {n : ℕ} (test : Fin n → Bool)
    (h : (List.finRange n).all test = true) : ∀ j, test j = true :=
  EN.Certificate.RowCheck000325.sound test h

end EN.Certificate.RowCheck326337
