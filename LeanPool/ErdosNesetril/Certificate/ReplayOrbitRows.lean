/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions

/-! A simultaneous flag action can send the first flag of a pair to its
orbit representative. One checked gluing row then serves the entire orbit. -/

@[expose] public section

namespace EN.Certificate.VerifiedFlagAction

variable {block : CertificateBlock} {root : TypeKey}
  {present : ∀ i : Fin block.flags.size, (decodeFlag root (block.flags[i.val]'(i.isLt))).isSome}

private theorem run_components {n : ℕ}
    (action : Fin n → VerifiedFlagAction block root present) (moves : List (Fin n))
    (i j : Fin block.flags.size) :
    run action moves (i, j) = ((run action moves (i, i)).1, (run action moves (j, j)).2) := by
  induction moves generalizing i j with
  | nil => rfl
  | cons g moves ih =>
    exact ih (replayFinImage (action g).images i) (replayFinImage (action g).images j)

/-- Reuse a checked gluing row at any flag in the same orbit. -/
theorem gluing_of_row {n : ℕ}
    (action : Fin n → VerifiedFlagAction block root present) (moves : List (Fin n))
    (i a : Fin block.flags.size) (hfirst : (run action moves (i, i)).1 = a)
    (keys : Fin block.flags.size → List PatternKey)
    (hrow : ∀ k, gluing (present := present) (a, k) = some (keys k))
    (j : Fin block.flags.size) :
    gluing (present := present) (i, j) = some (keys (run action moves (j, j)).2) := by
  rw [gluing_run action moves (i, j), run_components, hfirst]
  exact hrow _

end EN.Certificate.VerifiedFlagAction
