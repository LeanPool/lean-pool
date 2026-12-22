/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayEitherGluing

/-! Once the flag actions preserve the recorded orbit classes, an unordered
pair only needs the row belonging to the smaller class. -/

@[expose] public section

namespace EN.Certificate.VerifiedFlagAction

variable {block : CertificateBlock} {root : TypeKey}
  {present : ∀ i : Fin block.flags.size, (decodeFlag root (block.flags[i.val]'(i.isLt))).isSome}

theorem gluingEither_swap (i j : Fin block.flags.size) (keys : List PatternKey) :
    gluingEither (present := present) (i, j) keys ↔
      gluingEither (present := present) (j, i) keys := Or.comm

private theorem run_on_diagonal {n : ℕ}
    (actions : Fin n → VerifiedFlagAction block root present) (path : List (Fin n))
    (i : Fin block.flags.size) :
    (run actions path (i, i)).1 = (run actions path (i, i)).2 := by
  induction path generalizing i with
  | nil => rfl
  | cons g path ih => exact ih (replayFinImage (actions g).images i)

private theorem run_on_pair {n : ℕ}
    (actions : Fin n → VerifiedFlagAction block root present) (path : List (Fin n))
    (i j : Fin block.flags.size) :
    run actions path (i, j) = ((run actions path (i, i)).1, (run actions path (j, j)).2) := by
  induction path generalizing i j with
  | nil => rfl
  | cons g path ih =>
    exact ih (replayFinImage (actions g).images i) (replayFinImage (actions g).images j)

theorem run_preserves_class {n k : ℕ}
    (actions : Fin n → VerifiedFlagAction block root present)
    (classOf : Fin block.flags.size → Fin k)
    (stable : ∀ g i, classOf (replayFinImage (actions g).images i) = classOf i)
    (path : List (Fin n)) (i : Fin block.flags.size) :
    classOf (run actions path (i, i)).2 = classOf i := by
  induction path generalizing i with
  | nil => rfl
  | cons g path ih =>
    exact (ih (replayFinImage (actions g).images i)).trans (stable g i)

/-- Transport one eligible cell of a verified row to the original pair. -/
theorem gluingEither_of_cell {n : ℕ}
    (actions : Fin n → VerifiedFlagAction block root present) (path : List (Fin n))
    (i j base : Fin block.flags.size) (hfirst : (run actions path (i, i)).1 = base)
    (keys : List PatternKey)
    (hcell : gluingEither (present := present) (base, (run actions path (j, j)).2) keys) :
    gluingEither (present := present) (i, j) keys := by
  rcases hcell with h | h
  · left
    rw [gluing_run actions path (i, j), run_on_pair, hfirst]
    exact h
  · right
    change gluing (present := present) (j, i) = _
    rw [gluing_run actions path (j, i), run_on_pair, run_on_diagonal actions path j,
      ← run_on_diagonal actions path i, hfirst]
    exact h

end EN.Certificate.VerifiedFlagAction
