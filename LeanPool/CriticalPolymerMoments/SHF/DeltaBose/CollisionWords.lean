/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Rev
import Mathlib.Tactic

/-! Collision diagrams are finite words of unordered particle pairs with no equal adjacent entries,
as in Tsai’s equation (2.11). -/

@[expose] public section

namespace Critical2DKPZ.DeltaBose

/-- An unordered pair of distinct particle labels, represented in increasing order. -/
abbrev CollisionPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- A fixed-length collision word with no adjacent repetition. -/
abbrev CollisionWord (n m : ℕ) :=
  {w : Fin m → CollisionPair n // ∀ i j : Fin m, i.val + 1 = j.val → w i ≠ w j}

/-- There are no collision pairs for fewer than two particles. -/
theorem collisionPair_impossible {n : ℕ} (hn : n ≤ 1) (α : CollisionPair n) : False := by
  have hlt := α.property
  have hi := α.val.1.isLt
  have hj := α.val.2.isLt
  omega

/-- A single particle has no nonempty collision diagram. -/
instance collisionWord_one_isEmpty (m : ℕ) : IsEmpty (CollisionWord 1 (m + 1)) :=
  ⟨fun w => collisionPair_impossible le_rfl (w.val 0)⟩

/-- The only possible collision pair of two particles. -/
def pairTwo : CollisionPair 2 := ⟨(0, 1), by decide⟩

instance collisionPair_two_subsingleton : Subsingleton (CollisionPair 2) := by
  refine ⟨fun a b => ?_⟩
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  all_goals
    have ha := a.property
    have hb := b.property
    have hai := a.val.1.isLt
    have haj := a.val.2.isLt
    have hbi := b.val.1.isLt
    have hbj := b.val.2.isLt
    omega

/-- Length-one words are exactly collision pairs. -/
def pairEquivWordOne (n : ℕ) : CollisionPair n ≃ CollisionWord n 1 where
  toFun α := ⟨fun _ => α, by intro i j hij; have hi := i.isLt; have hj := j.isLt; omega⟩
  invFun w := w.val 0
  left_inv _ := rfl
  right_inv w := by
    apply Subtype.ext
    funext i
    fin_cases i
    rfl

/-- A two-particle diagram cannot have two or more blocks. -/
instance collisionWord_two_succ_succ_isEmpty (m : ℕ) : IsEmpty (CollisionWord 2 (m + 2)) := by
  refine ⟨fun w => ?_⟩
  have h := w.property ⟨0, by omega⟩ ⟨1, by omega⟩ (by rfl)
  exact h (Subsingleton.elim _ _)

/-- Reversal preserves the condition of no adjacent repeated pair. -/
def CollisionWord.reverse {n m : ℕ} (w : CollisionWord n m) : CollisionWord n m :=
  ⟨fun i => w.val i.rev, by
    intro i j hij heq
    apply w.property j.rev i.rev ?_ heq.symm
    simp only [Fin.val_rev]
    omega⟩

/-- Reversing a collision word twice recovers the original word. -/
@[simp] theorem CollisionWord.reverse_reverse {n m : ℕ} (w : CollisionWord n m) :
    w.reverse.reverse = w := by
  apply Subtype.ext
  funext i
  simp only [CollisionWord.reverse, Fin.rev_rev]

/-- Word reversal is an involutive bijection, used to transpose the diagram sum. -/
def reverseWordEquiv (n m : ℕ) : CollisionWord n m ≃ CollisionWord n m where
  toFun := CollisionWord.reverse
  invFun := CollisionWord.reverse
  left_inv := CollisionWord.reverse_reverse
  right_inv := CollisionWord.reverse_reverse

end Critical2DKPZ.DeltaBose
