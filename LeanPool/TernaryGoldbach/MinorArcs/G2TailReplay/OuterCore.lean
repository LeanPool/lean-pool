/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailNumCore

/-! # Consecutive ranges of the rounded outer tail sum -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- The outer terms with indices in `[offset, offset + length)`. -/
def outerCFrom (tree : Tr (ℕ × ℕ)) (denominators : List ℕ) (offset : ℕ) : ℕ → ℕ
  | 0 => 0
  | length + 1 => outerCFrom tree denominators offset length +
      termC tree denominators (2 * (offset + length) + 1)

theorem outerC_eq_from (tree : Tr (ℕ × ℕ)) (denominators : List ℕ) (length : ℕ) :
    outerC tree denominators length = outerCFrom tree denominators 0 length := by
  induction length with
  | zero => rfl
  | succ length ih => rw [outerC, outerCFrom, Nat.zero_add, ih]

theorem outerCFrom_append (tree : Tr (ℕ × ℕ)) (denominators : List ℕ) (offset first second : ℕ) :
    outerCFrom tree denominators offset (first + second) =
      outerCFrom tree denominators offset first +
        outerCFrom tree denominators (offset + first) second := by
  induction second with
  | zero => simp [outerCFrom]
  | succ second ih =>
    rw [Nat.add_succ, outerCFrom, outerCFrom, ih, Nat.add_assoc, Nat.add_assoc]

end TernaryGoldbach.MinorArcs.G2TailNum
