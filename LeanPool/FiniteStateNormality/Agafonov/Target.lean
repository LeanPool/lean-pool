/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Stream

/-!
# Target
-/

@[expose] public section

namespace Agafonov

/-- Sliding occurrences starting at the positions `0, ..., n-1`.
The last window can extend beyond `n`; this convention has only a bounded
boundary difference from counting windows wholly contained in a prefix. -/
def blockCount {b : Nat} (x : Nat → Fin b) (w : List (Fin b)) (n : Nat) : Nat :=
  (List.range n).countP (fun i => prefixList (fun j => x (i + j)) w.length == w)

/-- Borel normality expressed with integer arithmetic. For every positive integer
`e`, the absolute discrepancy between `b^|w| * count(w,n)` and `n` is eventually
at most `n/e`. The two inequalities avoid truncated natural subtraction.
No finite-state selection property is built into this definition. -/
def IsNormal {b : Nat} (x : Nat → Fin b) : Prop :=
  ∀ w : List (Fin b), ∀ e : Nat, 0 < e → ∃ N : Nat, ∀ n : Nat, N ≤ n →
    e * (b ^ w.length * blockCount x w n) ≤ e * n + n ∧
    e * n ≤ e * (b ^ w.length * blockCount x w n) + n

/-- The exact classical uniform-base preservation proposition.
It is proved by `Agafonov.agafonov` in `AgafonovTheorem.lean`. -/
def AgafonovTheorem : Prop :=
  ∀ b : Nat, 2 ≤ b → ∀ q : Nat, ∀ M : Selector (Fin b) (Fin q),
    ∀ x y : Nat → Fin b,
      IsNormal x → M.InfiniteOutput x → M.Produces x y → IsNormal y

end Agafonov
