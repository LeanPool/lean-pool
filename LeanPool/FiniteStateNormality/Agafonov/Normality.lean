/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Target

/-!
# Normality
-/

@[expose] public section

namespace Agafonov
variable {b : Nat} {x : Nat → Fin b}

/-- Every block of a normal stream occurs an unbounded number of times. -/
theorem IsNormal.blockCount_unbounded (hx : IsNormal x) (w : List (Fin b)) (K : Nat) :
    ∃ n, K < blockCount x w n := by
  obtain ⟨N, hN⟩ := hx w 2 (by decide)
  let n := N + 2 * (b ^ w.length * K) + 1
  have hn : N ≤ n := by omega
  have hlow := (hN n hn).2
  refine ⟨n, ?_⟩
  apply Nat.lt_of_not_ge
  intro hle
  have hmul : 2 * (b ^ w.length * blockCount x w n) ≤ 2 * (b ^ w.length * K) :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (b ^ w.length) hle)
  omega

/-- A useful first consequence for the recurrent-component argument. -/
theorem IsNormal.block_occurs (hx : IsNormal x) (w : List (Fin b)) :
    ∃ i, prefixList (fun j => x (i + j)) w.length = w := by
  obtain ⟨n, hn⟩ := hx.blockCount_unbounded w 0
  obtain ⟨i, _, hi⟩ := List.countP_pos_iff.mp hn
  exact ⟨i, by simpa using hi⟩

end Agafonov
