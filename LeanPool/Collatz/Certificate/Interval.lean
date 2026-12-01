/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.BoundedSieve
public import LeanPool.Collatz.Kernel

/-! # Joining intervals of independently checked residues -/

public section

namespace Collatz

/-- One point check is the replay certificate for the one-element interval at that point. -/
theorem kallFrom_single {check : ℕ → Bool} {start : ℕ} (h : check start = true) :
    kallFrom check start 1 = true := by
  change (check (start + 0) && true) = true
  simpa only [Nat.add_zero, Bool.and_true] using h

end Collatz
