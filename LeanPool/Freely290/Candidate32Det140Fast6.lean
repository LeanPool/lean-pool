/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32Det140FastHead

/-! # Candidate 32 det 140 fast 6

Finite checks and representation data for escalation candidate 32.
-/

@[expose] public section

namespace Freely290

theorem candidate32Det140Fast24 : ∀ l h, candidate32Det140Fiber 2 0 6 l h := by decide +kernel

theorem candidate32Det140Fast25 : ∀ l h, candidate32Det140Fiber 2 1 6 l h := by decide +kernel

theorem candidate32Det140Fast26 : ∀ l h, candidate32Det140Fiber 2 5 6 l h := by decide +kernel

theorem candidate32Det140Fast27 : ∀ l h, candidate32Det140Fiber 2 6 6 l h := by decide +kernel

end Freely290
