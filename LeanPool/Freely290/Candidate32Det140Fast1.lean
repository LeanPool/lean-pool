/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32Det140FastHead

/-! # Candidate 32 det 140 fast 1

Finite checks and representation data for escalation candidate 32.
-/

@[expose] public section

namespace Freely290

theorem candidate32Det140Fast04 : ∀ l h, candidate32Det140Fiber 0 2 10 l h := by decide +kernel

theorem candidate32Det140Fast05 : ∀ l h, candidate32Det140Fiber 0 3 2 l h := by decide +kernel

theorem candidate32Det140Fast06 : ∀ l h, candidate32Det140Fiber 0 3 4 l h := by decide +kernel

theorem candidate32Det140Fast07 : ∀ l h, candidate32Det140Fiber 0 3 6 l h := by decide +kernel

end Freely290
