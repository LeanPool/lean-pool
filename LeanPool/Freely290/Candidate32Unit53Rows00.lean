/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32Unit53Data

/-! # Candidate 32 unit 53 rows 00

Finite checks and representation data for escalation candidate 32.
-/

@[expose] public section
namespace Freely290

theorem candidate32Unit53Row00 : candidate32Unit53Row 0 := by decide +kernel

theorem candidate32Unit53Row01 : candidate32Unit53Row 1 := by decide +kernel

theorem candidate32Unit53Row02 : candidate32Unit53Row 2 := by decide +kernel

theorem candidate32Unit53Row03 : candidate32Unit53Row 3 := by decide +kernel

end Freely290
