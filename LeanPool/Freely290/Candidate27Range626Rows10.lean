/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Range626Core

/-! # Candidate 27 range 626 rows 10

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The candidate 27 range 626 active part 30 entry in the finite verification table. -/
def candidate27Range626ActivePart30 : List ℕ :=
  [35210, 35266, 35278, 35342, 35402, 35462, 35506, 35526]

theorem candidate27Range626ActivePart30Word :
    normResidueBits candidate27Range626ActivePart30 =
      ((freelyPackedNat%[
          0x1000010000000000,
          0x1000000000000001000000000000001000000000000000100100000000000001
        ] :
          ℕ) <<<
        35210) :=
  by decide +kernel

private def candidate27Range626ActivePart30Values0 : List ℕ :=
  [35210, 35266, 35278, 35342, 35402, 35462, 35506, 35526]
private theorem candidate27Range626ActivePart30Values0Checked :
    candidate27Range626ActivePart30Values0.all candidate27Range626ActiveTest = true := by
  decide +kernel
theorem candidate27Range626ActivePart30Valid :
    candidate27Range626ActivePart30.all candidate27Range626ActiveTest = true :=
  by
  change (candidate27Range626ActivePart30Values0).all candidate27Range626ActiveTest = true
  exact candidate27Range626ActivePart30Values0Checked

end Freely290
