/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrimeBinarySlices
public import LeanPool.Freely290.SharedBinaryWindowBasisR1024

/-! # Candidate 26 ordinary shared window 154 form

Finite checks and representation data for escalation candidate 26.
-/

@[expose] public section
namespace Freely290

/-- The candidate 26 ordinary shared window 154 c entry in the finite verification table. -/
def candidate26OrdinarySharedWindow154C : SplitBinaryQuartic := ⟨-1,-1,-2,-3,5,-4,10⟩

end Freely290
