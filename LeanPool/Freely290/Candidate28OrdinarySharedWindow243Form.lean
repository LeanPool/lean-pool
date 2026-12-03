/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrimeBinarySlices
public import LeanPool.Freely290.SharedBinaryWindowBasisR1024

/-! # Candidate 28 ordinary shared window 243 form

Finite checks and representation data for escalation candidate 28.
-/

@[expose] public section
namespace Freely290

/-- The candidate 28 ordinary shared window 243 c entry in the finite verification table. -/
def candidate28OrdinarySharedWindow243C : SplitBinaryQuartic := ⟨-1,-1,0,-1,5,-2,10⟩

end Freely290
