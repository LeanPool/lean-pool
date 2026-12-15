/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrimeBinarySlices
public import LeanPool.Freely290.SharedBinaryWindowBasisR1024

/-! # Candidate 27 large slice 834 form

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The candidate 27 large slice 834 c data used in the quadratic-form certificates. -/
def candidate27LargeSlice834C : SplitBinaryQuartic := ⟨-1,-3,-1,-3,5,1,29⟩

end Freely290
