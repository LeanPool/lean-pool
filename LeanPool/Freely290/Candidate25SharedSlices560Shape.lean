/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SharedBinaryInitialSlice

/-! # Candidate 25 shared slices 560 shape

Finite checks and representation data for escalation candidate 25.
-/

@[expose] public section
namespace Freely290

/-- The candidate 25 shared slices 560 shape data used in the quadratic-form certificates. -/
def candidate25SharedSlices560Shape : SplitBinaryQuartic := ⟨-1,-6,-3,-1,5,0,29⟩

end Freely290
