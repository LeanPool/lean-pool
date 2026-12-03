/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.FiniteBinaryShiftMask

/-! # Candidate 32 affine 462 shape

Finite checks and representation data for escalation candidate 32.
-/

@[expose] public section
namespace Freely290

/-- The candidate 32 affine 462 shape data used in the quadratic-form certificates. -/
def candidate32Affine462Shape : SplitBinaryQuartic := ⟨0,0,-1,-2,5,-1,13⟩

/-- The integral matrix for the candidate 32 affine 462 computation. -/
def candidate32Affine462Matrix := candidate32Affine462Shape.matrix

end Freely290
