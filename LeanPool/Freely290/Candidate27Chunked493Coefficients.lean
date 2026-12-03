/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.BitPlanePeriodicUniversal

/-! # Candidate 27 chunked 493 coefficients

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- A bounded part of the coefficient or witness data for candidate 27 chunked 493 c. -/
def candidate27Chunked493C : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 29, 0, -1, -7, -1, -1, 1⟩
/-- A bounded part of the coefficient or witness data for candidate 27 chunked 493 step. -/
def candidate27Chunked493Step : List Bool :=
  [false, false, true, false, false, false, false, false, true, true, false, true, false,
    false, false, true]

end Freely290
