/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.BitPlanePeriodicUniversal

/-! # Candidate 27 alternate sparse 547 via 17794 coefficients

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The candidate 27 alternate sparse 547 via 17794 c data used in the quadratic-form certificates.
-/
def candidate27AlternateSparse547Via17794C : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 29, 0, -1, -6, -1, -3, -1⟩
/-- The candidate 27 alternate sparse 547 via 17794 step data used in the quadratic-form
certificates.
-/
def candidate27AlternateSparse547Via17794Step : List Bool :=
  [false, false, true, false, false, false, false, false, true, true, false, true, false,
    false, false, true]

end Freely290
