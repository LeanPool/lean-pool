/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.BitPlanePeriodicUniversal

/-! # Candidate 27 alternate sparse 888 via 2130 coefficients

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The candidate 27 alternate sparse 888 via 2130 c data used in the quadratic-form certificates.
-/
def candidate27AlternateSparse888Via2130C : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 29, 0, -1, -1, -1, -3, -2⟩
/-- The candidate 27 alternate sparse 888 via 2130 step data used in the quadratic-form
certificates.
-/
def candidate27AlternateSparse888Via2130Step : List Bool :=
  [false, false, true, false, false, true, false, true, false, false, false, false, true]

end Freely290
