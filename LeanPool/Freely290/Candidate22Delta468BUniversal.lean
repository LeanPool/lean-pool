/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta468BTail
public import LeanPool.Freely290.Candidate22Delta468BInitial

/-! # Candidate 22 delta 468 buniversal

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

theorem candidate22Delta468B_universal :
    Universal candidate22Delta468BMatrix.toQuadraticForm' := by
  apply candidate22Delta468BTailCertificate.universal_of_initial_checks
  intro n hn
  exact candidate22Delta468B_represents_initial (Finset.mem_Icc.mp hn).2

end Freely290
