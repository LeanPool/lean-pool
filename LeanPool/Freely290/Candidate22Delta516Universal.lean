/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22Delta516Tail
public import LeanPool.Freely290.Candidate22Delta516Initial

/-! # Candidate 22 delta 516 universal

Finite checks and representation data for escalation candidate 22.
-/

@[expose] public section
namespace Freely290

theorem candidate22Delta516_universal :
    Universal candidate22Delta516Matrix.toQuadraticForm' := by
  apply candidate22Delta516TailCertificate.universal_of_initial_checks
  intro n hn
  exact candidate22Delta516_represents_initial (Finset.mem_Icc.mp hn).2

end Freely290
