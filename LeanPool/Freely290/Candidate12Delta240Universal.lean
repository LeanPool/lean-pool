/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate12Delta240Transfer
public import LeanPool.Freely290.GeneratedCandidate12Delta240Initial

/-! # Candidate 12 delta 240 universal

Finite checks and representation data for escalation candidate 12.
-/

@[expose] public section

namespace Freely290

theorem candidate12Delta240_universal : Universal candidate12Delta240Matrix.toQuadraticForm' :=
  candidate12Delta240Tail.universal_of_initial_checks candidate12Delta240Initial.checks

end Freely290
