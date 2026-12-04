/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32CompactAuxiliary2562ResidualSignature1

/-! # Candidate 32 compact auxiliary 2562 common signature 1

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

theorem candidate32CompactAuxiliary2562Joint1 :
    (candidate32CompactAuxiliary2562Q6Set 0).all
        (fun a ↦
          (candidate32CompactAuxiliary2562Q7Set 0).all fun b ↦
            (candidate32CompactAuxiliary2562Q61Set 1).all fun c ↦
              groupedCosetCommonCheck 204 a b c) =
      true :=
  candidate32CompactAuxiliary2562Residual1Joint

end Freely290
