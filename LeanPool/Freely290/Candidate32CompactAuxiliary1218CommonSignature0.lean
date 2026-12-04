/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32CompactAuxiliary1218Signatures
public import LeanPool.Freely290.GroupedCosetCommonMask

/-! # Candidate 32 compact auxiliary 1218 common signature 0

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

theorem candidate32CompactAuxiliary1218Joint0 :
    (candidate32CompactAuxiliary1218Q6Set 0).all
        (fun a ↦
          (candidate32CompactAuxiliary1218Q7Set 0).all fun b ↦
            (candidate32CompactAuxiliary1218Q29Set 0).all fun v ↦
              groupedCosetCommonCheck 100 a b v) =
      true :=
  by apply groupedJointSet_of_common_mask 0xfffff <;> decide +kernel

end Freely290
