/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped4510Genus1Classes
public import LeanPool.Freely290.GroupedCosetCommonMask

/-! # Candidate 27 kernel grouped 4510 genus 1 signature 4

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped4510Genus1Key4 :
    groupedCosetKeyValid 226 candidate27KernelGrouped4510Genus1Factor10ClassesGroup
        candidate27KernelGrouped4510Genus1Factor11ClassesGroup
        candidate27KernelGrouped4510Genus1Factor41ClassesGroup (2, 1, 1) =
      true :=
  by
  apply
      groupedJointSet_of_common_mask
        0x2003e00000000000000fc000000000000001e00000000007fff <;>
    decide +kernel

end Freely290
