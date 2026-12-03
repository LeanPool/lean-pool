/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped5278Genus1Classes
public import LeanPool.Freely290.GroupedCosetCommonMask

/-! # Candidate 27 kernel grouped 5278 genus 1 signature 3

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped5278Genus1Key3 :
    groupedCosetKeyValid 119 candidate27KernelGrouped5278Genus1Factor13ClassesGroup
        candidate27KernelGrouped5278Genus1Factor14ClassesGroup
        candidate27KernelGrouped5278Genus1Factor29ClassesGroup (1, 2, 1) =
      true :=
  by
  apply groupedJointSet_of_common_mask 0x4000000000001f80000001ffffffff <;> decide +kernel

end Freely290
