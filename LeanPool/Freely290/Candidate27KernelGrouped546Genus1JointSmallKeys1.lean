/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped546Genus1Classes
public import LeanPool.Freely290.GroupedCosetCommonMask

/-! # Candidate 27 kernel grouped 546 genus 1 joint small keys 1

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped546Genus1JointSmallKey7 :
    groupedCosetKeyValid 58 candidate27KernelGrouped546Genus1Factor6ClassesGroup
        candidate27KernelGrouped546Genus1Factor7ClassesGroup
        candidate27KernelGrouped546Genus1Factor13ClassesGroup (2, 1, 2) =
      true :=
  by apply groupedJointSet_of_common_mask 0x40001400040fff <;> decide +kernel

theorem candidate27KernelGrouped546Genus1JointSmallKey6 :
    groupedCosetKeyValid 58 candidate27KernelGrouped546Genus1Factor6ClassesGroup
        candidate27KernelGrouped546Genus1Factor7ClassesGroup
        candidate27KernelGrouped546Genus1Factor13ClassesGroup (2, 0, 2) =
      true :=
  by apply groupedJointSet_of_common_mask 0x40001400040fff <;> decide +kernel

theorem candidate27KernelGrouped546Genus1JointSmallKey2 :
    groupedCosetKeyValid 58 candidate27KernelGrouped546Genus1Factor6ClassesGroup
        candidate27KernelGrouped546Genus1Factor7ClassesGroup
        candidate27KernelGrouped546Genus1Factor13ClassesGroup (0, 2, 0) =
      true :=
  by apply groupedJointSet_of_common_mask 0x40001400040fff <;> decide +kernel

end Freely290
