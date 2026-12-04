/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped390Genus1Classes
public import LeanPool.Freely290.GroupedCosetCommonMask

/-! # Candidate 27 kernel grouped 390 genus 1 joint small keys 1

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped390Genus1JointSmallKey4 :
    groupedCosetKeyValid 53 candidate27KernelGrouped390Genus1Factor5ClassesGroup
        candidate27KernelGrouped390Genus1Factor6ClassesGroup
        candidate27KernelGrouped390Genus1Factor13ClassesGroup (0, 2, 2) =
      true :=
  by apply groupedJointSet_of_common_mask 0x407ff <;> decide +kernel

theorem candidate27KernelGrouped390Genus1JointSmallKey12 :
    groupedCosetKeyValid 53 candidate27KernelGrouped390Genus1Factor5ClassesGroup
        candidate27KernelGrouped390Genus1Factor6ClassesGroup
        candidate27KernelGrouped390Genus1Factor13ClassesGroup (2, 2, 2) =
      true :=
  by apply groupedJointSet_of_common_mask 0x407ff <;> decide +kernel

theorem candidate27KernelGrouped390Genus1JointSmallKey10 :
    groupedCosetKeyValid 53 candidate27KernelGrouped390Genus1Factor5ClassesGroup
        candidate27KernelGrouped390Genus1Factor6ClassesGroup
        candidate27KernelGrouped390Genus1Factor13ClassesGroup (2, 2, 0) =
      true :=
  by apply groupedJointSet_of_common_mask 0x407ff <;> decide +kernel

theorem candidate27KernelGrouped390Genus1JointSmallKey11 :
    groupedCosetKeyValid 53 candidate27KernelGrouped390Genus1Factor5ClassesGroup
        candidate27KernelGrouped390Genus1Factor6ClassesGroup
        candidate27KernelGrouped390Genus1Factor13ClassesGroup (2, 2, 1) =
      true :=
  by decide +kernel

theorem candidate27KernelGrouped390Genus1JointSmallKey6 :
    groupedCosetKeyValid 53 candidate27KernelGrouped390Genus1Factor5ClassesGroup
        candidate27KernelGrouped390Genus1Factor6ClassesGroup
        candidate27KernelGrouped390Genus1Factor13ClassesGroup (2, 0, 0) =
      true :=
  by apply groupedJointSet_of_common_mask 0x407ff <;> decide +kernel

theorem candidate27KernelGrouped390Genus1JointSmallKey3 :
    groupedCosetKeyValid 53 candidate27KernelGrouped390Genus1Factor5ClassesGroup
        candidate27KernelGrouped390Genus1Factor6ClassesGroup
        candidate27KernelGrouped390Genus1Factor13ClassesGroup (0, 2, 0) =
      true :=
  by apply groupedJointSet_of_common_mask 0x407ff <;> decide +kernel

end Freely290
