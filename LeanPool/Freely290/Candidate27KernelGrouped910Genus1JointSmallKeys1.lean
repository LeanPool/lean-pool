/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped910Genus1Classes
public import LeanPool.Freely290.GroupedCosetCommonMask

/-! # Candidate 27 kernel grouped 910 genus 1 joint small keys 1

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped910Genus1JointSmallKey1 :
    groupedCosetKeyValid 61 candidate27KernelGrouped910Genus1Factor7ClassesGroup
        candidate27KernelGrouped910Genus1Factor10ClassesGroup
        candidate27KernelGrouped910Genus1Factor13ClassesGroup (0, 0, 2) =
      true :=
  by apply groupedJointSet_of_common_mask 0x40000000a007fff <;> decide +kernel

theorem candidate27KernelGrouped910Genus1JointSmallKey3 :
    groupedCosetKeyValid 61 candidate27KernelGrouped910Genus1Factor7ClassesGroup
        candidate27KernelGrouped910Genus1Factor10ClassesGroup
        candidate27KernelGrouped910Genus1Factor13ClassesGroup (0, 2, 2) =
      true :=
  by apply groupedJointSet_of_common_mask 0x40000000a007fff <;> decide +kernel

theorem candidate27KernelGrouped910Genus1JointSmallKey7 :
    groupedCosetKeyValid 61 candidate27KernelGrouped910Genus1Factor7ClassesGroup
        candidate27KernelGrouped910Genus1Factor10ClassesGroup
        candidate27KernelGrouped910Genus1Factor13ClassesGroup (2, 0, 0) =
      true :=
  by apply groupedJointSet_of_common_mask 0x40000000a007fff <;> decide +kernel

theorem candidate27KernelGrouped910Genus1JointSmallKey5 :
    groupedCosetKeyValid 61 candidate27KernelGrouped910Genus1Factor7ClassesGroup
        candidate27KernelGrouped910Genus1Factor10ClassesGroup
        candidate27KernelGrouped910Genus1Factor13ClassesGroup (1, 2, 0) =
      true :=
  by decide +kernel

theorem candidate27KernelGrouped910Genus1JointSmallKey4 :
    groupedCosetKeyValid 61 candidate27KernelGrouped910Genus1Factor7ClassesGroup
        candidate27KernelGrouped910Genus1Factor10ClassesGroup
        candidate27KernelGrouped910Genus1Factor13ClassesGroup (1, 0, 2) =
      true :=
  by apply groupedJointSet_of_common_mask 0x40000000a007fff <;> decide +kernel

theorem candidate27KernelGrouped910Genus1JointSmallKey6 :
    groupedCosetKeyValid 61 candidate27KernelGrouped910Genus1Factor7ClassesGroup
        candidate27KernelGrouped910Genus1Factor10ClassesGroup
        candidate27KernelGrouped910Genus1Factor13ClassesGroup (1, 2, 2) =
      true :=
  by apply groupedJointSet_of_common_mask 0x40000000a007fff <;> decide +kernel

theorem candidate27KernelGrouped910Genus1JointSmallKey2 :
    groupedCosetKeyValid 61 candidate27KernelGrouped910Genus1Factor7ClassesGroup
        candidate27KernelGrouped910Genus1Factor10ClassesGroup
        candidate27KernelGrouped910Genus1Factor13ClassesGroup (0, 2, 0) =
      true :=
  by apply groupedJointSet_of_common_mask 0x40000000a007fff <;> decide +kernel

end Freely290
