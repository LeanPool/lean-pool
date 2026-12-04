/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped702Genus1Classes
public import LeanPool.Freely290.GroupedCosetCommonMask

/-! # Candidate 27 kernel grouped 702 genus 1 joint small keys 1

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped702Genus1JointSmallKey1 :
    groupedCosetKeyValid 36 candidate27KernelGrouped702Genus1Factor2ClassesGroup
        candidate27KernelGrouped702Genus1Factor27ClassesGroup
        candidate27KernelGrouped702Genus1Factor13ClassesGroup (0, 0, 1) =
      true :=
  by decide +kernel

end Freely290
