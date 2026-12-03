/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelParityGrouped056Genus0Classes
public import LeanPool.Freely290.GroupedCosetCommonMask

/-! # Candidate 27 kernel parity grouped 056 genus 0 signature 0

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelParityGrouped056Genus0Key0 :
    groupedCosetKeyValid 16 candidate27KernelParityGrouped056Genus0Factor8ClassesGroup
        candidate27KernelParityGrouped056Genus0Factor7ClassesGroup
        candidate27KernelParityGrouped056Genus0Factor1ClassesGroup (1, 1, 0) =
      true :=
  by decide +kernel

end Freely290
