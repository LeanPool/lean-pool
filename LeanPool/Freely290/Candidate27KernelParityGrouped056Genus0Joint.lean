/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelParityGrouped056Genus0Signature0

/-! # Candidate 27 kernel parity grouped 056 genus 0 joint

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

private def candidate27KernelParityGrouped056Genus0Keys : List GroupedCosetKey :=
  [(1, 1, 0)]
private theorem candidate27KernelParityGrouped056Genus0AllKeys :
    ∀ key ∈ candidate27KernelParityGrouped056Genus0Keys,
      groupedCosetKeyValid 16 candidate27KernelParityGrouped056Genus0Factor8ClassesGroup
          candidate27KernelParityGrouped056Genus0Factor7ClassesGroup
          candidate27KernelParityGrouped056Genus0Factor1ClassesGroup key =
        true :=
  by
  intro key hk
  simp only [candidate27KernelParityGrouped056Genus0Keys, List.mem_cons, List.not_mem_nil,
    or_false] at hk
  subst key; exact candidate27KernelParityGrouped056Genus0Key0
private theorem candidate27KernelParityGrouped056Genus0KeyCoverage :
    groupedCosetSignatureCoverage [3, 19, 27] 56 1
        candidate27KernelParityGrouped056Genus0Keys
        (fun r ↦
          (candidate27KernelParityGrouped056Genus0Factor8ClassesIndex (r % 8),
            candidate27KernelParityGrouped056Genus0Factor7ClassesIndex (r % 7),
            candidate27KernelParityGrouped056Genus0Factor1ClassesIndex (r % 1))) =
      true :=
  by decide +kernel
theorem candidate27KernelParityGrouped056Genus0Joint :
    ∀ r : Fin 56,
      groupedCosetJointCheck 16 8 7 1 56 [3, 19, 27]
          candidate27KernelParityGrouped056Genus0Factor8Classes
          candidate27KernelParityGrouped056Genus0Factor7Classes
          candidate27KernelParityGrouped056Genus0Factor1Classes r.val =
        true :=
  groupedCosetJointCheck_of_signatures (count := 16) (q₀ := 8) (q₁ := 7) (q₂ := 1)
    (period := 56) (copies := 1) (by decide) (by decide) [3, 19, 27]
    candidate27KernelParityGrouped056Genus0Factor8ClassesIndex
    candidate27KernelParityGrouped056Genus0Factor7ClassesIndex
    candidate27KernelParityGrouped056Genus0Factor1ClassesIndex
    candidate27KernelParityGrouped056Genus0Factor8ClassesGroup
    candidate27KernelParityGrouped056Genus0Factor7ClassesGroup
    candidate27KernelParityGrouped056Genus0Factor1ClassesGroup
    candidate27KernelParityGrouped056Genus0Keys
    candidate27KernelParityGrouped056Genus0AllKeys
    candidate27KernelParityGrouped056Genus0KeyCoverage

end Freely290
