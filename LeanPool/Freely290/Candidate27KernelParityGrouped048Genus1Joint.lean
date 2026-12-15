/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelParityGrouped048Genus1Classes
public import LeanPool.Freely290.GroupedCosetCommonMask

/-! # Candidate 27 kernel parity grouped 048 genus 1 joint

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelParityGrouped048Genus1JointSmallKey0 :
    groupedCosetKeyValid 6 candidate27KernelParityGrouped048Genus1Factor16ClassesGroup
        candidate27KernelParityGrouped048Genus1Factor3ClassesGroup
        candidate27KernelParityGrouped048Genus1Factor1ClassesGroup (1, 1, 0) =
      true :=
  by decide +kernel

private def candidate27KernelParityGrouped048Genus1Keys : List GroupedCosetKey :=
  [(1, 1, 0)]
private theorem candidate27KernelParityGrouped048Genus1AllKeys :
    ∀ key ∈ candidate27KernelParityGrouped048Genus1Keys,
      groupedCosetKeyValid 6 candidate27KernelParityGrouped048Genus1Factor16ClassesGroup
          candidate27KernelParityGrouped048Genus1Factor3ClassesGroup
          candidate27KernelParityGrouped048Genus1Factor1ClassesGroup key =
        true :=
  by
  intro key hk
  simp only [candidate27KernelParityGrouped048Genus1Keys, List.mem_cons, List.not_mem_nil,
    or_false] at hk
  subst key; exact candidate27KernelParityGrouped048Genus1JointSmallKey0
private theorem candidate27KernelParityGrouped048Genus1KeyCoverage :
    groupedCosetSignatureCoverage [11] 24 2 candidate27KernelParityGrouped048Genus1Keys
        (fun r ↦
          (candidate27KernelParityGrouped048Genus1Factor16ClassesIndex (r % 16),
            candidate27KernelParityGrouped048Genus1Factor3ClassesIndex (r % 3),
            candidate27KernelParityGrouped048Genus1Factor1ClassesIndex (r % 1))) =
      true :=
  by decide +kernel
theorem candidate27KernelParityGrouped048Genus1Joint :
    ∀ r : Fin 48,
      groupedCosetJointCheck 6 16 3 1 24 [11]
          candidate27KernelParityGrouped048Genus1Factor16Classes
          candidate27KernelParityGrouped048Genus1Factor3Classes
          candidate27KernelParityGrouped048Genus1Factor1Classes r.val =
        true :=
  groupedCosetJointCheck_of_signatures (count := 6) (q₀ := 16) (q₁ := 3) (q₂ := 1)
    (period := 24) (copies := 2) (by decide) (by decide) [11]
    candidate27KernelParityGrouped048Genus1Factor16ClassesIndex
    candidate27KernelParityGrouped048Genus1Factor3ClassesIndex
    candidate27KernelParityGrouped048Genus1Factor1ClassesIndex
    candidate27KernelParityGrouped048Genus1Factor16ClassesGroup
    candidate27KernelParityGrouped048Genus1Factor3ClassesGroup
    candidate27KernelParityGrouped048Genus1Factor1ClassesGroup
    candidate27KernelParityGrouped048Genus1Keys
    candidate27KernelParityGrouped048Genus1AllKeys
    candidate27KernelParityGrouped048Genus1KeyCoverage

end Freely290
