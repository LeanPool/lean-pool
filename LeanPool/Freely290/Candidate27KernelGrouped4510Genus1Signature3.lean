/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped4510Genus1ColumnSet1

/-! # Candidate 27 kernel grouped 4510 genus 1 signature 3

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

private def candidate27KernelGrouped4510Genus1Pruned3A : List ℕ :=
  [0x1b802000001d36e73d38c7a8bf6b73ff8f7fffafffeed07031ce82bc0,
    0x47fffffffe2dd99e2c73ffff09019913f50214ffe12769f1e02d41c0,
    0x207f7fdffdb71583ba0087b9b0bc9db1ffd0215ffe1ffffffffffffc0,
    0x2466a8b26657dd9bfac7bffff0bc9db1ffd0215ffe1ffffffffffffc0]
private def candidate27KernelGrouped4510Genus1Pruned3B : List ℕ :=
  [0x3fa26fc7f84140301f7fe8577020803e401e0e2fff0020a1808b3203f,
    0x3f820fc7f80d64f01f7fe8577420803e401e0e2ffe0020a1808b3403f,
    0x3f920fd7f8014838fffff8577020803e401e0e2ffe2020a1808b3083f,
    0x3f820fc7f80140301f7fe85770a3b13e407f6f2ffe0020a1808b3023f,
    0x3f820fc7fa8140301f7fe857706c843e5b9e0e7ffe0020a1808b3003f,
    0x3fc20fc7f831d2331f7feaf77020803e401e0e2ffe4020a1808b3103f,
    0x3f8e0fcffc0141341f7fed5ff020c2fe401e9eaffe0020a1808b3043f,
    0x3f831fe7f80140301f7fe8577930803e641e0e2ffe1c78a198eb7803f,
    0x3f828fc7f90340301f7fe8577220883fc01e0e2ffe83a7ffe79fb003f]
private def candidate27KernelGrouped4510Genus1Pruned3CA : ℕ :=
  0x200000001481200007a8b00011910f50210ffe0250101002801c0
private def candidate27KernelGrouped4510Genus1Pruned3CB : ℕ :=
  0x3f820fc7f80140301f7fe8577020803e401e0e2ffe0020a1808b3003f
private theorem candidate27KernelGrouped4510Genus1Pruned3Bounded :
    (candidate27KernelGrouped4510Genus1Factor10ClassesGroup 2).all
        (fun a ↦ decide (a < 2 ^ 226)) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4510Genus1Pruned3CommonA :
    (candidate27KernelGrouped4510Genus1Factor10ClassesGroup 2).all
        (fun a ↦
          (candidate27KernelGrouped4510Genus1Pruned3CA &&& a) ==
            candidate27KernelGrouped4510Genus1Pruned3CA) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4510Genus1Pruned3CommonB :
    (candidate27KernelGrouped4510Genus1Factor11ClassesGroup 0).all
        (fun b ↦
          (candidate27KernelGrouped4510Genus1Pruned3CB &&& b) ==
            candidate27KernelGrouped4510Genus1Pruned3CB) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4510Genus1Pruned3FilterA :
    candidate27KernelGrouped4510Genus1Pruned3A =
      (candidate27KernelGrouped4510Genus1Factor10ClassesGroup 2).filter
        (fun a ↦
          (a &&& candidate27KernelGrouped4510Genus1Pruned3CB &&&
              candidate27KernelGrouped4510Genus1ColumnSet1Base) ==
            0) :=
  by decide +kernel
private theorem candidate27KernelGrouped4510Genus1Pruned3FilterB :
    candidate27KernelGrouped4510Genus1Pruned3B =
      (candidate27KernelGrouped4510Genus1Factor11ClassesGroup 0).filter
        (fun b ↦
          (candidate27KernelGrouped4510Genus1Pruned3CA &&& b &&&
              candidate27KernelGrouped4510Genus1ColumnSet1Base) ==
            0) :=
  by decide +kernel
private theorem candidate27KernelGrouped4510Genus1Pruned3Reduced :
    candidate27KernelGrouped4510Genus1Pruned3A.all
        (fun a ↦
          candidate27KernelGrouped4510Genus1Pruned3B.all
            (fun b ↦
              (a &&& b &&& candidate27KernelGrouped4510Genus1ColumnSet1Base != 0) ||
                decide
                  (groupedMissedColumns candidate27KernelGrouped4510Genus1ColumnSet1Cols
                      (a &&& b) <
                    2))) =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped4510Genus1Key3 :
    groupedCosetKeyValid 226 candidate27KernelGrouped4510Genus1Factor10ClassesGroup
        candidate27KernelGrouped4510Genus1Factor11ClassesGroup
        candidate27KernelGrouped4510Genus1Factor41ClassesGroup (2, 0, 1) =
      true :=
  groupedJointSet_of_pruned_columns (count := 226)
    candidate27KernelGrouped4510Genus1ColumnSet1Base 2
    candidate27KernelGrouped4510Genus1Pruned3CA
    candidate27KernelGrouped4510Genus1Pruned3CB
    candidate27KernelGrouped4510Genus1ColumnSet1Cols
    (candidate27KernelGrouped4510Genus1Factor10ClassesGroup 2)
    (candidate27KernelGrouped4510Genus1Factor11ClassesGroup 0)
    (candidate27KernelGrouped4510Genus1Factor41ClassesGroup 1)
    candidate27KernelGrouped4510Genus1Pruned3A candidate27KernelGrouped4510Genus1Pruned3B
    candidate27KernelGrouped4510Genus1ColumnSet1Common
    candidate27KernelGrouped4510Genus1ColumnSet1Enough
    candidate27KernelGrouped4510Genus1Pruned3Bounded
    candidate27KernelGrouped4510Genus1Pruned3CommonA
    candidate27KernelGrouped4510Genus1Pruned3CommonB
    candidate27KernelGrouped4510Genus1Pruned3FilterA
    candidate27KernelGrouped4510Genus1Pruned3FilterB
    candidate27KernelGrouped4510Genus1Pruned3Reduced

end Freely290
