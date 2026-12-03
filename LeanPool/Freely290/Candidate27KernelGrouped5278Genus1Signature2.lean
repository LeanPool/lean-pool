/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped5278Genus1ColumnSet0

/-! # Candidate 27 kernel grouped 5278 genus 1 signature 2

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

private def candidate27KernelGrouped5278Genus1Pruned2A : List ℕ :=
  [0x5c0020310ffe26c4c8786f89ce020, 0x5e8020310ffe26c4c8786f8c06af0,
    0x568020310ffe06c4c8786d8dceaf0, 0x5c0020310ffe27c4fa7def8a16020,
    0x1dc40a03f2ffe2ec4c8786f8806020, 0x540020310ffe07c4fa7ded8bde020,
    0x7d002031dffe26c4c8786fb826520, 0x1d440a03f2ffe0ec4c8786d89ce020,
    0x75002031dffe06c4c8786db9ee520, 0x25c0020310ffe26ffcdfa7fc806020,
    0x2540020310ffe06ffcdfa7dc9ce020, 0x568020310ffe07c4fa7ded8e16af0,
    0x1d6c0a03f2ffe0ec4c8786d8c06af0, 0x77802031dffe06c4c8786dbc26ff0,
    0x1d440a03f2ffe0fc4fa7ded8a16020, 0x75002031dffe07c4fa7dedba36520,
    0x1f540a03ffffe0ec4c8786db826520, 0x2568020310ffe06ffcdfa7dcc06af0,
    0x5c3f7ff10ffff6c4c8786f8806020, 0x2540020310ffe07fffffffdca16020,
    0x3d440a03f2ffe0effcdfa7dc806020, 0x543f7ff10fffd6c4c8786d89ce020,
    0x275002031dffe06ffcdfa7df826520, 0x56bf7ff10fffd6c4c8786d8c06af0,
    0x543f7ff10fffd7c4fa7ded8a16020, 0x1d47fffff2fffdec4c8786d8806020,
    0x753f7ff1dfffd6c4c8786db826520, 0x2543f7ff10fffd6ffcdfa7dc806020]
private def candidate27KernelGrouped5278Genus1Pruned2B : List ℕ :=
  [0x4c23f7fccf07e4f02643622511184f, 0x4c69f7fccf07e4f02643622509144f,
    0x4c6bf7fccf07e0f026436224191c0f, 0x4c31f7fedf07ecf02643622561114f,
    0x4c33f7fedf07e8f02643622471190f, 0x4c79f7fedf07e8f02643622469150f,
    0x4c21f7fccf07f6f076e3ea250310cf, 0x4c23f7fccf07f2f076e3ea2413188f,
    0x4c69f7fccf07f2f076e3ea240b148f, 0x4c31f7fedf07faf076e3ea2463118f,
    0x7b94ed93fffff37fffffff0062909f]
private def candidate27KernelGrouped5278Genus1Pruned2CA : ℕ :=
  0x540020310ffe06c4c8786d8806020
private def candidate27KernelGrouped5278Genus1Pruned2CB : ℕ :=
  0x4800e590cf07e0702643620000100f
private theorem candidate27KernelGrouped5278Genus1Pruned2Bounded :
    (candidate27KernelGrouped5278Genus1Factor13ClassesGroup 1).all
        (fun a ↦ decide (a < 2 ^ 119)) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped5278Genus1Pruned2CommonA :
    (candidate27KernelGrouped5278Genus1Factor13ClassesGroup 1).all
        (fun a ↦
          (candidate27KernelGrouped5278Genus1Pruned2CA &&& a) ==
            candidate27KernelGrouped5278Genus1Pruned2CA) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped5278Genus1Pruned2CommonB :
    (candidate27KernelGrouped5278Genus1Factor14ClassesGroup 2).all
        (fun b ↦
          (candidate27KernelGrouped5278Genus1Pruned2CB &&& b) ==
            candidate27KernelGrouped5278Genus1Pruned2CB) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped5278Genus1Pruned2FilterA :
    candidate27KernelGrouped5278Genus1Pruned2A =
      (candidate27KernelGrouped5278Genus1Factor13ClassesGroup 1).filter
        (fun a ↦
          (a &&& candidate27KernelGrouped5278Genus1Pruned2CB &&&
              candidate27KernelGrouped5278Genus1ColumnSet0Base) ==
            0) :=
  by decide +kernel
private theorem candidate27KernelGrouped5278Genus1Pruned2FilterB :
    candidate27KernelGrouped5278Genus1Pruned2B =
      (candidate27KernelGrouped5278Genus1Factor14ClassesGroup 2).filter
        (fun b ↦
          (candidate27KernelGrouped5278Genus1Pruned2CA &&& b &&&
              candidate27KernelGrouped5278Genus1ColumnSet0Base) ==
            0) :=
  by decide +kernel
private theorem candidate27KernelGrouped5278Genus1Pruned2Reduced :
    candidate27KernelGrouped5278Genus1Pruned2A.all
        (fun a ↦
          candidate27KernelGrouped5278Genus1Pruned2B.all
            (fun b ↦
              (a &&& b &&& candidate27KernelGrouped5278Genus1ColumnSet0Base != 0) ||
                decide
                  (groupedMissedColumns candidate27KernelGrouped5278Genus1ColumnSet0Cols
                      (a &&& b) <
                    1))) =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped5278Genus1Key2 :
    groupedCosetKeyValid 119 candidate27KernelGrouped5278Genus1Factor13ClassesGroup
        candidate27KernelGrouped5278Genus1Factor14ClassesGroup
        candidate27KernelGrouped5278Genus1Factor29ClassesGroup (1, 2, 0) =
      true :=
  groupedJointSet_of_pruned_columns (count := 119)
    candidate27KernelGrouped5278Genus1ColumnSet0Base 1
    candidate27KernelGrouped5278Genus1Pruned2CA
    candidate27KernelGrouped5278Genus1Pruned2CB
    candidate27KernelGrouped5278Genus1ColumnSet0Cols
    (candidate27KernelGrouped5278Genus1Factor13ClassesGroup 1)
    (candidate27KernelGrouped5278Genus1Factor14ClassesGroup 2)
    (candidate27KernelGrouped5278Genus1Factor29ClassesGroup 0)
    candidate27KernelGrouped5278Genus1Pruned2A candidate27KernelGrouped5278Genus1Pruned2B
    candidate27KernelGrouped5278Genus1ColumnSet0Common
    candidate27KernelGrouped5278Genus1ColumnSet0Enough
    candidate27KernelGrouped5278Genus1Pruned2Bounded
    candidate27KernelGrouped5278Genus1Pruned2CommonA
    candidate27KernelGrouped5278Genus1Pruned2CommonB
    candidate27KernelGrouped5278Genus1Pruned2FilterA
    candidate27KernelGrouped5278Genus1Pruned2FilterB
    candidate27KernelGrouped5278Genus1Pruned2Reduced

end Freely290
