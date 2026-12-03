/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27KernelGrouped17794Genus1ColumnSet1

/-! # Candidate 27 kernel grouped 17794 genus 1 signature 5

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

private def candidate27KernelGrouped17794Genus1Pruned5A : List ℕ :=
  [freelyPackedNat%[
      0x1fffffffffffdffff,
      0xfffffffffe018004302180104a00fe0000001400480018e00200000002944c80
    ],
    freelyPackedNat%[
        0x2430001703010082,
        0x00002000607fbc7853efffc034fbc87fbff63ffff81fffff1e16fc8de7bcde9f
      ],
    freelyPackedNat%[
        0x2430001703012082,
        0x08802003e1ffffffffffffffffffce6dbff63e00481018ff1e16fc8de7bcde9f
      ],
    freelyPackedNat%[
        0x2430001703012082,
        0x08802003e1bbffffffbdc03fcb04ce7fbff63ffff81fffff1e16fc8de7bcde9f
      ],
    freelyPackedNat%[
        0x2430001703010082,
        0x00002000607fbc7853efffc034fbc9edfffffe004ff018ffffffffffffffffff
      ],
    freelyPackedNat%[
        0x2430001703010082,
        0x00002000603bbc7853adc0000000c9ffffffffffffffffffffffffffffffffff
      ],
    freelyPackedNat%[
        0x2430001703012082,
        0x08802003e1bbffffffbdc03fcb04cfedfffffe004ff018ffffffffffffffffff
      ]]
private def candidate27KernelGrouped17794Genus1Pruned5B : List ℕ :=
  [freelyPackedNat%[
      0xfe0001ffff00120000,
      0x7ffffe000000000000023fc7cb00d000000001fff800000000003ffffffffc02
    ],
    freelyPackedNat%[
        0xfe0001ffff00220000,
        0x7ffffe020000000000023fc7cb00c000000001fff800000800003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff08020000,
        0x7ffffe010000000000023fc7cb00c000000001fff800000200003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff80820000,
        0x7ffffe000000000000023fc7cb00c000000001fff810000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000400000000023fc7cb05c000000001fff880400000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00420000,
        0x7ffffe000000000000023fc7cb02c200000001fff800800000003ffffffffd00
      ],
    freelyPackedNat%[
        0xfe0001ffff20029230,
        0xfffffe000000000000023fc7cb00c000000001fff800000000003ffffffffc04
      ],
    freelyPackedNat%[
        0xfe0001ffff40026485,
        0x7ffffe000000000000023fc7cb00c000000001fff800000000003ffffffffc08
      ],
    freelyPackedNat%[
        0xfea465ffff00020000,
        0x7ffffe001000000000023fc7cb00c000000001fff800001000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe000208081100923fc7cb08c000000001fff820010000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe1000210200480a3fc7cb10c000000001fffc00040000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00060000,
        0x7ffffe000000000000023fd7cf00c100124481fff800020000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff000a0000,
        0x7ffffe000000000000023fc7cb20c400000001fff801000026433ffffffffc00
      ],
    freelyPackedNat%[
        0xfe4891ffff0003094a,
        0x7ffffe000000000000023fc7cb00c000000001fff800000000003ffffffffc01
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe200040002000023fcfcb00c031082055fff800000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe400004200404227fc7cb00c00a010201fff900000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff04020000,
        0x7ffffe008000000000023fe7db00c084c0110bfff800000000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe080100410010023fc7cb40c000000001fff80400009118bffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff10020000,
        0x7ffffe800002100a0147bfc7cb00c000000001fff840200000003ffffffffc00
      ],
    freelyPackedNat%[
        0xfe0001ffff00020000,
        0x7ffffe0400800480a0023fc7cb80c000000001fff802000048a47ffffffffc00
      ],
    freelyPackedNat%[
        0xff130bffff00020000,
        0x7fffff000010804002023fc7eb00c040248821fff808000000003ffffffffc00
      ]]
private def candidate27KernelGrouped17794Genus1Pruned5CA : ℕ :=
  freelyPackedNat%[
      0x2430001703010082,
      0x0000200060018000102180000000c80000001400480018e00200000002944c80
    ]
private def candidate27KernelGrouped17794Genus1Pruned5CB : ℕ :=
  freelyPackedNat%[
      0xfe0001ffff00020000,
      0x7ffffe000000000000023fc7cb00c000000001fff800000000003ffffffffc00
    ]
private theorem candidate27KernelGrouped17794Genus1Pruned5Bounded :
    (candidate27KernelGrouped17794Genus1Factor14ClassesGroup 2).all
        (fun a ↦ decide (a < 2 ^ 328)) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1Pruned5CommonA :
    (candidate27KernelGrouped17794Genus1Factor14ClassesGroup 2).all
        (fun a ↦
          (candidate27KernelGrouped17794Genus1Pruned5CA &&& a) ==
            candidate27KernelGrouped17794Genus1Pruned5CA) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1Pruned5CommonB :
    (candidate27KernelGrouped17794Genus1Factor31ClassesGroup 0).all
        (fun b ↦
          (candidate27KernelGrouped17794Genus1Pruned5CB &&& b) ==
            candidate27KernelGrouped17794Genus1Pruned5CB) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1Pruned5FilterA :
    candidate27KernelGrouped17794Genus1Pruned5A =
      (candidate27KernelGrouped17794Genus1Factor14ClassesGroup 2).filter
        (fun a ↦
          (a &&& candidate27KernelGrouped17794Genus1Pruned5CB &&&
              candidate27KernelGrouped17794Genus1ColumnSet1Base) ==
            0) :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1Pruned5FilterB :
    candidate27KernelGrouped17794Genus1Pruned5B =
      (candidate27KernelGrouped17794Genus1Factor31ClassesGroup 0).filter
        (fun b ↦
          (candidate27KernelGrouped17794Genus1Pruned5CA &&& b &&&
              candidate27KernelGrouped17794Genus1ColumnSet1Base) ==
            0) :=
  by decide +kernel
private theorem candidate27KernelGrouped17794Genus1Pruned5Reduced :
    candidate27KernelGrouped17794Genus1Pruned5A.all
        (fun a ↦
          candidate27KernelGrouped17794Genus1Pruned5B.all
            (fun b ↦
              (a &&& b &&& candidate27KernelGrouped17794Genus1ColumnSet1Base != 0) ||
                decide
                  (groupedMissedColumns candidate27KernelGrouped17794Genus1ColumnSet1Cols
                      (a &&& b) <
                    2))) =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped17794Genus1Key5 :
    groupedCosetKeyValid 328 candidate27KernelGrouped17794Genus1Factor14ClassesGroup
        candidate27KernelGrouped17794Genus1Factor31ClassesGroup
        candidate27KernelGrouped17794Genus1Factor41ClassesGroup (2, 0, 1) =
      true :=
  groupedJointSet_of_pruned_columns (count := 328)
    candidate27KernelGrouped17794Genus1ColumnSet1Base 2
    candidate27KernelGrouped17794Genus1Pruned5CA
    candidate27KernelGrouped17794Genus1Pruned5CB
    candidate27KernelGrouped17794Genus1ColumnSet1Cols
    (candidate27KernelGrouped17794Genus1Factor14ClassesGroup 2)
    (candidate27KernelGrouped17794Genus1Factor31ClassesGroup 0)
    (candidate27KernelGrouped17794Genus1Factor41ClassesGroup 1)
    candidate27KernelGrouped17794Genus1Pruned5A
    candidate27KernelGrouped17794Genus1Pruned5B
    candidate27KernelGrouped17794Genus1ColumnSet1Common
    candidate27KernelGrouped17794Genus1ColumnSet1Enough
    candidate27KernelGrouped17794Genus1Pruned5Bounded
    candidate27KernelGrouped17794Genus1Pruned5CommonA
    candidate27KernelGrouped17794Genus1Pruned5CommonB
    candidate27KernelGrouped17794Genus1Pruned5FilterA
    candidate27KernelGrouped17794Genus1Pruned5FilterB
    candidate27KernelGrouped17794Genus1Pruned5Reduced

end Freely290
