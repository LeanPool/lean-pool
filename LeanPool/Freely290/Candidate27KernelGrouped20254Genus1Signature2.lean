/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27KernelGrouped20254Genus1ColumnSet1

/-! # Candidate 27 kernel grouped 20254 genus 1 signature 2

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

private def candidate27KernelGrouped20254Genus1Pruned2A : List ℕ :=
  [freelyPackedNat%[
      0x24040701a03fffff04cb0085ffff000002ca334a1,
      0x4601077fa08fd6a0c0000a3278480de8efa3defc9e9496ac62670577bd7ec6fb
    ],
    freelyPackedNat%[
        0xe0203a23fffff04c30005ffff00004adb73412,
        0x1601077fa08fd6a0c0000a3278480de8efa3defc9e9496ac62670577bd7ec6fb
      ],
    freelyPackedNat%[
        0x18040a41b07fffff04c30005ffff000126cab344c,
        0x2601077fa08fd6a0c0000a3278480de8efa3defc9e9496ac62670577bd7ec6fb
      ],
    freelyPackedNat%[
        0x240221a03fffff04c30005ffff000002ca33400,
        0x068b4fffe2ffd6a0c2000a32784c8de8efa3defc9e9496ac62670577bd7ec6fb
      ],
    freelyPackedNat%[
        0x1080000000041201a03fffff04c30005ffff000293ee3ff00,
        0x8e01077fa08fd6a0c0000a3278480de8efa3defc9e9496ac62670577bd7ec6fb
      ],
    freelyPackedNat%[
        0x40201a03fffff04c30005ffff000002ca33400,
        0x0601077fa08fd6a0c0000a3278480fffffffffffffd496ac62670577bd7ec6fb
      ],
    freelyPackedNat%[
        0x40201a03fffff84c30005ffff000002ca33400,
        0x0761077fa18fffffe9400a3278480de8efa3defc9e9496ac62670577bd7ec6fb
      ],
    freelyPackedNat%[
        0x48201a03fffff04c30005ffff000002ca33400,
        0x0601077fa08fd6a0c0000a3278480de8efa3defc9ebfffffff670577bd7ec6fb
      ],
    freelyPackedNat%[
        0x43174fa00040201a03fffff04c30005ffff192002ca33400,
        0x0601077fa08fd6a0c0000a3278480de8efa3defc9e9496ac62670577bd7ec6fb
      ],
    freelyPackedNat%[
        0x40542219a83fffff04c30005ffff000002ca33400,
        0x0615b77fbc8fd6a0d4b00a3278480de8efa3defc9e9496ac62670577bd7ec6fb
      ],
    freelyPackedNat%[
        0x44201a03fffff04c30005ffff000002ca33400,
        0x0601077fa08fd6a0c0000a3278480de8efa3defc9e9496ac62ffffffffffffff
      ],
    freelyPackedNat%[
        0xe0a0480040201a03fffff06c36b4fffffc64002ca33400,
        0x0601077fa08fd6a0c0000a3278480de8efa3defc9e9496ac62670577bd7ec6fb
      ],
    freelyPackedNat%[
        0x2240810102050205e1bfffff05f79435ffff209002ca33400,
        0x0601077fa08fd6a0c0000a3278480de8efa3defc9e9496ac62670577bd7ec6fb
      ],
    freelyPackedNat%[
        0x900000001840281a43fffff04c30005ffff000002ca33400,
        0x0601077fa08fd6a0c00ffffffffb7de8efa3defc9e9496ac62670577bd7ec6fb
      ]]
private def candidate27KernelGrouped20254Genus1Pruned2B : List ℕ :=
  [freelyPackedNat%[
      0x3060b4a0012a303e8a315caff8209022e318c07e436518706,
      0xe00fcaa04a9714a0c264d08d053827c9dfdabd4f000000000100000000000004
    ],
    freelyPackedNat%[
        0x3060b4a0012e103e0a21140f79329430e318cc4cd32718714,
        0xc08e4aa46a7700a0cc60959f777827c9dddab54b400000000100000000000004
      ],
    freelyPackedNat%[
        0x3a07c39731e08cad1404325f7a0108880cbff00c008890428,
        0x1d10211a000febffc18b0260809890000000000020096153c4962e4fadf56800
      ],
    freelyPackedNat%[
        0x302094a0012c303c881058aff93294320018cc3ed16718716,
        0x608fc8842af714a0ce04d59f777807c9dfdabd4e400000000100000000000004
      ],
    freelyPackedNat%[
        0x380dc09315604d2d3416502f7a4909c91058f03c008890420,
        0x3d31211b000fffffc21b00408098d00000000000200861538cb62e4fbdf54800
      ],
    freelyPackedNat%[
        0x3d05c09353600e2d5484910f7a01088c0018f20c0088904e0,
        0x1d10211a000febffc00b28408898900000000000203effffa4962e4fadf55800
      ],
    freelyPackedNat%[
        0x3a0fc39735e0c5ac3412727f784809c11cffc03c000090408,
        0x3831200100073dffc39b02608098c0000000000020096153c8b62e4fbdf56000
      ],
    freelyPackedNat%[
        0x30f0b4e8813b103e0b29140f78249020e318c04c4b355ff04,
        0xc20e5aa0de1700a0e060908d053d27fffdfff7fb000000000100000000000004
      ],
    freelyPackedNat%[
        0x3f07c39773e086ac5480b35f780008840cbfc20c0000904c8,
        0x18102000000729ffc18b2a608898800000000000203fffffe0962e4fadf57000
      ],
    freelyPackedNat%[
        0x3d0dc0935760472c7492d12f784809c51058c23c0000904c0,
        0x3831200100073dffc21b28408898c00000000000203effffa8b62e4fbdf55000
      ],
    freelyPackedNat%[
        0x30b094e88139303c891858aff82490220018c03e49755ff06,
        0x620fd8809e9714a0e204d08d053d07fffffffffe000000000100000000000004
      ],
    freelyPackedNat%[
        0x3805c89319600c6d1444100f7e816a880018f18d2488b0421,
        0x1d50255a010febffd00b0040809a9000000000002008615394dfffffefffc800
      ],
    freelyPackedNat%[
        0x30b094e8813d103c0908100f793694300018cc0cd9375ff14,
        0x428e5884be7700a0ec00959f777d07fffdfff7fa400000000100000000000004
      ],
    freelyPackedNat%[
        0x3a07cb9739e084ec1440325f7c806a800cbfc18d2400b0409,
        0x18502440010729ffd18b0260809a80000000000020096153d0dfffffefffe000
      ],
    freelyPackedNat%[
        0x380dc8931d60456c3452502f7cc86bc11058c1bd2400b0401,
        0x3871244101073dffd21b0040809ac000000000002008615398ffffffffffc000
      ],
    freelyPackedNat%[
        0x3d05c8935b60066c54c0910f7c806a840018c38d2400b04c1,
        0x18502440010729ffd00b2840889a800000000000203effffb0dfffffefffd000
      ]]
private def candidate27KernelGrouped20254Genus1Pruned2CA : ℕ :=
  freelyPackedNat%[
      0x40201a03fffff04c30005ffff000002ca33400,
      0x0601077fa08fd6a0c0000a3278480de8efa3defc9e9496ac62670577bd7ec6fb
    ]
private def candidate27KernelGrouped20254Genus1Pruned2CB : ℕ :=
  freelyPackedNat%[
      0x300080800120002c0000100f780000000018c00c000010400,
      0x00000000000700a0c00000000018000000000000000000000000000000000000
    ]
private theorem candidate27KernelGrouped20254Genus1Pruned2Bounded :
    (candidate27KernelGrouped20254Genus1Factor19ClassesGroup 0).all
        (fun a ↦ decide (a < 2 ^ 450)) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1Pruned2CommonA :
    (candidate27KernelGrouped20254Genus1Factor19ClassesGroup 0).all
        (fun a ↦
          (candidate27KernelGrouped20254Genus1Pruned2CA &&& a) ==
            candidate27KernelGrouped20254Genus1Pruned2CA) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1Pruned2CommonB :
    (candidate27KernelGrouped20254Genus1Factor26ClassesGroup 2).all
        (fun b ↦
          (candidate27KernelGrouped20254Genus1Pruned2CB &&& b) ==
            candidate27KernelGrouped20254Genus1Pruned2CB) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1Pruned2FilterA :
    candidate27KernelGrouped20254Genus1Pruned2A =
      (candidate27KernelGrouped20254Genus1Factor19ClassesGroup 0).filter
        (fun a ↦
          (a &&& candidate27KernelGrouped20254Genus1Pruned2CB &&&
              candidate27KernelGrouped20254Genus1ColumnSet1Base) ==
            0) :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1Pruned2FilterB :
    candidate27KernelGrouped20254Genus1Pruned2B =
      (candidate27KernelGrouped20254Genus1Factor26ClassesGroup 2).filter
        (fun b ↦
          (candidate27KernelGrouped20254Genus1Pruned2CA &&& b &&&
              candidate27KernelGrouped20254Genus1ColumnSet1Base) ==
            0) :=
  by decide +kernel
private theorem candidate27KernelGrouped20254Genus1Pruned2Reduced :
    candidate27KernelGrouped20254Genus1Pruned2A.all
        (fun a ↦
          candidate27KernelGrouped20254Genus1Pruned2B.all
            (fun b ↦
              (a &&& b &&& candidate27KernelGrouped20254Genus1ColumnSet1Base != 0) ||
                decide
                  (groupedMissedColumns candidate27KernelGrouped20254Genus1ColumnSet1Cols
                      (a &&& b) <
                    2))) =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped20254Genus1Key2 :
    groupedCosetKeyValid 450 candidate27KernelGrouped20254Genus1Factor19ClassesGroup
        candidate27KernelGrouped20254Genus1Factor26ClassesGroup
        candidate27KernelGrouped20254Genus1Factor41ClassesGroup (0, 2, 1) =
      true :=
  groupedJointSet_of_pruned_columns (count := 450)
    candidate27KernelGrouped20254Genus1ColumnSet1Base 2
    candidate27KernelGrouped20254Genus1Pruned2CA
    candidate27KernelGrouped20254Genus1Pruned2CB
    candidate27KernelGrouped20254Genus1ColumnSet1Cols
    (candidate27KernelGrouped20254Genus1Factor19ClassesGroup 0)
    (candidate27KernelGrouped20254Genus1Factor26ClassesGroup 2)
    (candidate27KernelGrouped20254Genus1Factor41ClassesGroup 1)
    candidate27KernelGrouped20254Genus1Pruned2A
    candidate27KernelGrouped20254Genus1Pruned2B
    candidate27KernelGrouped20254Genus1ColumnSet1Common
    candidate27KernelGrouped20254Genus1ColumnSet1Enough
    candidate27KernelGrouped20254Genus1Pruned2Bounded
    candidate27KernelGrouped20254Genus1Pruned2CommonA
    candidate27KernelGrouped20254Genus1Pruned2CommonB
    candidate27KernelGrouped20254Genus1Pruned2FilterA
    candidate27KernelGrouped20254Genus1Pruned2FilterB
    candidate27KernelGrouped20254Genus1Pruned2Reduced

end Freely290
