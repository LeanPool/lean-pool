/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped3542Genus1ColumnSet0

/-! # Candidate 27 kernel grouped 3542 genus 1 signature 2

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

private def candidate27KernelGrouped3542Genus1Pruned2A : List ℕ :=
  [0x2b6420603fbfff11531840c0180f55554ac8, 0x579820603fbfff11531840c0180f55554ac8,
    0x30138e07fbfff19531c40c0180f55554ac8, 0x7ffc00403fbfff00531840c0180f55554ac8,
    0x300227d3fbfff75531840c0180f55554ac8, 0x2b6518c07fbfff08531c40c0180f55554ac8,
    0x30020603fbfff117ffbc0c0180f55554ac8, 0x300e562bfffff93531840c0180f55554ac8,
    0x2b64025d3fbfff64531840c0180f55554ac8, 0x579918c07fbfff08531c40c0180f55554ac8,
    0x2b6400403fbfff007ffbc0c0180f55554ac8, 0x2b64c542bfffff82531840c0180f55554ac8,
    0x5798025d3fbfff64531840c0180f55554ac8, 0x3011add7fbfff6c531c40c0180f55554ac8,
    0x579800403fbfff007ffbc0c0180f55554ac8, 0x5798c542bfffff82531840c0180f55554ac8,
    0x30118c07fbfff087fffc0c0180f55554ac8, 0x301ddc2ffffff8a531c40c0180f55554ac8,
    0x300025d3fbfff647ffbc0c0180f55554ac8, 0x300c75fbfffffe6531840c0180f55554ac8,
    0x300c542bfffff827ffbc0c0180f55554ac8, 0x30020603fbfff11531840c0180fffffffff,
    0x2b6400403fbfff00531840c0180fffffffff, 0x579800403fbfff00531840c0180fffffffff,
    0x30020603fbfff1153185fffffff55554ac8, 0x30118c07fbfff08531c40c0180fffffffff,
    0x300025d3fbfff64531840c0180fffffffff, 0x2b6400403fbfff0053185fffffff55554ac8,
    0x30000403fbfff007ffbc0c0180fffffffff, 0x300c542bfffff82531840c0180fffffffff,
    0x579800403fbfff0053185fffffff55554ac8, 0x30118c07fbfff08531c5fffffff55554ac8,
    0x300025d3fbfff6453185fffffff55554ac8, 0x30000403fbfff007ffbdfffffff55554ac8,
    0x300c542bfffff8253185fffffff55554ac8, 0x30000403fbfff0053185fffffffffffffff]
private def candidate27KernelGrouped3542Genus1Pruned2B : List ℕ :=
  [0x4437607a265ce31c86d1200808d01afb5f44, 0x6c0f2078244ce3b8bd69200808901d7cbea4,
    0x10c39d90d9e33f418040bfffff8018001803, 0x57072a7da44cff1b8445a069489018781e05,
    0x283b607a2250a3acbff8200808d01fffffe0, 0x13336a7fa250bf0f86d4a06948d01afb5f41,
    0x3b0b2a7da040bfabbd6ca06948901d7cbea1]
private def candidate27KernelGrouped3542Genus1Pruned2CA : ℕ :=
  0x30000403fbfff00531840c0180f55554ac8
private def candidate27KernelGrouped3542Genus1Pruned2CB : ℕ :=
  0x300100040230080402008088018001800
private theorem candidate27KernelGrouped3542Genus1Pruned2Bounded :
    (candidate27KernelGrouped3542Genus1Factor11ClassesGroup 2).all
        (fun a ↦ decide (a < 2 ^ 143)) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped3542Genus1Pruned2CommonA :
    (candidate27KernelGrouped3542Genus1Factor11ClassesGroup 2).all
        (fun a ↦
          (candidate27KernelGrouped3542Genus1Pruned2CA &&& a) ==
            candidate27KernelGrouped3542Genus1Pruned2CA) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped3542Genus1Pruned2CommonB :
    (candidate27KernelGrouped3542Genus1Factor14ClassesGroup 1).all
        (fun b ↦
          (candidate27KernelGrouped3542Genus1Pruned2CB &&& b) ==
            candidate27KernelGrouped3542Genus1Pruned2CB) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped3542Genus1Pruned2FilterA :
    candidate27KernelGrouped3542Genus1Pruned2A =
      (candidate27KernelGrouped3542Genus1Factor11ClassesGroup 2).filter
        (fun a ↦
          (a &&& candidate27KernelGrouped3542Genus1Pruned2CB &&&
              candidate27KernelGrouped3542Genus1ColumnSet0Base) ==
            0) :=
  by decide +kernel
private theorem candidate27KernelGrouped3542Genus1Pruned2FilterB :
    candidate27KernelGrouped3542Genus1Pruned2B =
      (candidate27KernelGrouped3542Genus1Factor14ClassesGroup 1).filter
        (fun b ↦
          (candidate27KernelGrouped3542Genus1Pruned2CA &&& b &&&
              candidate27KernelGrouped3542Genus1ColumnSet0Base) ==
            0) :=
  by decide +kernel
private theorem candidate27KernelGrouped3542Genus1Pruned2Reduced :
    candidate27KernelGrouped3542Genus1Pruned2A.all
        (fun a ↦
          candidate27KernelGrouped3542Genus1Pruned2B.all
            (fun b ↦
              (a &&& b &&& candidate27KernelGrouped3542Genus1ColumnSet0Base != 0) ||
                decide
                  (groupedMissedColumns candidate27KernelGrouped3542Genus1ColumnSet0Cols
                      (a &&& b) <
                    1))) =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped3542Genus1Key2 :
    groupedCosetKeyValid 143 candidate27KernelGrouped3542Genus1Factor11ClassesGroup
        candidate27KernelGrouped3542Genus1Factor14ClassesGroup
        candidate27KernelGrouped3542Genus1Factor23ClassesGroup (2, 1, 0) =
      true :=
  groupedJointSet_of_pruned_columns (count := 143)
    candidate27KernelGrouped3542Genus1ColumnSet0Base 1
    candidate27KernelGrouped3542Genus1Pruned2CA
    candidate27KernelGrouped3542Genus1Pruned2CB
    candidate27KernelGrouped3542Genus1ColumnSet0Cols
    (candidate27KernelGrouped3542Genus1Factor11ClassesGroup 2)
    (candidate27KernelGrouped3542Genus1Factor14ClassesGroup 1)
    (candidate27KernelGrouped3542Genus1Factor23ClassesGroup 0)
    candidate27KernelGrouped3542Genus1Pruned2A candidate27KernelGrouped3542Genus1Pruned2B
    candidate27KernelGrouped3542Genus1ColumnSet0Common
    candidate27KernelGrouped3542Genus1ColumnSet0Enough
    candidate27KernelGrouped3542Genus1Pruned2Bounded
    candidate27KernelGrouped3542Genus1Pruned2CommonA
    candidate27KernelGrouped3542Genus1Pruned2CommonB
    candidate27KernelGrouped3542Genus1Pruned2FilterA
    candidate27KernelGrouped3542Genus1Pruned2FilterB
    candidate27KernelGrouped3542Genus1Pruned2Reduced

end Freely290
