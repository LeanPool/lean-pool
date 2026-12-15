/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped4930Genus1ColumnSet2

/-! # Candidate 27 kernel grouped 4930 genus 1 signature 1

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

private def candidate27KernelGrouped4930Genus1Pruned1A : List ℕ :=
  [0x1fff47ffff05b02100000084c104200020320898541005400340,
    0x1adcfb00dfffffe30808c684c104200020320898541005400340,
    0x12901200426bca8fbfb9ffe6c904a818b73608f8dc1925e16340,
    0x1290020042018019d26700bffffffd5df7f608f8dc1925e16340,
    0x1290020042018009922100a6c904aababf3fffffffffffffffc0]
private def candidate27KernelGrouped4930Genus1Pruned1B : List ℕ :=
  [0xe81dffe01fffc00000ffe0003ff80112000000fe4701cffc3f,
    0x26835ffe01fffc00000ffe0003ff80103000000fe4701cffc3f,
    0x2a82dffe01fffc00000ffe0003ff80111000000fe4701cffc3f,
    0x46895ffe01fffc00000ffe0003ff80106000000fe4701cffc3f,
    0x4a88dffe01fffc00000ffe0003ff80114000000fe4701cffc3f,
    0x628a5ffe01fffc00000ffe0003ff80105000000fe4701cffc3f,
    0x6815ffe01fffe00080ffe0003ff80102422200ff6701cffc3f,
    0xa80dffe01fffe00080ffe0003ff80110422200ff6701cffc3f,
    0x16815ffe05fffd04043ffe0003ff8010a000000fe4701cffc3f,
    0x1a80dffe05fffd04043ffe0003ff80118000000fe4701cffc3f,
    0x22825ffe01fffe00080ffe0003ff80101422200ff6701cffc3f,
    0x32825ffe05fffd04043ffe0003ff80109000000fe4701cffc3f,
    0x42885ffe01fffe00080ffe0003ff80104422200ff6701cffc3f,
    0x52885ffe05fffd04043ffe0003ff8010c000000fe4701cffc3f,
    0x106815ffe01fffc00008ffe0003ffc0102110860fe4701cffc3f,
    0x10a80dffe01fffc00008ffe0003ffc0110110860fe4701cffc3f,
    0x122825ffe01fffc00008ffe0003ffc0101110860fe4701cffc3f,
    0x142885ffe01fffc00008ffe0003ffc0104110860fe4701cffc3f,
    0x6815ffe91fffc00010fff2493ff80102000002fe4701cffc3f,
    0x6815fff01fffc08200ffe924bff80102000001fe4701cffc3f,
    0x6855ffe01fffc10400ffe0007ff80102088510fe4701cffc3f,
    0xa80dffe91fffc00010fff2493ff80110000002fe4701cffc3f,
    0xa80dfff01fffc08200ffe924bff80110000001fe4701cffc3f,
    0xa84dffe01fffc10400ffe0007ff80110088510fe4701cffc3f,
    0x22825ffe91fffc00010fff2493ff80101000002fe4701cffc3f,
    0x22825fff01fffc08200ffe924bff80101000001fe4701cffc3f,
    0x22865ffe01fffc10400ffe0007ff80101088510fe4701cffc3f,
    0x42885ffe91fffc00010fff2493ff80104000002fe4701cffc3f,
    0x42885fff01fffc08200ffe924bff80104000001fe4701cffc3f,
    0x428c5ffe01fffc10400ffe0007ff80104088510fe4701cffc3f,
    0x86815ffe03fffc81024ffe0003ffaab02000000fe4701cffc3f,
    0x8a80dffe03fffc81024ffe0003ffaab10000000fe4701cffc3f,
    0xa2825ffe03fffc81024ffe0003ffaab01000000fe4701cffc3f,
    0xc2885ffe03fffc81024ffe0003ffaab04000000fe4701cffc3f,
    0x6a15ffe49fffc40800ffe0003ff955e2000004fe4701cffc3f,
    0x7c17ffe01fffc00100ffe4923ff80102045088fe4701cffc3f,
    0xaa0dffe49fffc40800ffe0003ff955f0000004fe4701cffc3f,
    0xbc0fffe01fffc00100ffe4923ff80110045088fe4701cffc3f,
    0x12805ffe05ffff040c3ffe0003ff80108422200ff6701cffc3f,
    0x22a25ffe49fffc40800ffe0003ff955e1000004fe4701cffc3f,
    0x23c27ffe01fffc00100ffe4923ff80101045088fe4701cffc3f,
    0x42a85ffe49fffc40800ffe0003ff955e4000004fe4701cffc3f,
    0x43c87ffe01fffc00100ffe4923ff80104045088fe4701cffc3f,
    0x102805ffe01fffe00088ffe0003ffc0100532a60ff6701cffc3f,
    0x112805ffe05fffd0404bffe0003ffc0108110860fe4701cffc3f,
    0x2805ffe91fffe00090fff2493ff80100422202ff6701cffc3f,
    0x2805fff01fffe08280ffe924bff80100422201ff6701cffc3f,
    0x2845ffe01fffe10480ffe0007ff801004aa710ff6701cffc3f,
    0x12805ffe95fffd04053fff2493ff80108000002fe4701cffc3f,
    0x12805fff05fffd0c243ffe924bff80108000001fe4701cffc3f,
    0x12845ffe05fffd14443ffe0007ff80108088510fe4701cffc3f,
    0x102805ffe91fffc00018fff2493ffc0100110862fe4701cffc3f,
    0x102805fff01fffc08208ffe924bffc0100110861fe4701cffc3f,
    0x102845ffe01fffc10408ffe0007ffc0100198d70fe4701cffc3f,
    0x2805fff91fffc08210fffb6dbff80100000003fe4701cffc3f,
    0x2845ffe91fffc10410fff2497ff80100088512fe4701cffc3f,
    0x2845fff01fffc18600ffe924fff80100088511fe4701cffc3f,
    0x82805ffe03fffe810a4ffe0003ffaab00422200ff6701cffc3f,
    0x92805ffe07fffd85067ffe0003ffaab08000000fe4701cffc3f,
    0x182805ffe03fffc8102cffe0003ffeab00110860fe4701cffc3f,
    0x6915ffe21fffc22000ffe0003ff80102800000fedffffffc3f,
    0xa90dffe21fffc22000ffe0003ff80110800000fedffffffc3f,
    0x22925ffe21fffc22000ffe0003ff80101800000fedffffffc3f,
    0x42985ffe21fffc22000ffe0003ff80104800000fedffffffc3f,
    0x82805ffe93fffc81034fff2493ffaab00000002fe4701cffc3f,
    0x82805fff03fffc89224ffe924bffaab00000001fe4701cffc3f,
    0x82845ffe03fffc91424ffe0007ffaab00088510fe4701cffc3f,
    0x2a05ffe49fffe40880ffe0003ff955e0422204ff6701cffc3f,
    0x3c07ffe01fffe00180ffe4923ff80100467288ff6701cffc3f,
    0x12a05ffe4dfffd44843ffe0003ff955e8000004fe4701cffc3f,
    0x13c07ffe05fffd04143ffe4923ff80108045088fe4701cffc3f,
    0x102a05ffe49fffc40808ffe0003ffd55e0110864fe4701cffc3f,
    0x103c07ffe01fffc00108ffe4923ffc01001558e8fe4701cffc3f,
    0x2a05ffed9fffc40810fff2493ff955e0000006fe4701cffc3f,
    0x2a05fff49fffc48a00ffe924bff955e0000005fe4701cffc3f,
    0x2a45ffe49fffc50c00ffe0007ff955e0088514fe4701cffc3f,
    0x3c07ffe91fffc00110fff6db3ff8010004508afe4701cffc3f,
    0x3c07fff01fffc08300ffedb6bff80100045089fe4701cffc3f,
    0x3c47ffe01fffc10500ffe4927ff801000cd598fe4701cffc3f,
    0x82a05ffe4bfffcc1824ffe0003ffbffe0000004fe4701cffc3f,
    0x83c07ffe03fffc81124ffe4923ffaab00045088fe4701cffc3f,
    0x2905ffe21fffe22080ffe0003ff80100c22200fffffffffc3f,
    0x12905ffe25fffd26043ffe0003ff80108800000fedffffffc3f,
    0x102905ffe21fffc22008ffe0003ffc0100910860fedffffffc3f,
    0x2905ffeb1fffc22010fff2493ff80100800002fedffffffc3f,
    0x2905fff21fffc2a200ffe924bff80100800001fedffffffc3f,
    0x2945ffe21fffc32400ffe0007ff80100888510fedffffffc3f,
    0x3e07ffe49fffc40900ffe4923ff955e004508cfe4701cffc3f,
    0x82905ffe23fffca3024ffe0003ffaab00800000fedffffffc3f,
    0x2b05ffe69fffc62800ffe0003ff955e0800004fedffffffc3f,
    0x3d07ffe21fffc22100ffe4923ff80100845088fedffffffc3f]
private def candidate27KernelGrouped4930Genus1Pruned1CA : ℕ :=
  0x129002004201800100000084c104200020320898541005400340
private def candidate27KernelGrouped4930Genus1Pruned1CB : ℕ :=
  0x2805ffe01fffc00000ffe0003ff80100000000fe4701cffc3f
private theorem candidate27KernelGrouped4930Genus1Pruned1Bounded :
    (candidate27KernelGrouped4930Genus1Factor10ClassesGroup 0).all
        (fun a ↦ decide (a < 2 ^ 205)) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4930Genus1Pruned1CommonA :
    (candidate27KernelGrouped4930Genus1Factor10ClassesGroup 0).all
        (fun a ↦
          (candidate27KernelGrouped4930Genus1Pruned1CA &&& a) ==
            candidate27KernelGrouped4930Genus1Pruned1CA) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4930Genus1Pruned1CommonB :
    (candidate27KernelGrouped4930Genus1Factor17ClassesGroup 2).all
        (fun b ↦
          (candidate27KernelGrouped4930Genus1Pruned1CB &&& b) ==
            candidate27KernelGrouped4930Genus1Pruned1CB) =
      true :=
  by decide +kernel
private theorem candidate27KernelGrouped4930Genus1Pruned1FilterA :
    candidate27KernelGrouped4930Genus1Pruned1A =
      (candidate27KernelGrouped4930Genus1Factor10ClassesGroup 0).filter
        (fun a ↦
          (a &&& candidate27KernelGrouped4930Genus1Pruned1CB &&&
              candidate27KernelGrouped4930Genus1ColumnSet2Base) ==
            0) :=
  by decide +kernel
private theorem candidate27KernelGrouped4930Genus1Pruned1FilterB :
    candidate27KernelGrouped4930Genus1Pruned1B =
      (candidate27KernelGrouped4930Genus1Factor17ClassesGroup 2).filter
        (fun b ↦
          (candidate27KernelGrouped4930Genus1Pruned1CA &&& b &&&
              candidate27KernelGrouped4930Genus1ColumnSet2Base) ==
            0) :=
  by decide +kernel
private theorem candidate27KernelGrouped4930Genus1Pruned1Reduced :
    candidate27KernelGrouped4930Genus1Pruned1A.all
        (fun a ↦
          candidate27KernelGrouped4930Genus1Pruned1B.all
            (fun b ↦
              (a &&& b &&& candidate27KernelGrouped4930Genus1ColumnSet2Base != 0) ||
                decide
                  (groupedMissedColumns candidate27KernelGrouped4930Genus1ColumnSet2Cols
                      (a &&& b) <
                    2))) =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped4930Genus1Key1 :
    groupedCosetKeyValid 205 candidate27KernelGrouped4930Genus1Factor10ClassesGroup
        candidate27KernelGrouped4930Genus1Factor17ClassesGroup
        candidate27KernelGrouped4930Genus1Factor29ClassesGroup (0, 2, 2) =
      true :=
  groupedJointSet_of_pruned_columns (count := 205)
    candidate27KernelGrouped4930Genus1ColumnSet2Base 2
    candidate27KernelGrouped4930Genus1Pruned1CA
    candidate27KernelGrouped4930Genus1Pruned1CB
    candidate27KernelGrouped4930Genus1ColumnSet2Cols
    (candidate27KernelGrouped4930Genus1Factor10ClassesGroup 0)
    (candidate27KernelGrouped4930Genus1Factor17ClassesGroup 2)
    (candidate27KernelGrouped4930Genus1Factor29ClassesGroup 2)
    candidate27KernelGrouped4930Genus1Pruned1A candidate27KernelGrouped4930Genus1Pruned1B
    candidate27KernelGrouped4930Genus1ColumnSet2Common
    candidate27KernelGrouped4930Genus1ColumnSet2Enough
    candidate27KernelGrouped4930Genus1Pruned1Bounded
    candidate27KernelGrouped4930Genus1Pruned1CommonA
    candidate27KernelGrouped4930Genus1Pruned1CommonB
    candidate27KernelGrouped4930Genus1Pruned1FilterA
    candidate27KernelGrouped4930Genus1Pruned1FilterB
    candidate27KernelGrouped4930Genus1Pruned1Reduced

end Freely290
