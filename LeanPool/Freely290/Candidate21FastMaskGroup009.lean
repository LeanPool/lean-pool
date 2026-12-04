/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.BalancedFiniteBool
public import LeanPool.Freely290.Candidate21FullUpgradeTargets
public import LeanPool.Freely290.DetFortySixNaturalCases
public import LeanPool.Freely290.DetFortySixShiftWord7FastMultiple
public import LeanPool.Freely290.DetFortySixShiftWord7FastUnit
public import LeanPool.Freely290.PeriodicShiftMaskInitial

/-! # Candidate 21 fast mask group 009

Finite checks and representation data for escalation candidate 21.
-/


@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 21 grouped fast mask 185 computation. -/
def candidate21GroupedFastMask185Matrix : ShiftQuaternary :=
  ![![1, 0, -2, -6], ![0, 2, -3, -7], ![0, 0, 5, 11], ![0, 0, 0, 23]]

/-- The packed integer data used for candidate 21 grouped fast mask 185 embedding. -/
def candidate21GroupedFastMask185Embedding : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 70], ![0, 1, 1, 41], ![0, 0, 1, 1], ![0, 0, 0, 23]]

theorem candidate21GroupedFastMask185Embedding_checked :
    matrixSubformCheck candidate21GroupedFastMask185Matrix
        (scaledTernaryPlusMatrix oneTwoThreeCrossTwentyThreeMatrix 1 4163)
        candidate21GroupedFastMask185Embedding =
      true :=
  by decide +kernel

/-- The packed integer data used for candidate 21 grouped fast mask 185 local. -/
abbrev candidate21GroupedFastMask185Local :=
  detFortySixShiftWord7

/-- The packed integer data used for candidate 21 grouped fast mask 185 unit guard. -/
def candidate21GroupedFastMask185UnitGuard (r : Fin 84) : Bool :=
  decide (r.val % 4 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 185 unit masks. -/
def candidate21GroupedFastMask185UnitMasks : List ShiftMaskRow :=
  [⟨0, 0xeea6eeeeaeeeeee6ee6ea⟩, ⟨1, 0x4800004000000800804⟩]
private def candidate21GroupedFastMask185UnitShiftCost (w : ℕ) :=
  4163 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 185 unit. -/
def candidate21GroupedFastMask185UnitRows (r : Fin 84) :=
  ShiftMaskRow.select candidate21GroupedFastMask185UnitMasks r.val
private theorem candidate21GroupedFastMask185UnitCover :
    detFortySixShiftWord7FastUnitRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask185UnitMasks =
      detFortySixShiftWord7FastUnitRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask185UnitGood (r : Fin 84)
    (hr : candidate21GroupedFastMask185UnitGuard r = true) :
    candidate21GroupedFastMask185Local.localGood
        ((r.val : ℤ) - (4163 : ℤ) * (candidate21GroupedFastMask185UnitRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 84) (by decide) detFortySixShiftWord7.localGood
      (detFortySixShiftWord7.localGood_mod (P := 84) (by decide) (by decide))
      detFortySixShiftWord7FastUnitValues candidate21GroupedFastMask185UnitShiftCost
      candidate21GroupedFastMask185UnitMasks candidate21GroupedFastMask185UnitCover
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask185UnitShiftCost,
    candidate21GroupedFastMask185UnitRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 185 unit. -/
def candidate21GroupedFastMask185Unit :
    NaturalShiftCase candidate21GroupedFastMask185Matrix oneTwoThreeCrossTwentyThreeMatrix
      1 4163 84
    where
  period_pos := by decide
  change := candidate21GroupedFastMask185Embedding
  change_checked := candidate21GroupedFastMask185Embedding_checked
  rows := candidate21GroupedFastMask185UnitRows
  guard := candidate21GroupedFastMask185UnitGuard
  allowed := fun k ↦ k % 23 ≠ 0
  good := candidate21GroupedFastMask185Local.localGood
  good_mod :=
    candidate21GroupedFastMask185Local.localGood_mod (P := 84) (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [one_mul, oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask185Local.represents_unit_of_multiple_shift (c := 4163)
        (w := w) (by decide) h hg
  rows_checked := candidate21GroupedFastMask185UnitGood

/-- The packed integer data used for candidate 21 grouped fast mask 185 multiple guard. -/
def candidate21GroupedFastMask185MultipleGuard (r : Fin 1932) : Bool :=
  decide (r.val % 4 ≠ 0 ∧ r.val % 23 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 185 multiple masks. -/
def candidate21GroupedFastMask185MultipleMasks : List ShiftMaskRow :=
  [⟨0,
      freelyPackedNat%[0xa66ac04c868288ae04204e0a66ac00cc68,
        0x088ae04224e0a26a804cc48288ac04224e0a62ac04c868288ae04220e0a64ac0,
        0x0cc68088ae04224a08668804cc48288ae04224c0a42ac04cc68288ae00204e0a,
        0x66ac04cc68288aa04224a0a668c04cc68288ac04024e0a46ac04c868288ae002,
        0x24e0a66ac00cc280888a04224e0a66a8048c48288ae04024e0a62ac04cc68288,
        0xae04224e0a66ac04cc282888e04224a0a268c048c68288ae04224e0a46ac04cc,
        0x68288ae00220e0a64ac04cc68288aa04224e0826ac04cc68288ae04024c0a66a,
        0xc04cc68288ae04200e0a64ac04cc282888e04224e0866ac048c68288ac04224c]⟩,
    ⟨1,
      freelyPackedNat%[0xc0004002008204200208620c00840820002,
        0x04200608420c048048200a200200608420400c40020082042006084608008408,
        0x2008204200600420c008448200a204200608422400c4082008204200208220c0,
        0x084082000204204600420c008408200820020060a420c0084002008204200608,
        0x020c0084082008204224608420c008448200a20420060a420400440820082042,
        0x00608420c0084082008204220600420c0480082008204200608420c000408200,
        0x820420060806080084082008204204608420c048008200820420060a422c0084,
        0x08200820420020866080084082000204220608420c0084082008200200608422]⟩,
    ⟨2,
      freelyPackedNat%[0x248000680000c20000a4000248000680000,
        0x820000a4000248000680000c2000080000248000680000c00000a40002480002,
        0x80000c20000ac000248020680000c200008400024a000680000c20000a400024,
        0x8000680000c20000ac000208020480000c60000a000024a000680000c20000a4,
        0x000248000680040c20000a4000008000484000c2000084000248000680000c20,
        0x000a4000248000680040820000ac000048020684000c20000a400024a0006800,
        0x00c00000a4000248000280000820000a4000208000480000c20000a400024800,
        0x0680000c00000a4000248000280040c20000a4000048000684000c60000a0000]⟩,
    ⟨3,
      freelyPackedNat%[0x80040000000400000000000000080,
        0x0000000000000004000000000002004000800000800400020000000004002004,
        0x0000000000000004000000000000000000000008000000000000000040000000,
        0x0000000080000000000040000000000000000200400000000080000000000000,
        0x0000000000000000000000000020000000000000000000000800000000000000,
        0x0000000000000000000000000000000200040000000000000000000000000000,
        0x0002000000000400200400000000000000000000400000000000000000000000,
        0x0000000020004000004002004000800000000000020000000000000002004000]⟩,
    ⟨4,
      freelyPackedNat%[0x80000220000440000880000000040200,
        0x0040000088000000000220000440000880000000002200000400008800000000,
        0x42200004400008800200000022000044000088000000000220000040000c8000,
        0x0000000200004400008800000000020000044000088000000000220000440000,
        0x8800000000422000044000088000000000200000440000880000800002200000,
        0x4000088000000000220000400000884000000002200004400008800008000022,
        0x0000440000c80000000002200004000008800200000020000044000088000000,
        0x0002200004400008800000000002000044000088002000000220000440000880]⟩,
    ⟨5,
      freelyPackedNat%[0x2000000000000000000000000000000000000000000000000000000000000000,
        0x0000020000000000000000000000000000000000000000000000000004000000,
        0x0000000000000000000000000002002000000000000000000000000000000040,
        0x0000000000000002000000000000000020020000000000000000000000000000,
        0x0000000000000000000000040000000000000000000000000000000000000000,
        0x0000000040000000000000000000400000000000002002000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000]⟩,
    ⟨6,
      freelyPackedNat%[0x2000,
        0x4000000000000000000000004000000000000000000000004000000000000000,
        0x0000000000000000000000000000000000000000000000000000040000000000,
        0x0000002000000000000000000000000000000000000000000000040000000000,
        0x4000000000000000000000000000000000000000000000000000000000000004,
        0x0000000000000000000040000000000000000000000000000000000000000000,
        0x0000000000000000000000000400000000000000000000000000000000000000,
        0x0000000000000000000000000020000000000000000000000000000000000000]⟩,
    ⟨7,
      freelyPackedNat%[0x4000000000000000000000000020000000000000000000000000000000000,
        0x0000000000000000000000000000000000200000000000000000000000000000,
        0x0000000000000000000000400000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000020000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000400000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000]⟩,
    ⟨8,
      freelyPackedNat%[
        0x4000000000000000000000000000000000000,
        3 × 0x0000000000000000000000000000000000000000000000000000000000000000
  ]⟩]
private def candidate21GroupedFastMask185MultipleShiftCost (w : ℕ) :=
  181 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 185 multiple. -/
def candidate21GroupedFastMask185MultipleRows (r : Fin 1932) :=
  ShiftMaskRow.select candidate21GroupedFastMask185MultipleMasks r.val
private theorem candidate21GroupedFastMask185MultipleCover :
    detFortySixShiftWord7FastMultipleRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask185MultipleMasks =
      detFortySixShiftWord7FastMultipleRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask185MultipleGood (r : Fin 1932)
    (hr : candidate21GroupedFastMask185MultipleGuard r = true) :
    candidate21GroupedFastMask185Local.quotientGood
        ((r.val : ℤ) -
          (181 : ℤ) * (candidate21GroupedFastMask185MultipleRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 1932) (by decide) detFortySixShiftWord7.quotientGood
      (detFortySixShiftWord7.quotientGood_mod (P := 1932) (by decide) (by decide)
        (by decide))
      detFortySixShiftWord7FastMultipleValues
      candidate21GroupedFastMask185MultipleShiftCost
      candidate21GroupedFastMask185MultipleMasks
      candidate21GroupedFastMask185MultipleCover (by decide +kernel) r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask185MultipleShiftCost,
    candidate21GroupedFastMask185MultipleRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 185 multiple. -/
def candidate21GroupedFastMask185Multiple :
    NaturalShiftCase candidate21GroupedFastMask185Matrix oneTwoThreeCrossTwentyThreeMatrix
      23 181 1932
    where
  period_pos := by decide
  change := candidate21GroupedFastMask185Embedding
  change_checked := candidate21GroupedFastMask185Embedding_checked
  rows := candidate21GroupedFastMask185MultipleRows
  guard := candidate21GroupedFastMask185MultipleGuard
  allowed := fun _ ↦ True
  good := candidate21GroupedFastMask185Local.quotientGood
  good_mod :=
    candidate21GroupedFastMask185Local.quotientGood_mod (P := 1932) (by decide)
      (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask185Local.represents_quotient hg
  rows_checked := candidate21GroupedFastMask185MultipleGood

private def candidate21GroupedFastMask185Coeffs : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 23, 0, -2, -6, -3, -7, 11⟩

private def candidate21GroupedFastMask185UnitPoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x2251813291,
          0x235275c4c75b775a42201410882fada776bdf7efd54f557347d6c06d404804cc],
        freelyPackedNat%[0x1bade099e29,
          0x9855a360aa0722e389bbb98bab8d30ef02f890e5455e21deaa6cae2626686a2e],
        freelyPackedNat%[0x36a3c32788,
          0x214d92e23b92198dec8ac3ea1dbe529ca1debac183b2c51e7da1848295c9be0e],
        freelyPackedNat%[0x175a8ed200d,
          0x026268c85863ee480580eac8ac15fd844f689dc3aa63a6a82a3246d926a6dd8c],
        freelyPackedNat%[0x1dfb3b48c8d,
          0xa8f95b0b093db050cf9580a93233f96922606a07227c4808748264fc0c044d60],
        freelyPackedNat%[0x107390a3332,
          0x00d147950680000cfe072f100019cf3d9893000733febd978003eaecfbe90000],
        200867255532373784442745261543279150615389488923597456015360],
      [0, 0, 1267650600228229401496703205376]⟩,
    ⟨[freelyPackedNat%[0x1126000822,
          0x10000080820823200400220022000001401000020048000200002080a4060000],
        freelyPackedNat%[0x1137001ab2,
          0x112880211020a0400200020022104209485208002870a00a08006068a00e040c],
        freelyPackedNat%[0x1107000230,
          0x110000a010288000040000000010400108500802007800000000406024080408],
        freelyPackedNat%[0x1000008a0,
          0x10288001120083400000000000004000080000000840000000006000840e0000],
        freelyPackedNat%[0x10001800,
          0x00000080102800000400200000100000084000022008a0080800602084060000],
        freelyPackedNat%[0x1006000000,
          0x0028802080000040000000000000020040000000080000000000000000000000]],
      [freelyPackedNat%[0x1cc887ec54c,
          0xcc52755445535405b9dfc9ef55efada636adf7fdd507557147d51f121bb1fb33],
        freelyPackedNat%[0xa2c0f16009,
          0x26876f5a69950c9f68ad541dcca9945687a8d02dd2874aa5b7ba941551407be0],
        freelyPackedNat%[0x1004087e40d,
          0xa2c2740a6101100920c6582700c5a9a4b28d74b083865bc5b37b02061251e9b2],
        freelyPackedNat%[0xe808b5c144,
          0x8494071e60c00c1a2880d1591d2784342500750445824360174013044ad04090],
        freelyPackedNat%[0x10208bfc440,
          0x4091041e6d564008e082d4e6c0040410b72c800401805260400202005110b200],
        freelyPackedNat%[0xe8c0400000,
          0x000638400000001711780000002a30c200000000d401000000019d1300000000]]⟩,
    ⟨[freelyPackedNat%[0x13357a33fb1,
          0x33adaaabbaae8bfa75323532bb14d379c9531c4faafabaacabaaecedc44e1c8c],
        freelyPackedNat%[0x40202000,
          0x00000a2108a288a02420201008145379c1530440006010040002c4ad44481884],
        freelyPackedNat%[0x102222024a3,
          0x000200000800200100010201000504041404490082681806800048000884c000],
        freelyPackedNat%[0x100000,
          0x0000000000000000040000000004000000000000000000000000000000000000],
        freelyPackedNat%[0x80,
          0x0000000000000000000000000000000008000000000000000000000000000000]],
      [431359146674410236714672241392314090779461961360878542020659074039808,
        49039857307708443467467104868809893875799651910412140608]⟩,
    ⟨[], [431359146674459276571979949835781557884330771254754341672569486180416]⟩⟩
private def candidate21GroupedFastMask185UnitValues : BitPlane.Words :=
  [452312848583265584904302030696476616763495666899915478147082665370968915968,
    freelyPackedNat%[0x1ffffffffff,
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
    freelyPackedNat%[0xaaaaaaaaaa,
      0xaaaaaaaaaaaaaaaaaaaaaaaaaa9555555555555aaaaaaaaaaaaaaaaaaaaaaaaa],
    freelyPackedNat%[0x13333333333,
      0x333333333333333333333333332666666666666ccccccccccccccccccccccccc],
    freelyPackedNat%[0x9696969696,
      0x9669696969696969696969696952d2d2d2d2d2da5a5a5a5a5a5a5a5a5a5a5a5a],
    freelyPackedNat%[0xdb24db24db,
      0x244db24db24db24db24db24db2649b649b649b636c936c936c90936c936c936c],
    freelyPackedNat%[0x496db69249,
      0x6d2496db692496db692496db6912492db6d24926da4925b6da49b6da4925b6da],
    freelyPackedNat%[0x924924db6d,
      0xb64924924db6db6db24924924d9b6db6db649244936db6db6c9124936db6db6c],
    freelyPackedNat%[0xe38e38e38e,
      0x3871c71c71c71c71c38e38e38e1c71c71c78e3871c71c71c70e1c71c71c71c70],
    freelyPackedNat%[0xfc0fc0fc0f,
      0xc07e07e07e07e07e03f03f03f01f81f81f80fc07e07e07e07f01f81f81f81f80],
    freelyPackedNat%[0xfff000fff0,
      0x007ff8007ff8007ffc003ffc001ffe001fff0007ff8007ff8001ffe001ffe000],
    freelyPackedNat%[0xffffff0000,
      0x007fffff8000007fffffc000001fffffe0000007fffff8000001fffffe000000],
    freelyPackedNat%[0x10000000000,
      0x0080000000000000000000000020000000000008000000000002000000000000]]
private def candidate21GroupedFastMask185UnitEdges : ℕ :=
  freelyPackedNat%[0xffffffffff,
    0xff7fffffffffffbfffffffffffdffffffffffff7fffffffffffdffffffffffff]
private def candidate21GroupedFastMask185UnitStep : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate21GroupedFastMask185UnitStartPacked : Array ℕ :=
  #[2451992865385422173373355243455968944281049848930002534400,
    3345111779779593471230357740897254225897062400, 299813617603889248874790912]
private def candidate21GroupedFastMask185UnitStart (r : Fin 84) : ℕ :=
  ((candidate21GroupedFastMask185UnitStartPacked.getD (r.val / 32) 0) >>>
      (8 * (r.val % 32))) %
    256

private theorem candidate21GroupedFastMask185UnitNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask185Coeffs
            candidate21GroupedFastMask185UnitPoints).check
        ⟨candidate21GroupedFastMask185UnitValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask185UnitSteps :
    BitPlane.stepCheck candidate21GroupedFastMask185UnitValues
        candidate21GroupedFastMask185UnitEdges candidate21GroupedFastMask185UnitStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask185UnitActive : List ℕ :=
  [2, 11, 23, 50, 71, 74]
private def candidate21GroupedFastMask185UnitActiveMask : ℕ :=
  0x4800004000000800804
private def candidate21GroupedFastMask185UnitR (r : Fin 84) :=
  BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask185Unit.cost r) r.val
    (candidate21GroupedFastMask185UnitStart r) candidate21GroupedFastMask185UnitEdges
    candidate21GroupedFastMask185UnitValues
private theorem candidate21GroupedFastMask185UnitRanges (r : Fin 84)
    (hg : candidate21GroupedFastMask185Unit.guard r = true) :
    BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask185Unit.cost r) r.val
        (candidate21GroupedFastMask185UnitStart r) candidate21GroupedFastMask185UnitEdges
        candidate21GroupedFastMask185UnitValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask185UnitShiftCost
      candidate21GroupedFastMask185UnitMasks candidate21GroupedFastMask185UnitCover
      candidate21GroupedFastMask185UnitActive candidate21GroupedFastMask185UnitActiveMask
      (by decide +kernel) (by decide +kernel) candidate21GroupedFastMask185UnitR _
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask185Unit.cost v = 0 ∨
      candidate21GroupedFastMask185Unit.cost v < v.val at hv
  simp only [candidate21GroupedFastMask185UnitR, BitPlane.rangeCheck, ite_eq_left hv]

private def candidate21GroupedFastMask185MultiplePoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x368394072087b88af12487d8f05813d466cec0e4492a542,
          0x512692d83350bd00b5518c000a584d59a6d1581fec7e5408a3402db2a1047410],
        freelyPackedNat%[0x2d34fa7dcd450c3671b2a16cc2bd8d0555bfea048f52b7,
          0x7e8c88c6330a0a8e800e2a9b14cd9cca9e7a2f0c694acfa87fe6e49d82516c86],
        freelyPackedNat%[0x980eb192ba1d45d2e7accfb48b5b68e0191423ceeafe94,
          0x4f2b4afa7b359ffb12d58e1f9ae785d2b2fc0db80c0a4d743c8043102588cc26],
        freelyPackedNat%[0x3f1d73358d33e97677dad6ca67a3d03054c97e88b10c277,
          0x9ac19114b757803d8e2e2858c962cfae9a35c3c37937238138e523e08792ac98],
        freelyPackedNat%[0x6dcdf459fafc62cf51c19eb9367ef4dff228b8be76ff7b,
          0x552f16a5c964d460c516c94f5315c5d180880f6f1d7df976c3820320a1cb7048],
        freelyPackedNat%[0x4dde533eb1b261d04f1ff1503148180174e2985e7c17ed,
          0x7c9f75bb363b6b82bee914a22c88b56005800d6879bdffb7d9757c5f48000008],
        freelyPackedNat%[0x3933548020d558f2000c99482185e180f14b6b83f32f77b,
          0xef6ef63ff35f8ffb71fef0ddf77ee81efe77b295840006402402408014048040],
        freelyPackedNat%[0x3fd9a9f3cf8aae8df7e743a7917a0f7e5df83efb5a3950a,
          0x29405842850a0050a22a008124296025840a0285040003402002000014048040],
        freelyPackedNat%[0x220e0c7010010018080000c8004000000d000c0000000,
          0x1000000000000000000000060801800000000000000004000000000000000000]],
      [0, 2251799813685248,
        52656145834278593348959013841835216160066517719917245764607148289]⟩,
    ⟨[freelyPackedNat%[0x104000000019c00c900222400030406c58c000044821902,
          0xe044007c24402d02020520032418389931410000242d0001058420388102a080],
        freelyPackedNat%[0x241c4000099c80c100212003035006d5ec00124e803980,
          0x604c126c24402c03810520132458328833490047248d00038684207aa102a080],
        freelyPackedNat%[0x1020c040008148188082920210214020164a01086820880,
          0xb244035c20002001890020002408329920082020268000030784214000008000],
        freelyPackedNat%[0x22100400019480000829000100640640a02000c0000002,
          0xc2400144004004058101000220500285310b00622a2c000206000048a1000000],
        freelyPackedNat%[0x132180400019080010828222a00140204648012c0020980,
          0x03540210040009008005000120503a0925402060240000010380016000000000],
        freelyPackedNat%[0x6180000000401000020060b00000010448010ca000000,
          0x22000208044004010001201100001a8100080006028000000000000000008000],
        freelyPackedNat%[0x26140400001c0108000924000050021060000080022882,
          0xb1501104040020048900000000000004000a0000000000000000000000000000],
        freelyPackedNat%[0x4000000800000000220020000020400000240000000,
          0x2000000000000800020000000000080101000000000000000400000000000000],
        freelyPackedNat%[0x200000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000]],
      [freelyPackedNat%[0x20800b18b02022e201294d810380a40220112211018442d,
          0x0c80880388a0d23040980824d0018460c0008a0810023d0050508a8116b00c01],
        freelyPackedNat%[0x81838bd59622302643041950cc03b82a11168000248041,
          0x00034c005b15903034a28c0c4a83454088805908c1506d484050008150cd1050],
        freelyPackedNat%[0x8842aaac52637204f5400984fc0279201304e821614214,
          0x0c82a080118602a83020d8ec4080452000a086884052d18c404a88055c190033],
        freelyPackedNat%[0x289e290a100635c067050c000340039080318c901558419,
          0x08034481c126d04004d25bc093a1c1624890d18811528ae010505200122d0c20],
        freelyPackedNat%[0x208a02053e06346161144d1445000410a014d21306c007c,
          0x0480640259891298400208c45a84404208005388110214c008331e0012740348],
        freelyPackedNat%[0x9a0108d2043263693d049807c0380201048043118c010,
          0x00016002410c90286412c8248883852040804c80404000082008808014040000],
        freelyPackedNat%[0x41228320404116202140d1806889180a00462001440004,
          0x00a0808088a04050000007040021006000000000000005000000008000000000],
        freelyPackedNat%[0x41008006000000c0040004000201000048002008c000,
          0x0001000000000000040000200000404000000000010002000000400000000008]]⟩,
    ⟨[freelyPackedNat%[0x40600010a20982200060018200b1b0400040800008000,
          0x80005806100010000700040000000c0040101000000200080108004020400040],
        freelyPackedNat%[0x1016000008001800000600100003180402000001000000,
          0x80001800010000000b0800000000000000000000000200080000000001008008],
        freelyPackedNat%[0x8000060000000000103000200000000000000,
          0x0000004400001000000000000000080004000000000200000100008020002000],
        freelyPackedNat%[0x6000008021820000600000003182200000000000000,
          0x0000000000000000060008000000080000000000000200000000000000000000],
        freelyPackedNat%[0x400000008008020000000100000000000000000000000,
          0x00001844000010000400000000000c000000000000000000000000c020000000],
        freelyPackedNat%[0x2400000000000000,
          0x0000000000000000050000000000000000000000000000000000008000000000]],
      [freelyPackedNat%[0x81c0c3a4004060106400200458048008110be4102d002d,
          0x10010001c8200078208040e0418201220820868010402bc4481012011e890a03],
        freelyPackedNat%[0x12009347af45c070c0f209b23942064907908170c706350,
          0x449ba71126da6f87b00591119f64514993c7e567e679d01082e7c826c03419b4],
        freelyPackedNat%[0x20800080000000000000140800000001104000000000800,
          0x0a00000000000008000120000000000000080800010081003000040000000000],
        43556142965880123323311949751266331066368]⟩,
    ⟨[freelyPackedNat%[0x220000601000001808000000000000000f000e0000000,
          0x2000000000000000000000040001000000000000000000000000000000000000],
        freelyPackedNat%[0x208004010000000080200c0000020000400020000000,
          0x3000000000000000000000000000000000000000000000000000000000000000],
        freelyPackedNat%[0x408000000000000000000004000000000000008000,
          0x0000000000000000000000000000800000000000000004000000000000000000]],
      [freelyPackedNat%[0x3f9d93f79f6fd679e7f79dfe3fef8e5d9ff0fff1fff7fff,
          0x4fffe7bbffffeffff8fff7fbfffe73fffffffffffffdfbf7feffff3fdfffdfff]]⟩⟩
private def candidate21GroupedFastMask185MultipleValues : BitPlane.Words :=
  [freelyPackedNat%[0x39bc60f07f61a79b9ff017e60f978845e1f03f0ffff07bf,
      0x421de55be86fbdfd08b35bf841be0e7fe86fafe837aebff6497b7af5dfc92f6f],
    freelyPackedNat%[0x1e7fff3ff9fe7fe7fe3febd9fff8ffbbfe1fffff80ff86f,
      0xbfea1ef7dfb0d37bf7cceef7fec3fdf7dfb0dbdfd8736fedffd497cb7ebffa93],
    freelyPackedNat%[0x155545652cead4d6b4ea394aa7545b152cc569954e6b319,
      0x2b2735f5b36644c99269d66a9599542d4c99b9b333161d24e3ce3eaf2d63a639],
    freelyPackedNat%[0x355e79d8ca9034d7f99d4e203a54efe6d7667229974224d,
      0xf3a3b996ddfb75922c8e6d4b181264c66e9d2addbddfbe558db8cb12c8d23120],
    freelyPackedNat%[0xcf2bb0ba0b64c3395b4bec668cb272a2b42da5b51e8f27,
      0xe916f681753590aea5d50d16b4c521ad1ba83e8aa55c6d505baa57b17d49756b],
    freelyPackedNat%[0x309b2d62b31ab0bcb959d34db0fd4c72cd94936de173426,
      0x4fcd20d1ae0905b5c1258f6b682445bfa4813724a19b5982aae0fbeaf0157c3e],
    freelyPackedNat%[0x35a7ce2dbee04cec017f640432bb7479f6772041e6bd9c4,
      0xb189a21ef9d2a6a0c1b92ebbcf4b874e06ad78f90875919c33336223467999b2],
    freelyPackedNat%[0xd6a575153509aaabeada9199a35eed4cc2a624d294cfd,
      0x54b094258b163091a3eb3f9eaba750d37244a18b4b191b58e73e334b93655e74],
    freelyPackedNat%[0xb6037df7efafd34648a20185b23e5ddba1add3a942270,
      0x4e1e1738b162c316a82bc8b6262cc146c78f234e8e9e18a0d83d83f3e87a1f80],
    freelyPackedNat%[0x195b4589d83630e274434319d8c2596df4bac5aaae552f5,
      0xa95eb83dc4770bb80dfe0fe30bf9699c82fa3e8af51fe540dbc2437c147b6048],
    freelyPackedNat%[0x21b143c5ce2fc1fc7387bd1e49fc3ea1aa09af5602f287f,
      0xe6a0103f7a820bef542a0f5ed82929ba780a3d70051ffcbf000243ffeb800048],
    freelyPackedNat%[0x3e334ff2403ffe006ff0031f36007fde0007aff1fd0007f,
      0xdfffefc000020bfffbd5f0060828e9fffff5c000051ffbfffffdbc0000000048],
    freelyPackedNat%[0x2205fbefc801006bfbbde0a9005eefaabafaa552a5575,
      0xd6beaffd7af7fc50a22a00a32c0141db7af5fd7affe005402402408014048000],
    freelyPackedNat%[0x3feebc082018010067f7fcff96ffc0200009aaa352ad57f,
      0xcffffffffffdf7af59d5ff5edbd6d64100000000050003402402408014048048],
    freelyPackedNat%[0x33460c301000006bfbbeffd6ff9ecfaab2fff5fff7f8a,
      0x29415002850a0850a22a00a32c296865850a0285000002000000000000000000],
    freelyPackedNat%[0x3feebdfbeff7feff98080200400040200009aaa352ad50a,
      0x19415002850a0850a62a00a124292824850a0285050001402402408014048048],
    freelyPackedNat%[0x33460c301801000c0c430069006130554d000a0008000,
      0x1000000000000000040000020800404100000000000002000000000000000000],
    freelyPackedNat%[0x800400000001000000080000000000e000c0000000,
      0x2000000000000000000000040001800000000000000004000000000000000000]]
private def candidate21GroupedFastMask185MultipleEdges : ℕ :=
  freelyPackedNat%[0x19a706380c00800e062180748030982aa7d557a956a85,
    0x1ca0a80142850428531500539614f432c2850142828003a0120120400a024024]
private def candidate21GroupedFastMask185MultipleStep : List Bool :=
  [false, false, true, false, true, false, false, true, true, false, true, true, false,
    true, false, true]

private def candidate21GroupedFastMask185MultipleStartPacked : Array ℕ :=
  #[freelyPackedNat%[0x38000,
      0x0000001a000003016000500012000401c0000028100000010000200000000000],
    freelyPackedNat%[0xf8003c0,
      0x00007436000000032000c0000000000002e000b0540000000502600000442000],
    608957094385667829642193121673224647691981231090472343045446280101153226752,
    freelyPackedNat%[0xf0760,
      0x0000e47000000000000000dc6c001a8006800198c80000180bc0000168005800],
    freelyPackedNat%[0x279389a0,
      0x0260009600000008e00000008a002210c0000000008400209000000000fc7c00],
    freelyPackedNat%[0x2b800000,
      0x000000000000158aa0000150000029800000029000a200001400000000000000],
    freelyPackedNat%[0xc60,
      0x00018400000017c00000000000000017800002e800b8000016c00002c8000000],
    2987323872203229177593854519755719213614209602656884855489593329245487104,
    freelyPackedNat%[0x39000000,
      0x038000000000000000000000de00001b80000368000000000000000000000000],
    freelyPackedNat%[0x3e9f0000,
      0x000000f600001e40000001dc00000000000000000000003b000ea00001d00000],
    freelyPackedNat%[0x220000,
      0x00000000000021d080041800000000001020000000fc00000000000000000000],
    freelyPackedNat%[0x258000,
      0x04a0000000490000000000000000000012200002311400448000000000000000],
    2308358083147572088318188631561140726082860509008751047695860879644036247040,
    freelyPackedNat%[0x1560,
      0x0000000000000000000002a95200540000000000014c00000014800000000000],
    freelyPackedNat%[0x5dae16e0,
      0x0002d800005a2c80000580000000000000000002bd5c00002b40000560000000],
    39981020275674744995305374507738017124240032006434205614431272960,
    freelyPackedNat%[0x66801980,
      0x0650000000000000000000000000003259000638000000000018a00000018600],
    3024853659837959346136132138529099627855011426331023203233386424801223507968,
    freelyPackedNat%[0x1bc0,
      0x00000000000000000006eb70000000001b6000036400000035c0000000000000],
    freelyPackedNat%[0x3a4000,
      0x07400000000000000000039dcc0000000000000395c80071800000000389c000],
    50188079665987749139230951269393501715141483438179568071555011584,
    freelyPackedNat%[0x2040,
      0x0000020000003fc00000000000007f3e8000000001f200003dc0000003d40000],
    4728955565496074240,
    freelyPackedNat%[0x42c000,
      0x0000000000000000000000000000000000000848000000838000000000000000],
    14774050773811972066480671413657174449542215801699713804756555660525568,
    3929467872067126748993253641652262800695782769565413796960583541182160699392,
    freelyPackedNat%[0x488000,
      0x00048000000000000000000000000000236000000000008c80000008b8000000],
    freelyPackedNat%[0x2500,
      0x0000000000000024c00000024800000000000000000000000000000000000000],
    freelyPackedNat%[0x98800000,
      0x0000000000000026000004a80000000000000000000000000000000000000000],
    8585772455531597315487843291458236234482534372424801055891900922138198016,
    127349840007528587418867708822968785627877851168394106319827456,
    freelyPackedNat%[0xa14fc000,
      0x09f0000000000000000000000000000000000000000000000000000000000000],
    130965450609007659585200084319469542388090717737501046945611776,
    68288439128830050749431221131126854689219403036821279095237115904,
    freelyPackedNat%[0x53c000,
      0x0a70000000a68000000000000000000000000000000000000000000000000000],
    1975950213700049534824471771777354734281752672468992,
    3904949687243506234576294899822807797742482489344,
    71990824383847375562565468864041926856194644162122035769555025920,
    freelyPackedNat%[0xb0800000,
      0x00000000000000000000000000000058000000057c0000000000000000000000],
    12490452091716608,
    freelyPackedNat%[0x5ac000,
      0x0005a40000000000000b459c0000b30000000000000000000000000000000000],
    freelyPackedNat%[0x2e00,
      0x0000000000000000000000000000000000000005b40000005b00000000000000],
    188928, 292669868412404006816728865399612509265154184046898871009280,
    freelyPackedNat%[0x2f80,
      0x000002f600000000000000000000000000000000000000005e80000005e40000],
    20543479360368787523536265496308958573311504049975916230600951009902592,
    freelyPackedNat%[0x604000,
      0x0000000000000000000000000000000000000c00000000bf8000000005f80000],
    freelyPackedNat%[0x61c000,
      0x0000030c00000030a00000000000000000000000030600000000000006080000],
    10877152242541928528997175238948592178361273033074521467335660013082378240,
    freelyPackedNat%[0x638000,
      0x0006340000000000000000000000000000000000000000c60000000c58000000],
    316993639997558046530865236993810552029566753989403915526656,
    freelyPackedNat%[0xca800000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0x674000,
      0x00067000000066c0000000000000000000000000032e00000000000cb0000000],
    4761298302936202018991257619474513742107420655616,
    freelyPackedNat%[0xd1800000,
      0x0d10000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0x6af520,
      0x0000000000006a00000006900000000000000000000000000000000000000000],
    2537166842406519078159870821614324883309161745481728,
    6162762562036478851890882261133476232507819766010595188621988335178238394368,
    2560550868640917761278968354052301526299114492395520,
    freelyPackedNat%[0xdc800000,
      0x0000000000000000000000000000000000000000037000000036e00000000000],
    0]
private def candidate21GroupedFastMask185MultipleStart (r : Fin 1932) : ℕ :=
  ((candidate21GroupedFastMask185MultipleStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask185MultipleNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask185Coeffs
            candidate21GroupedFastMask185MultiplePoints).check
        ⟨candidate21GroupedFastMask185MultipleValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask185MultipleSteps :
    BitPlane.stepCheck candidate21GroupedFastMask185MultipleValues
        candidate21GroupedFastMask185MultipleEdges
        candidate21GroupedFastMask185MultipleStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask185MultipleActivePart0 : List ℕ :=
  [1, 5, 7, 10, 11, 14, 15, 17, 19, 21, 22, 25, 30, 33, 34, 37, 38, 42, 43, 45, 51, 53,
    57, 58, 61, 63, 65, 66, 67, 74, 79, 83, 85, 86, 89, 90, 91, 97, 99, 102, 103, 106,
    107, 109, 111, 113, 114, 121, 122, 125, 126, 129, 130, 134, 135, 137, 142, 143, 145,
    149, 153, 155, 157, 158]
private def candidate21GroupedFastMask185MultipleActivePart1 : List ℕ :=
  [159, 166, 169, 171, 175, 178, 181, 182, 191, 195, 198, 201, 203, 206, 214, 218, 221,
    226, 227, 237, 241, 247, 249, 250, 267, 270, 273, 283, 287, 290, 293, 295, 306, 310,
    313, 318, 319, 329, 333, 339, 341, 342, 350, 359, 361, 362, 365, 375, 379, 382, 385,
    387, 398, 402, 405, 410, 411, 421, 425, 431, 433, 434, 445, 451]
private def candidate21GroupedFastMask185MultipleActivePart2 : List ℕ :=
  [454, 457, 458, 467, 470, 471, 474, 477, 478, 479, 490, 494, 497, 502, 503, 513, 517,
    523, 525, 526, 539, 541, 543, 546, 549, 559, 563, 566, 569, 571, 582, 586, 589, 594,
    595, 605, 609, 610, 615, 617, 618, 625, 626, 635, 638, 641, 646, 651, 655, 658, 659,
    661, 663, 674, 678, 681, 686, 687, 694, 697, 701, 707, 709, 710]
private def candidate21GroupedFastMask185MultipleActivePart3 : List ℕ :=
  [743, 747, 766, 770, 789, 793, 815, 827, 835, 839, 845, 858, 862, 881, 885, 893, 914,
    917, 927, 931, 950, 954, 961, 973, 977, 982, 1019, 1022, 1023, 1030, 1042, 1046, 1065,
    1066, 1069, 1079, 1111, 1115, 1118, 1129, 1134, 1138, 1157, 1161, 1169, 1190, 1198,
    1203, 1207, 1226, 1230, 1247, 1249, 1253, 1295, 1298, 1299, 1306, 1310, 1318, 1322,
    1341, 1345, 1379]
private def candidate21GroupedFastMask185MultipleActivePart4 : List ℕ :=
  [1387, 1391, 1397, 1410, 1414, 1433, 1437, 1465, 1474, 1479, 1483, 1502, 1506, 1513,
    1525, 1529, 1534, 1538, 1549, 1562, 1571, 1575, 1594, 1598, 1601, 1617, 1618, 1621,
    1663, 1667, 1673, 1686, 1690, 1694, 1709, 1713, 1755, 1759, 1778, 1782, 1789, 1790,
    1801, 1805, 1810, 1847, 1851, 1870, 1874, 1893, 1897, 1919]
private def candidate21GroupedFastMask185MultipleActive : List ℕ :=
  candidate21GroupedFastMask185MultipleActivePart0 ++
          candidate21GroupedFastMask185MultipleActivePart1 ++
        candidate21GroupedFastMask185MultipleActivePart2 ++
      candidate21GroupedFastMask185MultipleActivePart3 ++
    candidate21GroupedFastMask185MultipleActivePart4
private def candidate21GroupedFastMask185MultipleActiveMask : ℕ :=
  freelyPackedNat%[0x80000220000440000880000000042200,
    0x6044000088000000000220004440020880000000002600024400008804002004,
    0x42200204400008840200000022000044002088080000000220000440440c8000,
    0x0000002280004400008840400002022000044200488000000080260000440040,
    0xc800000000422002044000088024000020220000440020880800800002200004,
    0x40000880000000682240c24400ac884248060686200c24400a488024a8006822,
    0x00c24400e4c80648200682200c24400a4880268040682200c24400a488024800,
    0x0682200c24404a4880648a40ea22c2c66606acca0e68840ea6282c66426acca2]
private def candidate21GroupedFastMask185MultipleR (r : Fin 1932) :=
  BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask185Multiple.cost r) r.val
    (candidate21GroupedFastMask185MultipleStart r)
    candidate21GroupedFastMask185MultipleEdges candidate21GroupedFastMask185MultipleValues
private def candidate21GroupedFastMask185MultipleActiveTest (i : ℕ) : Bool :=
  if h : i < 1932 then candidate21GroupedFastMask185MultipleR ⟨i, h⟩ else true
private theorem candidate21GroupedFastMask185MultipleActivePart0Valid :
    candidate21GroupedFastMask185MultipleActivePart0.all
        candidate21GroupedFastMask185MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask185MultipleActivePart1Valid :
    candidate21GroupedFastMask185MultipleActivePart1.all
        candidate21GroupedFastMask185MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask185MultipleActivePart2Valid :
    candidate21GroupedFastMask185MultipleActivePart2.all
        candidate21GroupedFastMask185MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask185MultipleActivePart3Valid :
    candidate21GroupedFastMask185MultipleActivePart3.all
        candidate21GroupedFastMask185MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask185MultipleActivePart4Valid :
    candidate21GroupedFastMask185MultipleActivePart4.all
        candidate21GroupedFastMask185MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask185MultipleActiveValid :
    candidate21GroupedFastMask185MultipleActive.all
        candidate21GroupedFastMask185MultipleActiveTest =
      true :=
  by
  simp only [candidate21GroupedFastMask185MultipleActive, List.all_append,
    candidate21GroupedFastMask185MultipleActivePart0Valid,
    candidate21GroupedFastMask185MultipleActivePart1Valid,
    candidate21GroupedFastMask185MultipleActivePart2Valid,
    candidate21GroupedFastMask185MultipleActivePart3Valid,
    candidate21GroupedFastMask185MultipleActivePart4Valid, Bool.true_and]
private theorem candidate21GroupedFastMask185MultipleRanges (r : Fin 1932)
    (hg : candidate21GroupedFastMask185Multiple.guard r = true) :
    BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask185Multiple.cost r) r.val
        (candidate21GroupedFastMask185MultipleStart r)
        candidate21GroupedFastMask185MultipleEdges
        candidate21GroupedFastMask185MultipleValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask185MultipleShiftCost
      candidate21GroupedFastMask185MultipleMasks
      candidate21GroupedFastMask185MultipleCover
      candidate21GroupedFastMask185MultipleActive
      candidate21GroupedFastMask185MultipleActiveMask (by decide +kernel)
      (by decide +kernel) candidate21GroupedFastMask185MultipleR _
      candidate21GroupedFastMask185MultipleActiveValid r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask185Multiple.cost v = 0 ∨
      candidate21GroupedFastMask185Multiple.cost v < v.val at hv
  simp only [candidate21GroupedFastMask185MultipleR, BitPlane.rangeCheck, ite_eq_left hv]

theorem candidate21GroupedFastMask185_universal :
    Universal candidate21GroupedFastMask185Matrix.toQuadraticForm' := by
  apply universal_iff_squarefree_representation.mpr
  intro n hn hs
  have hn4 : n % 4 ≠ 0 := by
    have hd := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
    exact fun h ↦ hd (by simpa using Nat.dvd_of_mod_eq_zero h)
  by_cases p : n % 23 = 0
  · let k := n / 23
    have heq : 23*k = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero p)
    have hk : 0 < k := by omega
    have hk4 : k % 4 ≠ 0 := by omega
    have hk23 : k % 23 ≠ 0 := by
      have hd := Nat.squarefree_iff_prime_squarefree.mp hs 23 (by decide)
      intro hz; apply hd
      obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hz
      exact ⟨j, by rw [← heq, hj]; ring⟩
    have hRep := candidate21GroupedFastMask185Multiple.represents_of_bitplane_initials
        candidate21GroupedFastMask185Coeffs (by decide +kernel)
        candidate21GroupedFastMask185MultiplePoints candidate21GroupedFastMask185MultipleValues
        candidate21GroupedFastMask185MultipleEdges candidate21GroupedFastMask185MultipleStep
        candidate21GroupedFastMask185MultipleStart candidate21GroupedFastMask185MultipleNumbers
        candidate21GroupedFastMask185MultipleSteps (by decide +kernel)
        candidate21GroupedFastMask185MultipleRanges (n := k) hk (by trivial) (by
          apply decide_eq_true
          change (k % 1932) % 4 ≠ 0 ∧ (k % 1932) % 23 ≠ 0
          simpa only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 1932),
            Nat.mod_mod_of_dvd k (by decide : 23 ∣ 1932)] using And.intro hk4 hk23)
    simpa only [heq] using hRep
  · have hRep := candidate21GroupedFastMask185Unit.represents_of_bitplane_initials
        candidate21GroupedFastMask185Coeffs (by decide +kernel)
        candidate21GroupedFastMask185UnitPoints candidate21GroupedFastMask185UnitValues
        candidate21GroupedFastMask185UnitEdges candidate21GroupedFastMask185UnitStep
        candidate21GroupedFastMask185UnitStart candidate21GroupedFastMask185UnitNumbers
        candidate21GroupedFastMask185UnitSteps (by decide +kernel)
        candidate21GroupedFastMask185UnitRanges (n := n) hn (p) (by
          apply decide_eq_true
          change (n % 84) % 4 ≠ 0
          simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 84)] using hn4)
    simpa only [one_mul] using hRep

theorem candidate21GroupedFastMask185_target_universal :
    Universal (candidate21FullUpgradeQuadTarget 185).toQuadraticForm' :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := candidate21FullUpgradeQuadTarget 185) (B :=
      candidate21GroupedFastMask185Matrix) (by decide +kernel)
  rw [he]
  exact candidate21GroupedFastMask185_universal

/-- The integral matrix for the candidate 21 grouped fast mask 179 computation. -/
def candidate21GroupedFastMask179Matrix : ShiftQuaternary :=
  ![![1, 0, -2, -6], ![0, 2, -3, -3], ![0, 0, 5, 16], ![0, 0, 0, 23]]

/-- The packed integer data used for candidate 21 grouped fast mask 179 embedding. -/
def candidate21GroupedFastMask179Embedding : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 38], ![0, 1, 1, -6], ![0, 0, 1, -31], ![0, 0, 0, 23]]

theorem candidate21GroupedFastMask179Embedding_checked :
    matrixSubformCheck candidate21GroupedFastMask179Matrix
        (scaledTernaryPlusMatrix oneTwoThreeCrossTwentyThreeMatrix 1 4048)
        candidate21GroupedFastMask179Embedding =
      true :=
  by decide +kernel

/-- The packed integer data used for candidate 21 grouped fast mask 179 local. -/
abbrev candidate21GroupedFastMask179Local :=
  detFortySixShiftWord7

/-- The packed integer data used for candidate 21 grouped fast mask 179 unit guard. -/
def candidate21GroupedFastMask179UnitGuard (r : Fin 84) : Bool :=
  decide (r.val % 4 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 179 unit masks. -/
def candidate21GroupedFastMask179UnitMasks : List ShiftMaskRow :=
  [⟨0, 0xeea6eeeeaeeeeee6ee6ea⟩, ⟨1, 0x4800004000000800804⟩]
private def candidate21GroupedFastMask179UnitShiftCost (w : ℕ) :=
  4048 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 179 unit. -/
def candidate21GroupedFastMask179UnitRows (r : Fin 84) :=
  ShiftMaskRow.select candidate21GroupedFastMask179UnitMasks r.val
private theorem candidate21GroupedFastMask179UnitCover :
    detFortySixShiftWord7FastUnitRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask179UnitMasks =
      detFortySixShiftWord7FastUnitRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask179UnitGood (r : Fin 84)
    (hr : candidate21GroupedFastMask179UnitGuard r = true) :
    candidate21GroupedFastMask179Local.localGood
        ((r.val : ℤ) - (4048 : ℤ) * (candidate21GroupedFastMask179UnitRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 84) (by decide) detFortySixShiftWord7.localGood
      (detFortySixShiftWord7.localGood_mod (P := 84) (by decide) (by decide))
      detFortySixShiftWord7FastUnitValues candidate21GroupedFastMask179UnitShiftCost
      candidate21GroupedFastMask179UnitMasks candidate21GroupedFastMask179UnitCover
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask179UnitShiftCost,
    candidate21GroupedFastMask179UnitRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 179 unit. -/
def candidate21GroupedFastMask179Unit :
    NaturalShiftCase candidate21GroupedFastMask179Matrix oneTwoThreeCrossTwentyThreeMatrix
      1 4048 84
    where
  period_pos := by decide
  change := candidate21GroupedFastMask179Embedding
  change_checked := candidate21GroupedFastMask179Embedding_checked
  rows := candidate21GroupedFastMask179UnitRows
  guard := candidate21GroupedFastMask179UnitGuard
  allowed := fun k ↦ k % 23 ≠ 0
  good := candidate21GroupedFastMask179Local.localGood
  good_mod :=
    candidate21GroupedFastMask179Local.localGood_mod (P := 84) (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [one_mul, oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask179Local.represents_unit_of_multiple_shift (c := 4048)
        (w := w) (by decide) h hg
  rows_checked := candidate21GroupedFastMask179UnitGood

/-- The packed integer data used for candidate 21 grouped fast mask 179 multiple guard. -/
def candidate21GroupedFastMask179MultipleGuard (r : Fin 1932) : Bool :=
  decide (r.val % 4 ≠ 0 ∧ r.val % 23 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 179 multiple masks. -/
def candidate21GroupedFastMask179MultipleMasks : List ShiftMaskRow :=
  [⟨0,
      freelyPackedNat%[0xa66ac04c868288ae04204e0a66ac00cc68,
        0x088ae04224e0a26a804cc48288ac04224e0a62ac04c868288ae04220e0a64ac0,
        0x0cc68088ae04224a08668804cc48288ae04224c0a42ac04cc68288ae00204e0a,
        0x66ac04cc68288aa04224a0a668c04cc68288ac04024e0a46ac04c868288ae002,
        0x24e0a66ac00cc280888a04224e0a66a8048c48288ae04024e0a62ac04cc68288,
        0xae04224e0a66ac04cc282888e04224a0a268c048c68288ae04224e0a46ac04cc,
        0x68288ae00220e0a64ac04cc68288aa04224e0826ac04cc68288ae04024c0a66a,
        0xc04cc68288ae04200e0a64ac04cc282888e04224e0866ac048c68288ac04224c]⟩,
    ⟨1,
      freelyPackedNat%[0x440800a8048040200280420440840ac0080,
        0x602002a0420040844a80080400002a0420400840880480402002a0420440a40a,
        0xc0080602002a0020460864a80080402002a0422400840880080402002c040044,
        0x0840a80080402002a0020440860a80080000000a0420440840a80480402002e0,
        0x400440840ac00c0602002a0420440844a80080002000a0420400800880080402,
        0x002a0420440840a800c0402002a0020040860a80080402002a0420440800a800,
        0x80402002e0400440a40a80080402002a0420060840a80080002000a042244084,
        0x0a8008040200280420440a40a800c0402002a0420460840a80080400002a0422]⟩,
    ⟨2,
      freelyPackedNat%[0xa0000042020284040428280a00000420202,
        0x84040008080a000004202228400040808080040042020280040408080a000004,
        0x2020284040408080a000004202228404040808084040042020284040428280a0,
        0x000042020284044408080a0000002020084040408080a0000042000284040408,
        0x080a0000040020284044408080a0000002022084040408080840400420002840,
        0x40408080a0000040020284040008080a0000042020284000408080a000004202,
        0x0280040408080a0000042020284044008080a0000002020084000408080a0000,
        0x042000280040408280a0000040020284040408080a0000042020284040408080]⟩,
    ⟨3,
      freelyPackedNat%[0x4000000000000000000000000000000,
        0x0000040000040400000000000200000000000000000000040000000400000000,
        0x0000000000000400000000000000000000000000000000000000000000002000,
        0x0000000000000000004000000000000020020020000000000000000000000000,
        0x0200000000200000000000000000000000000200000202000000040000000000,
        0x0000000000000002000000020400400400000000000000000000000000400000,
        0x0004000000020000000000000000004000004040000000020000020200000000,
        0x0000000040000000400000000200000002000000000000000000000200000000]⟩,
    ⟨4,
      freelyPackedNat%[0x800000200002400000800008000002000,
        0x0200000480000800000200002400004800008000202000024000008000080000,
        0x02000004000048000080000020000240000480000a0002020000240000480000,
        0x8000002000024000048000080000000004240000680000a00000200002400000,
        0x8000080000020000240000480000800000400042400004800008000002000024,
        0x000048000080000020000200000480000c0000060000240000480000a0000020,
        0x0002400004800008000002000000000048000080000000000240000480000800,
        0x0002000024000048000080000020000040000480000800000600002400004800]⟩,
    ⟨5,
      freelyPackedNat%[0x40000000000000000000000002000000000000000000000000000000000000,
        0x0000000000000004000000000000000000000000000000000000000000000000,
        0x0000000000000000000040000000000000000200000000000000000000000000,
        0x0000000000000000000000000000000000200000000000000000000200000000,
        0x0000000000000000000000000000004000000000000000000000000000000000,
        0x0000000000000000000000000004000000000000000020004000000000000000,
        0x0000000000000000000000000000000000000000000000000000000002000000]⟩,
    ⟨6,
      freelyPackedNat%[0x4000000000000000,
        0x0000000000000000000000000000000000240000000000000000040000000000,
        0x0000002000000000000000000000000000000002000000000000000000000000,
        0x0000000000000000000000000004000000000000000000000000000000000004,
        0x0000000000000000002000000000000040000000000000000200000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000040000000000000020000000000000004000000000000000000000,
        0x0000000000000200000000000000000200000000000000000000000000000000]⟩,
    ⟨7,
      freelyPackedNat%[0x40000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000020000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000200000,
        0x0000000000000000000000400000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000004000000000000,
        0x0000200000000000000000000000000000000000000000000000000000000000]⟩,
    ⟨8,
      freelyPackedNat%[
        0x20000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000400000000000000000,
        2 × 0x0000000000000000000000000000000000000000000000000000000000000000
  ]⟩]
private def candidate21GroupedFastMask179MultipleShiftCost (w : ℕ) :=
  176 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 179 multiple. -/
def candidate21GroupedFastMask179MultipleRows (r : Fin 1932) :=
  ShiftMaskRow.select candidate21GroupedFastMask179MultipleMasks r.val
private theorem candidate21GroupedFastMask179MultipleCover :
    detFortySixShiftWord7FastMultipleRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask179MultipleMasks =
      detFortySixShiftWord7FastMultipleRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask179MultipleGood (r : Fin 1932)
    (hr : candidate21GroupedFastMask179MultipleGuard r = true) :
    candidate21GroupedFastMask179Local.quotientGood
        ((r.val : ℤ) -
          (176 : ℤ) * (candidate21GroupedFastMask179MultipleRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 1932) (by decide) detFortySixShiftWord7.quotientGood
      (detFortySixShiftWord7.quotientGood_mod (P := 1932) (by decide) (by decide)
        (by decide))
      detFortySixShiftWord7FastMultipleValues
      candidate21GroupedFastMask179MultipleShiftCost
      candidate21GroupedFastMask179MultipleMasks
      candidate21GroupedFastMask179MultipleCover (by decide +kernel) r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask179MultipleShiftCost,
    candidate21GroupedFastMask179MultipleRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 179 multiple. -/
def candidate21GroupedFastMask179Multiple :
    NaturalShiftCase candidate21GroupedFastMask179Matrix oneTwoThreeCrossTwentyThreeMatrix
      23 176 1932
    where
  period_pos := by decide
  change := candidate21GroupedFastMask179Embedding
  change_checked := candidate21GroupedFastMask179Embedding_checked
  rows := candidate21GroupedFastMask179MultipleRows
  guard := candidate21GroupedFastMask179MultipleGuard
  allowed := fun _ ↦ True
  good := candidate21GroupedFastMask179Local.quotientGood
  good_mod :=
    candidate21GroupedFastMask179Local.quotientGood_mod (P := 1932) (by decide)
      (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask179Local.represents_quotient hg
  rows_checked := candidate21GroupedFastMask179MultipleGood

private def candidate21GroupedFastMask179Coeffs : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 23, 0, -2, -6, -3, -3, 16⟩

private def candidate21GroupedFastMask179UnitPoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x894604ca,
          0x448e93aea63adbb9a42201410883eb69ddaf7dfbeaa7aab9abeac06d4048048c],
        freelyPackedNat%[0x2eb782678,
          0xa662ad1b8550391638bbbb98babb4c3bc0be243aa2af10ef5d36ae2606686a6e],
        freelyPackedNat%[0xda8f0c9e,
          0x20866c9791dc90ccdec8ac3ea1db94a72877aeb0c1d9628f36d1848295c9be0e],
        freelyPackedNat%[0x1d6a3b480,
          0x340b1346c2c31f7080780eac8ac17f6113da2771d531d3541d1846d906a6dd8c],
        freelyPackedNat%[0x37eced232,
          0x36a3cad85849ed810cd9580a9320fe5a48981a83913e24043a4064fc2c044d60],
        freelyPackedNat%[0x1ce428cc,
          0xc8028a3ca8340000cfe072f1000273cf6624c00399ff5ecbc001eaecfbe90000],
        12554203470773361527671578846415332832204710888928069025792],
      []⟩,
    ⟨[freelyPackedNat%[0x44980020,
          0x884000040410411a004002200220000050040001002400010000208084060000],
        freelyPackedNat%[0x44dc006a,
          0xc8454401088105000000002002201082521482001438500504006068800e040c],
        freelyPackedNat%[0x441c0008,
          0xc044000500814400006000000000100042140201003c00000000406004080408],
        freelyPackedNat%[0x4000022,
          0x80414400089004180000000000001000020000000420000000006000840e0000],
        freelyPackedNat%[0x400060,
          0x0000000400814000006002000000000002100001100450040400602084060000],
        freelyPackedNat%[0x40180000,
          0x0001440104000000000000000000008010000000040000000000000000000000]],
      [freelyPackedNat%[0x33221fb15,
          0x333293aaa22a9aa05b9dfc9ef55feb698dab7dfaea83aab8abeb1f123bb1fb73],
        freelyPackedNat%[0x28b03c580,
          0x24983b7ad34ca865f68ad541dcca6515a1ea340ae943a552d3dc941571407be0],
        freelyPackedNat%[0x1021f90,
          0x368a13a0d3080880920c6582700d6a692ca35d2841c32de2d1bd02061251e9f2],
        freelyPackedNat%[0x3a022d705,
          0x1210a03873060061a2880d1591d1e10d09401d4222c121b003a013044ad04090],
        freelyPackedNat%[0x822ff11,
          0x01008820736ab2008e082d4e6c0101042dcb200200c02930200002005110b200],
        freelyPackedNat%[0x3a3010000,
          0x000031c2000000017117800000028c30800000006a00800000019d1300000000]]⟩,
    ⟨[freelyPackedNat%[0xcd5e8cfe,
          0xc4cd6d55ddd5745fa75323532bb134de7254c713d57d5d565dd4ecedc44e1ccc],
        freelyPackedNat%[0x1008080,
          0x000000510845144602420201008114de7054c110003008020000c4ad64481884],
        freelyPackedNat%[0x8888092,
          0x8c0010000040010010001020100141010501124041340c03400048000884c000],
        freelyPackedNat%[0x4000,
          0x0000000000000000004000000001000000000000000000000000000000000000],
        231584178474632390847141970017375815706542627787272697910660975629946819969024],
      []⟩,
    ⟨[], [13479973333578384888415239321226532031189785479695157529923188424768]⟩⟩
private def candidate21GroupedFastMask179UnitValues : BitPlane.Words :=
  [7067388259113512209926248456337821700946365249402954296154677445102927872,
    freelyPackedNat%[0x3ffffffff,
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
    freelyPackedNat%[0x2aaaaaaaa,
      0xaaa9555555555556aaaaaaaaaaa9555555555555555555555554aaaaaaaaaaaa],
    freelyPackedNat%[0xcccccccc,
      0xcccd99999999999b33333333333199999999999a666666666666cccccccccccc],
    freelyPackedNat%[0x25a5a5a5a,
      0x5a5b4b4b4b4b4b4a969696969694b4b4b4b4b4b52d2d2d2d2d2c5a5a5a5a5a5a],
    freelyPackedNat%[0x36c936c93,
      0x6c926d926d926d90db24db24db2526d926d926d9b649b649b648936c936c936c],
    freelyPackedNat%[0x125b6da49,
      0x25b524b6db4924b5b692496db690924b6db4924b6d2492db6d25b6da4925b6da],
    freelyPackedNat%[0x24924936d,
      0xb6da4924926db6dadb24924924dadb6db6d9249249b6db6db64924936db6db6c],
    freelyPackedNat%[0x38e38e38e,
      0x38e38e38e38e38e31c38e38e38e31c71c71e38e38e38e38e3871c71c71c71c70],
    freelyPackedNat%[0x3f03f03f0,
      0x3f03f03f03f03f03e03f03f03f03e07e07e03f03f03f03f03f81f81f81f81f80],
    freelyPackedNat%[0x3ffc003ff,
      0xc003ffc003ffc003ffc003ffc003ff8007ffc003ffc003ffc001ffe001ffe000],
    freelyPackedNat%[0x3fffffc00,
      0x0003fffffc000003fffffc000003fffff8000003fffffc000001fffffe000000]]
private def candidate21GroupedFastMask179UnitEdges : ℕ :=
  freelyPackedNat%[0x1ffffffff,
    0xfffdfffffffffffdfffffffffffdfffffffffffdfffffffffffeffffffffffff]
private def candidate21GroupedFastMask179UnitStep : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate21GroupedFastMask179UnitStartPacked : Array ℕ :=
  #[2402953008077713729905888138586849565395428851951402483712,
    3255908798985470978664214867806660779873140736, 292560062325913503636914176]
private def candidate21GroupedFastMask179UnitStart (r : Fin 84) : ℕ :=
  ((candidate21GroupedFastMask179UnitStartPacked.getD (r.val / 32) 0) >>>
      (8 * (r.val % 32))) %
    256

private theorem candidate21GroupedFastMask179UnitNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask179Coeffs
            candidate21GroupedFastMask179UnitPoints).check
        ⟨candidate21GroupedFastMask179UnitValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask179UnitSteps :
    BitPlane.stepCheck candidate21GroupedFastMask179UnitValues
        candidate21GroupedFastMask179UnitEdges candidate21GroupedFastMask179UnitStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask179UnitActive : List ℕ :=
  [2, 11, 23, 50, 71, 74]
private def candidate21GroupedFastMask179UnitActiveMask : ℕ :=
  0x4800004000000800804
private def candidate21GroupedFastMask179UnitR (r : Fin 84) :=
  BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask179Unit.cost r) r.val
    (candidate21GroupedFastMask179UnitStart r) candidate21GroupedFastMask179UnitEdges
    candidate21GroupedFastMask179UnitValues
private theorem candidate21GroupedFastMask179UnitRanges (r : Fin 84)
    (hg : candidate21GroupedFastMask179Unit.guard r = true) :
    BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask179Unit.cost r) r.val
        (candidate21GroupedFastMask179UnitStart r) candidate21GroupedFastMask179UnitEdges
        candidate21GroupedFastMask179UnitValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask179UnitShiftCost
      candidate21GroupedFastMask179UnitMasks candidate21GroupedFastMask179UnitCover
      candidate21GroupedFastMask179UnitActive candidate21GroupedFastMask179UnitActiveMask
      (by decide +kernel) (by decide +kernel) candidate21GroupedFastMask179UnitR _
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask179Unit.cost v = 0 ∨
      candidate21GroupedFastMask179Unit.cost v < v.val at hv
  simp only [candidate21GroupedFastMask179UnitR, BitPlane.rangeCheck, ite_eq_left hv]

private def candidate21GroupedFastMask179MultiplePoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0xb65bc3f546dfeb15d3de63d1ea5eab71ba09f5ebc178b845f,
          0x70e3704d3da4ae1e14d8ad63521258129edd7e1d9e95ebf9ace741e67e31edae],
        freelyPackedNat%[0x3eab738815df0a488eec346467f7259b9bd4cb6e8fbbac81a,
          0x9f1ff9ddba5eb2f4aef13edf38d883443ce438d6b5f42fdf8d502d7f30dbbca8],
        freelyPackedNat%[0xfc67a389cac1f96d245d09553ad8df0f0a26b9141e08ae16,
          0xcb2ed87991c0ef8f84aedfc959fe45c36b4a2a80a4ee7560c064d850cf01c3b0],
        freelyPackedNat%[0x67f6cb8c30051f8aa005305c5fb4c762465914a95ba06eab7,
          0x119ce6152615a49a7ae20f944ea0813078fba027739d940f49e3f68025d6a2bc],
        freelyPackedNat%[0xfad64e857c374429b049b25e7f4e9274b9a48088543be97fb,
          0x44fb1b425590488f5abef7df771dd079102853487262e370f41c41104d3f3400],
        freelyPackedNat%[0x63e6e47d7cd0cfc14fabc8a18240d362d7ac112a5ffbc9ded,
          0x2c66e76d6e6d1770cc00b8687004aae18063b08da6dbf77e1febb6cf9028c000],
        freelyPackedNat%[0xc029174b8024001970f80ac007e192119ea4b1a11ff3f3dff,
          0x7ff5fe0d727debbf77ba0f35a9d1df7cff9f4e3a5900080500140100800000a0],
        freelyPackedNat%[0xa38fe5247cb9d7ea8f07f41d780aa8a890f69effd5402d051,
          0x8a082ba0040808008441002801304a60908b428a5020080100140100800840a0],
        freelyPackedNat%[0xc101812030208000000070201e100410000200c00000e000,
          0x0000014000000003000190000600000000008004000000060000000000008000]],
      [freelyPackedNat%[0x200400000,
          0x0000000000000000000000000000000000000000000000000000000000000000],
        freelyPackedNat%[0x200400000,
          0x0000000000000000000000000000000000000000000000000000000000000000]]⟩,
    ⟨[freelyPackedNat%[0x12010002d1511004002f100100a90500a2440561c4401a,
          0x1050260010000120400000020800000212a5024407120800840010800a20a000],
        freelyPackedNat%[0x1201000000c10000000a300100a800002044042800428b,
          0x0830040050000002000401020801000302a0004006220000000002004320a010],
        freelyPackedNat%[0x4400204800a151002052006001100e91040a0940040200018,
          0x0830040010281000482044020805001092a00640014010080400122002020080],
        freelyPackedNat%[0x420020808880900201220e041800c0100080100100e00200,
          0x00b4260050110020080000220805100301a0805000401012000002a040000280],
        freelyPackedNat%[0x4431025800ac1810000220d001900211000a0d4042860420a,
          0x28c4640100000802682101220000001203a584000362100a150002200a200080],
        freelyPackedNat%[0x443002480c8440112050002001100e9150000100469900002,
          0x28a0020010380002280040020804040310808244043000008000000000000000],
        freelyPackedNat%[0x40202240000d1011205022e201a0041044082000400400211,
          0x1010000000001802000400000020000000010000002008000000000000000000],
        freelyPackedNat%[0x1800040000000020000190000000000400000800000,
          0x0020000000000000000040000020001000010000000000000000000000200000],
        13803492693581127574869511724554050904902217944340773110325048447598592],
      [freelyPackedNat%[0xa844dda681120064df019908a24d4168093590aba80033920,
          0x830319b20dc4604591dab2d0c592abec445878a96804624142fc440cb4dc5c42],
        freelyPackedNat%[0x89840486400002049e859008960921062011c201a12031820,
          0x840089a0abc0808802d8829c74822b80204a38a0f88922a002d8a51200441c22],
        freelyPackedNat%[0xb104cd857052204244095d04b205a06c83908200a86000844,
          0x470090c0210266dd838a02d4e65a28802c026183b88da7a52871a5138084194e],
        freelyPackedNat%[0x294e5d230000002299040d00ba4d504801b18022a140b9420,
          0x430308e68cc26088028ab090e39a80c8044a000a608d02044235404ca4004960],
        freelyPackedNat%[0x3288580343020040820c1c040e092020290180a4284089000,
          0x460191f423c0a0998708a8c1178a610064024102408d44054a92411020c84000],
        freelyPackedNat%[0x2a861407621002c0dda40108a247e12e82a4402d094000904,
          0x410111ea8480c044911020c8d55a608400427183800000852000080000000000],
        freelyPackedNat%[0x10084220100802e50a80c00844451662901d083200030000,
          0x020208b00c020400800000080200804000020088000000000000000000084000],
        freelyPackedNat%[0x184019818240200c000110000000000002000002000000000,
          0x0008008281002050004008002400806000020008000000004000000020000000],
        43556142965880123323311949751266331066368]⟩,
    ⟨[freelyPackedNat%[0x2046452441400a449484c90a8e002118290140a08120a1a21,
          0x823318362dc4e00985d8a1815980890068183080f48541a006720342c0545906],
        freelyPackedNat%[0x800001280000d803690ad0864002000444101840548000011,
          0x888800014422088008204610024022129040cc310c3410c118a8148412224480],
        freelyPackedNat%[0x8000200400800100010400042020800000000000200,
          0x0210000001800800c000000000000000000000200544000004000000c008a000],
        freelyPackedNat%[0x200800000000000000003000010000000000000,
          0x0020000000000001400000000800000020000000010400000000000000004000],
        freelyPackedNat%[0x10000200800800080020400002020000000000000001,
          0x80300000018000004000000000000000000000000100000000000200c0004000],
        freelyPackedNat%[0x2000001000000000000000000,
          0x0300000000000001000000000000000000000000040000000000000000000000]],
      [freelyPackedNat%[0x980000042000020000000000000000008000004000000,
          0x400000800000001200000040040200c000030008000020000000000000800020],
        freelyPackedNat%[0x5608804000020000000000000014020000000000000240000,
          0x0000000000081120000008002036400000000000000000000001400020800000],
        freelyPackedNat%[0x400000100000100000000000000000002040000080000400,
          0x0000000000000000000000002000000000000000000004000000000000000000],
        20282409603651670423947251286016]⟩,
    ⟨[freelyPackedNat%[0x10020000080000260001e100410000200e00000e000,
          0x000003400000000000010000000000c000000008000000040000000000000000],
        freelyPackedNat%[0x18000204000000000600002000000000200000000e000,
          0x0000000000000002000100000000000000030000000000000000000000000000],
        freelyPackedNat%[0x800000200000000000000000000000000000000000000000,
          0x0000008000000000000000000400000000000000000000000000000000000000]],
      [freelyPackedNat%[0xf7ffe66dfddbf3f77ffe59fcda1eff8edffedff1fffff1dfe,
          0x7ccffc3ffe7ffffc3ffefefff3ffff3fdffcfff7fafbff7bfbfffdff3fff1fff]]⟩⟩
private def candidate21GroupedFastMask179MultipleValues : BitPlane.Words :=
  [freelyPackedNat%[0xe1e3c1bc785f239ff3e447d7bffc3f761cc9feffe1ffb029a,
      0x5c4fb004ff9fb09c3efde04f707f0c033fdffb0f9efd7f6795e6ebd73f32ef37],
    freelyPackedNat%[0x7e7cffdfbfafddeefd7bbfffe7ffd7f9ffff39fffe1f7ff65,
      0xb3ff7ffb09ff7f63e9fbffb0cffefffee13ff7ff6546dedfff595e2dfafffacb],
    freelyPackedNat%[0xd535b4aa8abab4abea296aad10ad5aa4966bab554cdb557b3,
      0x7594a6a2451b5bb57b255524255656af77654a454c2c3a4acf2cf8bc55a6a699],
    freelyPackedNat%[0x597f4750e32ca5fdd5820cc932ce794b27850c96088e99c3b,
      0xa61a3b33a7d161c25daf84c5499d87ca5c4a63a9723f715b16f12d4b93443110],
    freelyPackedNat%[0x1a297309ed1d233aa64f1a68e5a719a372549a7d25b68b3eb,
      0x1146a96d6cc7e82ed51b4c1324b2bd5832ead5645598d906beb45cc5751375b3],
    freelyPackedNat%[0x6c519a12d2163633878dd36d5cce65cd8756d459af459dad2,
      0x2925be46a144fcd49126696b8e99da6ba66c8ea68296bc2b5b81eeab606bbc1e],
    freelyPackedNat%[0xd124a2236b88869caca623a168f3b37bc498e161b67561b1e,
      0x413ab0770e750d1ce1567371f75a038c3c60ef08e4eb2dc46cc6888d89f2d9da],
    freelyPackedNat%[0xaa90a9355ed5401aeef8d13001aaa3aeaa4393e4954fa4d4d,
      0x7b95152d52d058b663d4ca2be28fa9a6abc6555aa812398accecce2eadab5ebc],
    freelyPackedNat%[0x810a6b35dfbf3e750018f43819bb39fbaf776dc6ab1dc1a1,
      0x74c1c0e818618915f859dbaa263c8b98bcce27e6ff3c3609b0fb0fcf51d4df40],
    freelyPackedNat%[0x43462ada6d158acb98b0d27e0d2d3a2d2fa35c56d2d6291af,
      0x8ad6294d657621ba85e093fc04d0c12fd07b457b501fc80abf140ef0a1d760a0],
    freelyPackedNat%[0x879727f68ce3f4f81f3e317df09f4390bd5834fda85fd4e01,
      0x0affd4d0057fd61185bfb42825cfb46090f53806503ff7f600140fff5e00c0a0],
    freelyPackedNat%[0xf017c0120ff800f7e03fc880007efc01bfffcb0c005ff3ffe,
      0xf50003c0057fffec7a01902823ff7f1f6f03000e503ffff9ffebf0000000c0a0],
    freelyPackedNat%[0x407eae4f10208fbffc1150200af7fded2a494a95517dafae,
      0xf5d7d69d7f8828528440d80002efb5af6f75bd7bffe0080540140100a0288000],
    freelyPackedNat%[0xf3e81812030608f7fffeccfdfe61004192a4b4ab555ff9fff,
      0xfffffdbffaf7d7ae7bbfb7d7de208060000080065020080340140100a02840a0],
    freelyPackedNat%[0x4100d1b020400fbfffeeefdff4e7f9effffdffdffe82d051,
      0x0a282922850828508440d8282330cab0908ac284000000020000000000008000],
    freelyPackedNat%[0xf3effaf6fefdf708000022000121004192a4b4ab55482b051,
      0x0a282b62850828518440482821104a90908a42825020080140140100a02840a0],
    freelyPackedNat%[0x4100d1b0306080c0001330201b1806100002002000002000,
      0x0000024000000001000090000220802000008004000000020000000000008000],
    freelyPackedNat%[0x8001000000000000000040001c000000000000c00000c000,
      0x000003800000000200010000040000c000030008000000040000000000000000]]
private def candidate21GroupedFastMask179MultipleEdges : ℕ :=
  freelyPackedNat%[0x6080e8d8183040600009b8100f8c030c9525a57aaa417828,
    0x851415f142841429c220ec14139865784845e14728100403a00a008050146050]
private def candidate21GroupedFastMask179MultipleStep : List Bool :=
  [false, false, true, false, true, false, false, true, true, false, true, true, false,
    true, false, true]

private def candidate21GroupedFastMask179MultipleStartPacked : Array ℕ :=
  #[freelyPackedNat%[0x40000,
      0x0000001a000003016000500012000401800000200c0000010000200000000000],
    freelyPackedNat%[0x10800400,
      0x00007838000000036000d00000000000032000c05c0000000582800000482200],
    637281969232683777851325804975919560137469375200810799367722160782922499072,
    freelyPackedNat%[0xf4780,
      0x0000ec7400000000000000e470001b8006c001a8cc0000188c00000178005c00],
    freelyPackedNat%[0x2813c9c0,
      0x02680098000000094000000092002411c0000000008c002291000000010c7e00],
    freelyPackedNat%[0x2c960000,
      0x00000000002b800ac000000000002a000000029800a400001440000000000000],
    freelyPackedNat%[0x1a8d00,
      0x000198000000194000000000000000190000000000c0002f97400002d800b400],
    3230017290298074870494630152066619296639898477865057298227741569170014208,
    freelyPackedNat%[0x3d800000,
      0x03d00000000000000003c800f0000000000003b0000000000000000000000000],
    freelyPackedNat%[0x48234000,
      0x00023114000022000000020c0000000000000002090200000000000401f8fa00],
    60661911170778595598940340562300581089212006344390540494184960,
    freelyPackedNat%[0x53290000,
      0x05100000005080000000000000005027d3c000000000004e26c0000000000000],
    freelyPackedNat%[0x1660,
      0x0590000000002c55a00002a80000002a40000002a000000029c0000000000000],
    1075665205075574953888316054460923683882218484137984,
    2818259103288567990546394391117502045636587892803475814391820385331559006208,
    11215380390965086841994425653440109422332848151280556984387690137911296,
    freelyPackedNat%[0x6c801ae0,
      0x000000000000358000000000000000354000000001a80000001a40000001a200],
    freelyPackedNat%[0x38c000,
      0x00000000007138000006f00000006e80000000000000006e001b600000000000],
    freelyPackedNat%[0x1e20,
      0x000000000000001e000778000000003b9d800003a80000003900000000000000],
    3540540661932784898443730279301215840903799294157402129409431209870930076672,
    7288244142210835360319827856190935583090509506488019741622824693168207872,
    freelyPackedNat%[0x22c0,
      0x0000022a000000000000000228008980000000044a20000042c00000042a1200],
    57798347575907362230693292537326936487518597280379492700120035328,
    24245118822489425454059901091296988626944,
    15960288427181508334067563444300148199062368364029742098274000131850240,
    16337727680293288616507972472094338309049588660358607438491561800913920,
    freelyPackedNat%[0x4e0000,
      0x0000000000000000000000026e00000000000004d66800990000000000000000],
    freelyPackedNat%[0x508000,
      0x0000000000005067e00000000000000000000000027c00004f00000000027400],
    14155746463911040080076383669161557596569600,
    freelyPackedNat%[0x2980,
      0x00052c00000000290000000000000000000000000000000051c0000a30000000],
    262068997456196109743512885542059346694886794849697077919744,
    freelyPackedNat%[0xa8800000,
      0x000002a000000000000000000000000000000a78000000000000000000000000],
    18440603657322505892631159309473695752851918650035556797057958708510720,
    57987571316946278067684218618578468864,
    freelyPackedNat%[0x58ac20,
      0x0b00000000000000000000000000000000000000000000af802bc00000000000],
    freelyPackedNat%[0x2d40,
      0x0005a4000000002d0000059ecc0000000000000002c80000002c600000000000],
    2145484403601765483923010212107648513075689809772544,
    10352619597263030708545667107354666989533144895926163208278729725300441088,
    4304579073187717491840006049416890429916575694848,
    freelyPackedNat%[0xbd800000,
      0x000000000000000000000000000000000000000000000000002f400000000000],
    153462584367125760903913019196227659074897393678380371181305856,
    63802944271806996945683384179821117440,
    5484314156070825333621756514575696426322651411052637583145308516729498042880,
    2297480590958187430041200899768281209395527735773696,
    freelyPackedNat%[0x3180,
      0x0000000000000000000000000000000000000000031600006280000000000000],
    81658163657064849841940345684408518809768267332066400718674722816,
    34198378130213436939543295156941451952128,
    21945396587060620792858950280833979368340635559948026013832825172393984,
    1221207384127505184004307787260402630696182737990057984,
    freelyPackedNat%[0x678000,
      0x00000000000000000000000000000000000000066c0000cd0000000006640000],
    freelyPackedNat%[0x3420,
      0x0000000000000034000000000000000000000000000000000000000000033e00],
    331117118991124172665398942721471732226284586668147148324864,
    freelyPackedNat%[0x3640,
      0x0006c40000006b40000000035600000000000000000000006a80000d48000000],
    4966821970616740386082835173684243074611958251520,
    freelyPackedNat%[0xda800000,
      0x0000000000000000000000000000000000000da0000000000000000000000000],
    23778673136788314656320490047481653888590557007492563495994898028953600,
    73439846767116601977935340080489037824,
    freelyPackedNat%[0x6f4000,
      0x0de0000000000000000000000000000000000000000000dd8000000000000000],
    352302337517588391967261710798533497831323870543975054049280,
    1088033237653166257235558400, 60532195328]
private def candidate21GroupedFastMask179MultipleStart (r : Fin 1932) : ℕ :=
  ((candidate21GroupedFastMask179MultipleStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask179MultipleNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask179Coeffs
            candidate21GroupedFastMask179MultiplePoints).check
        ⟨candidate21GroupedFastMask179MultipleValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask179MultipleSteps :
    BitPlane.stepCheck candidate21GroupedFastMask179MultipleValues
        candidate21GroupedFastMask179MultipleEdges
        candidate21GroupedFastMask179MultipleStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask179MultipleActivePart0 : List ℕ :=
  [1, 5, 7, 10, 11, 14, 15, 17, 19, 21, 22, 25, 30, 33, 34, 37, 38, 42, 43, 45, 51, 53,
    57, 58, 61, 63, 65, 66, 67, 74, 79, 83, 85, 86, 89, 90, 91, 97, 99, 102, 103, 106,
    107, 109, 111, 113, 114, 121, 122, 125, 126, 129, 130, 134, 135, 137, 142, 143, 145,
    149, 153, 155, 157, 158]
private def candidate21GroupedFastMask179MultipleActivePart1 : List ℕ :=
  [159, 166, 169, 171, 175, 181, 183, 190, 191, 193, 195, 198, 199, 201, 206, 214, 218,
    221, 222, 227, 229, 237, 241, 245, 250, 267, 273, 275, 283, 287, 289, 290, 291, 297,
    298, 306, 310, 313, 314, 318, 319, 321, 329, 333, 337, 342, 358, 359, 365, 366, 367,
    375, 379, 382, 383, 390, 394, 398, 402, 405, 406, 411, 413, 421]
private def candidate21GroupedFastMask179MultipleActivePart2 : List ℕ :=
  [425, 429, 434, 451, 457, 459, 465, 466, 467, 471, 474, 475, 482, 490, 494, 497, 498,
    503, 505, 513, 517, 521, 526, 534, 541, 543, 549, 551, 559, 563, 566, 567, 574, 582,
    586, 589, 590, 595, 597, 605, 609, 610, 613, 618, 634, 635, 641, 642, 643, 646, 651,
    654, 655, 658, 659, 666, 673, 674, 678, 681, 682, 687, 689, 697]
private def candidate21GroupedFastMask179MultipleActivePart3 : List ℕ :=
  [701, 705, 727, 747, 750, 770, 773, 789, 793, 801, 810, 819, 825, 839, 841, 842, 849,
    862, 865, 870, 873, 885, 886, 894, 911, 931, 934, 949, 954, 957, 977, 981, 1003, 1017,
    1023, 1026, 1046, 1049, 1065, 1069, 1093, 1095, 1115, 1117, 1118, 1125, 1129, 1137,
    1138, 1141, 1146, 1149, 1161, 1170, 1187, 1198, 1206, 1207, 1210, 1230, 1233, 1253,
    1279, 1293]
private def candidate21GroupedFastMask179MultipleActivePart4 : List ℕ :=
  [1299, 1302, 1322, 1325, 1345, 1353, 1369, 1371, 1377, 1391, 1394, 1414, 1417, 1437,
    1463, 1474, 1482, 1483, 1486, 1506, 1509, 1529, 1555, 1570, 1575, 1578, 1598, 1601,
    1621, 1629, 1647, 1650, 1653, 1667, 1670, 1681, 1686, 1690, 1693, 1713, 1739, 1759,
    1762, 1782, 1785, 1805, 1831, 1851, 1854, 1874, 1877, 1897, 1923]
private def candidate21GroupedFastMask179MultipleActive : List ℕ :=
  candidate21GroupedFastMask179MultipleActivePart0 ++
          candidate21GroupedFastMask179MultipleActivePart1 ++
        candidate21GroupedFastMask179MultipleActivePart2 ++
      candidate21GroupedFastMask179MultipleActivePart3 ++
    candidate21GroupedFastMask179MultipleActivePart4
private def candidate21GroupedFastMask179MultipleActiveMask : ℕ :=
  freelyPackedNat%[0x800000200002400004800008000002000,
    0x0240000480000800000200002442004800248000202000024000048400080000,
    0x0200002400004c040080000020000240000480020a0002020000240000482000,
    0x800000200002400004c040080004020024260220680000a00000220002400004,
    0x8200080000220000242000480000800040600242400206800208040202200024,
    0x000048000080000222028646040cc84e0c0004262028644040c880a0a0404222,
    0x028644040c8e0a080004222028644440c880e0c000422202c644060e880a0800,
    0x04222028644042cac0a08a40ea22c2c66606acca0e68840ea6282c66426acca2]
private def candidate21GroupedFastMask179MultipleR (r : Fin 1932) :=
  BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask179Multiple.cost r) r.val
    (candidate21GroupedFastMask179MultipleStart r)
    candidate21GroupedFastMask179MultipleEdges candidate21GroupedFastMask179MultipleValues
private def candidate21GroupedFastMask179MultipleActiveTest (i : ℕ) : Bool :=
  if h : i < 1932 then candidate21GroupedFastMask179MultipleR ⟨i, h⟩ else true
private theorem candidate21GroupedFastMask179MultipleActivePart0Valid :
    candidate21GroupedFastMask179MultipleActivePart0.all
        candidate21GroupedFastMask179MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask179MultipleActivePart1Valid :
    candidate21GroupedFastMask179MultipleActivePart1.all
        candidate21GroupedFastMask179MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask179MultipleActivePart2Valid :
    candidate21GroupedFastMask179MultipleActivePart2.all
        candidate21GroupedFastMask179MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask179MultipleActivePart3Valid :
    candidate21GroupedFastMask179MultipleActivePart3.all
        candidate21GroupedFastMask179MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask179MultipleActivePart4Valid :
    candidate21GroupedFastMask179MultipleActivePart4.all
        candidate21GroupedFastMask179MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask179MultipleActiveValid :
    candidate21GroupedFastMask179MultipleActive.all
        candidate21GroupedFastMask179MultipleActiveTest =
      true :=
  by
  simp only [candidate21GroupedFastMask179MultipleActive, List.all_append,
    candidate21GroupedFastMask179MultipleActivePart0Valid,
    candidate21GroupedFastMask179MultipleActivePart1Valid,
    candidate21GroupedFastMask179MultipleActivePart2Valid,
    candidate21GroupedFastMask179MultipleActivePart3Valid,
    candidate21GroupedFastMask179MultipleActivePart4Valid, Bool.true_and]
private theorem candidate21GroupedFastMask179MultipleRanges (r : Fin 1932)
    (hg : candidate21GroupedFastMask179Multiple.guard r = true) :
    BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask179Multiple.cost r) r.val
        (candidate21GroupedFastMask179MultipleStart r)
        candidate21GroupedFastMask179MultipleEdges
        candidate21GroupedFastMask179MultipleValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask179MultipleShiftCost
      candidate21GroupedFastMask179MultipleMasks
      candidate21GroupedFastMask179MultipleCover
      candidate21GroupedFastMask179MultipleActive
      candidate21GroupedFastMask179MultipleActiveMask (by decide +kernel)
      (by decide +kernel) candidate21GroupedFastMask179MultipleR _
      candidate21GroupedFastMask179MultipleActiveValid r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask179Multiple.cost v = 0 ∨
      candidate21GroupedFastMask179Multiple.cost v < v.val at hv
  simp only [candidate21GroupedFastMask179MultipleR, BitPlane.rangeCheck, ite_eq_left hv]

theorem candidate21GroupedFastMask179_universal :
    Universal candidate21GroupedFastMask179Matrix.toQuadraticForm' := by
  apply universal_iff_squarefree_representation.mpr
  intro n hn hs
  have hn4 : n % 4 ≠ 0 := by
    have hd := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
    exact fun h ↦ hd (by simpa using Nat.dvd_of_mod_eq_zero h)
  by_cases p : n % 23 = 0
  · let k := n / 23
    have heq : 23*k = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero p)
    have hk : 0 < k := by omega
    have hk4 : k % 4 ≠ 0 := by omega
    have hk23 : k % 23 ≠ 0 := by
      have hd := Nat.squarefree_iff_prime_squarefree.mp hs 23 (by decide)
      intro hz; apply hd
      obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hz
      exact ⟨j, by rw [← heq, hj]; ring⟩
    have hRep := candidate21GroupedFastMask179Multiple.represents_of_bitplane_initials
        candidate21GroupedFastMask179Coeffs (by decide +kernel)
        candidate21GroupedFastMask179MultiplePoints candidate21GroupedFastMask179MultipleValues
        candidate21GroupedFastMask179MultipleEdges candidate21GroupedFastMask179MultipleStep
        candidate21GroupedFastMask179MultipleStart candidate21GroupedFastMask179MultipleNumbers
        candidate21GroupedFastMask179MultipleSteps (by decide +kernel)
        candidate21GroupedFastMask179MultipleRanges (n := k) hk (by trivial) (by
          apply decide_eq_true
          change (k % 1932) % 4 ≠ 0 ∧ (k % 1932) % 23 ≠ 0
          simpa only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 1932),
            Nat.mod_mod_of_dvd k (by decide : 23 ∣ 1932)] using And.intro hk4 hk23)
    simpa only [heq] using hRep
  · have hRep := candidate21GroupedFastMask179Unit.represents_of_bitplane_initials
        candidate21GroupedFastMask179Coeffs (by decide +kernel)
        candidate21GroupedFastMask179UnitPoints candidate21GroupedFastMask179UnitValues
        candidate21GroupedFastMask179UnitEdges candidate21GroupedFastMask179UnitStep
        candidate21GroupedFastMask179UnitStart candidate21GroupedFastMask179UnitNumbers
        candidate21GroupedFastMask179UnitSteps (by decide +kernel)
        candidate21GroupedFastMask179UnitRanges (n := n) hn (p) (by
          apply decide_eq_true
          change (n % 84) % 4 ≠ 0
          simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 84)] using hn4)
    simpa only [one_mul] using hRep

theorem candidate21GroupedFastMask179_target_universal :
    Universal (candidate21FullUpgradeQuadTarget 179).toQuadraticForm' :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := candidate21FullUpgradeQuadTarget 179) (B :=
      candidate21GroupedFastMask179Matrix) (by decide +kernel)
  rw [he]
  exact candidate21GroupedFastMask179_universal

/-- The integral matrix for the candidate 21 grouped fast mask 194 computation. -/
def candidate21GroupedFastMask194Matrix : ShiftQuaternary :=
  ![![1, 0, -2, -6], ![0, 2, -3, -3], ![0, 0, 5, 1], ![0, 0, 0, 23]]

/-- The packed integer data used for candidate 21 grouped fast mask 194 embedding. -/
def candidate21GroupedFastMask194Embedding : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 98], ![0, 1, 1, 39], ![0, 0, 1, 29], ![0, 0, 0, 23]]

theorem candidate21GroupedFastMask194Embedding_checked :
    matrixSubformCheck candidate21GroupedFastMask194Matrix
        (scaledTernaryPlusMatrix oneTwoThreeCrossTwentyThreeMatrix 1 4393)
        candidate21GroupedFastMask194Embedding =
      true :=
  by decide +kernel

/-- The packed integer data used for candidate 21 grouped fast mask 194 local. -/
abbrev candidate21GroupedFastMask194Local :=
  detFortySixShiftWord7

/-- The packed integer data used for candidate 21 grouped fast mask 194 unit guard. -/
def candidate21GroupedFastMask194UnitGuard (r : Fin 84) : Bool :=
  decide (r.val % 4 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 194 unit masks. -/
def candidate21GroupedFastMask194UnitMasks : List ShiftMaskRow :=
  [⟨0, 0xeea6eeeeaeeeeee6ee6ea⟩, ⟨1, 0x4800004000000800804⟩]
private def candidate21GroupedFastMask194UnitShiftCost (w : ℕ) :=
  4393 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 194 unit. -/
def candidate21GroupedFastMask194UnitRows (r : Fin 84) :=
  ShiftMaskRow.select candidate21GroupedFastMask194UnitMasks r.val
private theorem candidate21GroupedFastMask194UnitCover :
    detFortySixShiftWord7FastUnitRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask194UnitMasks =
      detFortySixShiftWord7FastUnitRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask194UnitGood (r : Fin 84)
    (hr : candidate21GroupedFastMask194UnitGuard r = true) :
    candidate21GroupedFastMask194Local.localGood
        ((r.val : ℤ) - (4393 : ℤ) * (candidate21GroupedFastMask194UnitRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 84) (by decide) detFortySixShiftWord7.localGood
      (detFortySixShiftWord7.localGood_mod (P := 84) (by decide) (by decide))
      detFortySixShiftWord7FastUnitValues candidate21GroupedFastMask194UnitShiftCost
      candidate21GroupedFastMask194UnitMasks candidate21GroupedFastMask194UnitCover
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask194UnitShiftCost,
    candidate21GroupedFastMask194UnitRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 194 unit. -/
def candidate21GroupedFastMask194Unit :
    NaturalShiftCase candidate21GroupedFastMask194Matrix oneTwoThreeCrossTwentyThreeMatrix
      1 4393 84
    where
  period_pos := by decide
  change := candidate21GroupedFastMask194Embedding
  change_checked := candidate21GroupedFastMask194Embedding_checked
  rows := candidate21GroupedFastMask194UnitRows
  guard := candidate21GroupedFastMask194UnitGuard
  allowed := fun k ↦ k % 23 ≠ 0
  good := candidate21GroupedFastMask194Local.localGood
  good_mod :=
    candidate21GroupedFastMask194Local.localGood_mod (P := 84) (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [one_mul, oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask194Local.represents_unit_of_multiple_shift (c := 4393)
        (w := w) (by decide) h hg
  rows_checked := candidate21GroupedFastMask194UnitGood

/-- The packed integer data used for candidate 21 grouped fast mask 194 multiple guard. -/
def candidate21GroupedFastMask194MultipleGuard (r : Fin 1932) : Bool :=
  decide (r.val % 4 ≠ 0 ∧ r.val % 23 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 194 multiple masks. -/
def candidate21GroupedFastMask194MultipleMasks : List ShiftMaskRow :=
  [⟨0,
      freelyPackedNat%[0xa66ac04c868288ae04204e0a66ac00cc68,
        0x088ae04224e0a26a804cc48288ac04224e0a62ac04c868288ae04220e0a64ac0,
        0x0cc68088ae04224a08668804cc48288ae04224c0a42ac04cc68288ae00204e0a,
        0x66ac04cc68288aa04224a0a668c04cc68288ac04024e0a46ac04c868288ae002,
        0x24e0a66ac00cc280888a04224e0a66a8048c48288ae04024e0a62ac04cc68288,
        0xae04224e0a66ac04cc282888e04224a0a268c048c68288ae04224e0a46ac04cc,
        0x68288ae00220e0a64ac04cc68288aa04224e0826ac04cc68288ae04024c0a66a,
        0xc04cc68288ae04200e0a64ac04cc282888e04224e0866ac048c68288ac04224c]⟩,
    ⟨1,
      freelyPackedNat%[0x800622400c4600088e00200800642000,
        0xc4600088c00204800622000c4602088c00200c00622400c4600088c00200a006,
        0x62000c4600088c04220800622000c4400088c00200c00622000c4600088e0020,
        0x0800602000c4600088c04200800620000c440208ac00200800422400c4600088,
        0xc00200800662000c4600088c00200800620000c460008ac00000c00422000c46,
        0x00088c00200800622000c4600088c04204800622000c4400088c000008006220,
        0x00c4600088c00200a00622000c4600088c00224800620000c460008ac0020080,
        0x0422000c4600088e00200a00602000c4600088c00220800622000c4602088c00]⟩,
    ⟨2,
      freelyPackedNat%[0x44800088000002040204080448000880200,
        0x2204022408004800088020002040224080408000880200020402200c04480008,
        0x8020022040224080448000880200020002240804080008802000204024408044,
        0x8000880200020402240804480008822000204002408044800088020002040264,
        0x0804480008802002006022408044800088020002040024080408000880000020,
        0x4022408044800088020000060224080048000880200020402240804480008800,
        0x00020402600c0448000880200020402240800480008822000200002408044800,
        0x0880200020402000c04480008802000006022408044800088020002000224080]⟩,
    ⟨3,
      freelyPackedNat%[0x20000000020000000000000000000000000,
        0x0000000000040000000002000000000000000000000000000000000000000000,
        0x0000000000000000000000000000002400000000020000000000000000000000,
        0x0000000000000040000000000000000000020020000000000020000000000000,
        0x0000000000000000000400000000000000402000000200000200000200200000,
        0x0000000000000000000000000000000400000004000002000000002020000002,
        0x0000000000000000000000000000040000004000000000000004020000000000,
        0x0200000000000000000000000000000000000000000000000400000040000000]⟩,
    ⟨4,
      freelyPackedNat%[0x80004000008200000400020800040020082,
        0x0000000002080004400008200000400020800040000082000004000008000400,
        0x00082000004000208000440000a2000004000228000400000820000040000080,
        0x0040020082000004000208000400000800000040002080000000008200000400,
        0x0208000400000820000040002080004400008000000400020800000000082000,
        0x0040000080004000008200000000020800040000082000004000208000400000,
        0x8200000400020800040000082000000000208000400000800000040002280000,
        0x0000082000004000208000400000820000040002080004000008200000400022]⟩,
    ⟨5,
      freelyPackedNat%[0x40000000000000000000000000000040000000000000000000000000000,
        0x0000000000000000000020000000000000000000400000000000000000000000,
        0x0000000000000000000000000200000020000000000000000000000000000000,
        0x0000000000000400000000000000000000000000000000000040000000000000,
        0x0000000000000000004000000400000000020000000000000000000000000000,
        0x0000000000000000000000000000004000000000000000020000000000000000,
        0x0000000000000000000000000200400000000000000000000000000000000000]⟩,
    ⟨6,
      freelyPackedNat%[0x20000000000000000,
        0x0000000000000000000000000000000000000000000000000000000200000000,
        0x0000000000000000000000000000000000000000000000000000000002002000,
        0x0000000000000000000000000000000000000000000000204000000000000000,
        0x0000000000000000000000000000000000200000000000000000040000000000,
        0x0000002000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000004,
        0x0000000000000200000000000000000000000000000000000000000000000000]⟩,
    ⟨7,
      freelyPackedNat%[
        0x40000000000,
        2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000200000000000000000000200000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000004000000000000000000000000000000000000000000000000000000,
        0x0000000000000040000000000000000200000000000000000000000000000000
  ]⟩,
    ⟨8,
      freelyPackedNat%[
        0x2000000000000000000000000000000000000000000,
        2 × 0x0000000000000000000000000000000000000000000000000000000000000000
  ]⟩]
private def candidate21GroupedFastMask194MultipleShiftCost (w : ℕ) :=
  191 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 194 multiple. -/
def candidate21GroupedFastMask194MultipleRows (r : Fin 1932) :=
  ShiftMaskRow.select candidate21GroupedFastMask194MultipleMasks r.val
private theorem candidate21GroupedFastMask194MultipleCover :
    detFortySixShiftWord7FastMultipleRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask194MultipleMasks =
      detFortySixShiftWord7FastMultipleRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask194MultipleGood (r : Fin 1932)
    (hr : candidate21GroupedFastMask194MultipleGuard r = true) :
    candidate21GroupedFastMask194Local.quotientGood
        ((r.val : ℤ) -
          (191 : ℤ) * (candidate21GroupedFastMask194MultipleRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 1932) (by decide) detFortySixShiftWord7.quotientGood
      (detFortySixShiftWord7.quotientGood_mod (P := 1932) (by decide) (by decide)
        (by decide))
      detFortySixShiftWord7FastMultipleValues
      candidate21GroupedFastMask194MultipleShiftCost
      candidate21GroupedFastMask194MultipleMasks
      candidate21GroupedFastMask194MultipleCover (by decide +kernel) r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask194MultipleShiftCost,
    candidate21GroupedFastMask194MultipleRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 194 multiple. -/
def candidate21GroupedFastMask194Multiple :
    NaturalShiftCase candidate21GroupedFastMask194Matrix oneTwoThreeCrossTwentyThreeMatrix
      23 191 1932
    where
  period_pos := by decide
  change := candidate21GroupedFastMask194Embedding
  change_checked := candidate21GroupedFastMask194Embedding_checked
  rows := candidate21GroupedFastMask194MultipleRows
  guard := candidate21GroupedFastMask194MultipleGuard
  allowed := fun _ ↦ True
  good := candidate21GroupedFastMask194Local.quotientGood
  good_mod :=
    candidate21GroupedFastMask194Local.quotientGood_mod (P := 1932) (by decide)
      (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask194Local.represents_quotient hg
  rows_checked := candidate21GroupedFastMask194MultipleGood

private def candidate21GroupedFastMask194Coeffs : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 23, 0, -2, -6, -3, -3, 1⟩

private def candidate21GroupedFastMask194UnitPoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x1128c099489185,
          0x275d4c75b774b480402821106beb69ddaf7df8feaa7aab9a3eaac06d6048048c],
        freelyPackedNat%[0x5dd6f04cf14cc25,
          0x5a370aa0722fc71377731757134c3bc0be2439aa2af10ef55370ae2626686a2e],
        freelyPackedNat%[0x1b51e193c410c4,
          0xd92f23b9219b1bd91587d43b5f94a72877aeb08c1d9628f36d05848295c9be0e],
        freelyPackedNat%[0x2bad47690068116,
          0x268c85863ee6900b01d59158257f6113da27709d531d3541d19646d926a6dd8c],
        freelyPackedNat%[0x2efd9da4646d41f,
          0x95b0b093db07a19f2b0152643cfe5a48981a83b913e24043a40a64fc0c044d60],
        freelyPackedNat%[0x839c851999004d,
          0x14795068000119fc0e5e20003673cf6624c001b99ff5ecbc000beaecfbe90000],
        freelyPackedNat%[0x400000000000020,
          0x0000000000004000000000004000000000000040000000000010000000000000]],
      [0, 0, 81129638414606681695789005144064]⟩,
    ⟨[freelyPackedNat%[0x8930004110800,
          0x000808208230400c004400440000005004000010024000100010208084060040],
        freelyPackedNat%[0x89b800d5908a2,
          0x880211020a0080040004004404108252148200014385005040006068800e044c],
        freelyPackedNat%[0x88380011808a0,
          0x000a01028800000c00000000041000421402001003c000000010406004080408],
        freelyPackedNat%[0x800004500822,
          0x88001120083080000000000000100002000000004200000000006000840e0000],
        freelyPackedNat%[0x8000c000000,
          0x0008010280000008004000000400000210000011004500404010602084060000],
        freelyPackedNat%[0x8030000000002,
          0x8802080000008000000000000000801000000000400000000000000000000000]],
      [freelyPackedNat%[0x7e6443f62a66605,
          0x2755445535430b73bf93deabebeb698dab7df8eea83aab8a3ea51f121bb1fb33],
        freelyPackedNat%[0x2516078b0049358,
          0x76f5a69950ce3ed15aa83b993a6515a1ea340bee943a552dbdce941551407ba0],
        freelyPackedNat%[0x1802043f206d14c,
          0x2740a610110212418cb04e01a16a692ca35d2d041c32de2d1bcb02063251e9b2],
        freelyPackedNat%[0x374045ae0a24219,
          0x4070e60c00c5345101a2b23a59e10d09401d43a22c121b003a0c13046ad04090],
        freelyPackedNat%[0x81045fe2202009,
          0x1041e6d5640111c105a9cd803101042dcb2001200c029302000a02005110b200],
        freelyPackedNat%[0x374602000000050,
          0x6384000000062e22f00000000a8c308000000206a008000000059d1300000000]]⟩,
    ⟨[freelyPackedNat%[0x199abd19fd899fa,
          0xdaaabbaae8bcf4ea646a65765534de7254c7137d57d5d5655d4eecedc44e1c8c],
        freelyPackedNat%[0x201010000060,
          0x00a2108a28884048404020105514de7054c11000030080200006c4ad44481884],
        freelyPackedNat%[0x81111012518000,
          0x20000080020202000204020041410105011242041340c034001848000884c000],
        freelyPackedNat%[0x800000000,
          0x0000000000000008000000000100000000000000000000000010000000000000],
        freelyPackedNat%[0x400000,
          0x0000000000000000000000000000000200000000000000000010000000000000]],
      [81129638414606681695789542014976,
        1766847064778409437990239047465973858985257857179697983448451883290591296]⟩,
    ⟨[], [1766847064778409437990239047465973858985257857179697983448451883827462208]⟩⟩
private def candidate21GroupedFastMask194UnitValues : BitPlane.Words :=
  [freelyPackedNat%[0x7f,
      0xfffffffffff80000000000007fffffffffffffffffffffffffe0000000000000],
    freelyPackedNat%[0x7ffffffffffffff,
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
    freelyPackedNat%[0x55555555555552a,
      0xaaaaaaaaaaad555555555555555555555555555555555555554aaaaaaaaaaaaa],
    freelyPackedNat%[0x1999999999999b3,
      0x3333333333366666666666661999999999999a6666666666666ccccccccccccc],
    freelyPackedNat%[0x34b4b4b4b4b4b16,
      0x969696969692d2d2d2d2d2d2b4b4b4b4b4b4b6d2d2d2d2d2d2da5a5a5a5a5a5a],
    freelyPackedNat%[0x26d926d926d9224,
      0xdb24db24db249b649b649b64d926d926d926d89b649b649b648c936c936c936c],
    freelyPackedNat%[0x124b6db4924b692,
      0x496db692496db6d2492db6d234924b6db49249b6d2492db6d245b6da4925b6da],
    freelyPackedNat%[0x24924926db6db24,
      0x924924db6db6db649249249b26db6db6d92491249b6db6db648924936db6db6c],
    freelyPackedNat%[0x471c71c71c71c47,
      0x1c71c71c71c0e3871c71c71c471c71c71e38e238e38e38e38711c71c71c71c70],
    freelyPackedNat%[0x7e07e07e07e007,
      0xe07e07e07e00fc07e07e07e007e07e07e03f003f03f03f03f801f81f81f81f80],
    freelyPackedNat%[0x7ff8007ff80007,
      0xff8007ff8000fff8007ff80007ff8007ffc0003ffc003ffc0001ffe001ffe000],
    freelyPackedNat%[0x7fffff80000007,
      0xfffff8000000ffffff80000007fffff80000003fffffc0000001fffffe000000],
    freelyPackedNat%[0x780000000000078,
      0x00000000000700000000000078000000000003c000000000001e000000000000]]
private def candidate21GroupedFastMask194UnitEdges : ℕ :=
  freelyPackedNat%[0x3ffffffffffffbf,
    0xfffffffffffbffffffffffffbffffffffffffdffffffffffffefffffffffffff]
private def candidate21GroupedFastMask194UnitStep : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate21GroupedFastMask194UnitStartPacked : Array ℕ :=
  #[21802935384505980058553341668884927783762156267724072852004012032,
    929515041342454255977543553607556000501173097332736, 325578232278186512074827366400]
private def candidate21GroupedFastMask194UnitStart (r : Fin 84) : ℕ :=
  ((candidate21GroupedFastMask194UnitStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask194UnitNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask194Coeffs
            candidate21GroupedFastMask194UnitPoints).check
        ⟨candidate21GroupedFastMask194UnitValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask194UnitSteps :
    BitPlane.stepCheck candidate21GroupedFastMask194UnitValues
        candidate21GroupedFastMask194UnitEdges candidate21GroupedFastMask194UnitStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask194UnitActive : List ℕ :=
  [2, 11, 23, 50, 71, 74]
private def candidate21GroupedFastMask194UnitActiveMask : ℕ :=
  0x4800004000000800804
private def candidate21GroupedFastMask194UnitR (r : Fin 84) :=
  BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask194Unit.cost r) r.val
    (candidate21GroupedFastMask194UnitStart r) candidate21GroupedFastMask194UnitEdges
    candidate21GroupedFastMask194UnitValues
private theorem candidate21GroupedFastMask194UnitRanges (r : Fin 84)
    (hg : candidate21GroupedFastMask194Unit.guard r = true) :
    BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask194Unit.cost r) r.val
        (candidate21GroupedFastMask194UnitStart r) candidate21GroupedFastMask194UnitEdges
        candidate21GroupedFastMask194UnitValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask194UnitShiftCost
      candidate21GroupedFastMask194UnitMasks candidate21GroupedFastMask194UnitCover
      candidate21GroupedFastMask194UnitActive candidate21GroupedFastMask194UnitActiveMask
      (by decide +kernel) (by decide +kernel) candidate21GroupedFastMask194UnitR _
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask194Unit.cost v = 0 ∨
      candidate21GroupedFastMask194Unit.cost v < v.val at hv
  simp only [candidate21GroupedFastMask194UnitR, BitPlane.rangeCheck, ite_eq_left hv]

private def candidate21GroupedFastMask194MultiplePoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x489d6ffe334be8884d1a904ee4314253348991849d884bb09,
          0x4ca93d026d155073b8b91addec1e0e1dc000bb10617e104c3dcf398918ca6022],
        freelyPackedNat%[0x57638d0816bbcfafca25db2f4318abfdd8af94e5c0e7c3d23f,
          0x5daf17f4591c63180040700c24e45cd526e0d727945aeb709f1b293e6a504510],
        freelyPackedNat%[0x2b2106f6e4ecd3a7b82dc7dc4e7f691a30713196780dc4b3510,
          0x64ddd5242f991bfdf1834449b0e09b723b44f51e886f3039388889015799a6b8],
        freelyPackedNat%[0x1c19233f34401fbd8fa34f7ef10239b48d9c3e0ce01d82fbb96,
          0xa00150dcef5cbc182aa1b06780b5f69cec488e9581c00319dc7317c90ff66508],
        freelyPackedNat%[0x2188a37bf2e3324bcdf19956b41de6ba822d2567a9b68089079,
          0xa7da3bd82d0df87aeba3b1ca3e8bc40d2a1ad9fcc7b72d872120ad81556df000],
        freelyPackedNat%[0x30a821f7e7abcd3c104da41e0369e0e78e5b5464ec9ec8fee29,
          0xce5fe226c26e8785a25c0430401480ae2c82fbe437abbbbfdf5b187e20800002],
        freelyPackedNat%[0x1e56dc00218022202490c0347f60e2c68a0f0d6f593fd7ff4fa,
          0xdfd783eef7727fff5bfff5fffdea5f51dd2d0569000045808080200002000008],
        freelyPackedNat%[0x2eeefdf7f67ffdd7d96e3b44c43cafb5f318e5b88ae83210954,
          0x0828442841408510b14214105080c411060a2408a02045212080280802802008],
        freelyPackedNat%[0x1000008180000000680048108800028008008013000200021e,
          0x1000180000000000c0000000000000000800027000008000c000000000000000]],
      [26959946667248719509282431973954564883374764210292171855294252449796, 2048,
        26959946667248719509282431973954564883374764210292171784925508272133]⟩,
    ⟨[freelyPackedNat%[0x10200021010340418000004800000084881068900800088,
          0x002a5d828100000906a20824601e000d250083050b08000a130191048090d004],
        freelyPackedNat%[0x2904000200043420a8400214800840280c1004da20100108,
          0x220a5d888000000a2422096000127001250000140b08081a020180441010d200],
        freelyPackedNat%[0x101040202101124241840881400820020c191220823100084,
          0x00220c800200000a268041046020600c050881018300001a0300104400920004],
        freelyPackedNat%[0x100802000204012424a0008094000a00288a00004203900088,
          0x220a9c8000000002212241200008500121000100080808081000804090920200],
        freelyPackedNat%[0x200202000010342028400000008a00088d90044b03000144,
          0x220041008100000903a205400036600020080101020800110300814080000000],
        freelyPackedNat%[0x18000400000400140030408000000200204282060823a00008,
          0x0008d10201000000a10240040014200d00000300880004000000000000000000],
        freelyPackedNat%[0x4000018008294000040000010205a003000c0,
          0x2008508800000002040008200000000000000110800000000000000000800000],
        freelyPackedNat%[0x1908000000000020040000020080800000c000020001800108,
          0x0020000000000000200000200002000404000000000000000000000000000000],
        freelyPackedNat%[0x2000000000000000000000000000300000000000000,
          0x0000000000000000000000000000000000000000000000010000000000000000]],
      [freelyPackedNat%[0x32484b0dc40082a88804529042a422439c5000009049c0d3801,
          0x144520212c15b250584492808ac00470da80686a70c613842c8c6e984b6821d2],
        freelyPackedNat%[0x4492d0ec68238a8b1a401f350370342552006c4924d4449001,
          0xcc1020355cbd4064585ca298040082b2405338a05412f1e0245824000d4c2832],
        freelyPackedNat%[0xa6c220284841408011003a44295f14928000241900844a1e30,
          0xd094206168721894100d128205418d00d2726c205060b044e01648106a0100cb],
        freelyPackedNat%[0x28042e85864c00889c306b074496b24270120008004184aea33,
          0x4cd522002c41a2e04055808019018b52c806540064d41384a8820c98042805e0],
        freelyPackedNat%[0x42d01159d8e9804b5801ac052228402303004c082004045e32,
          0x1881005500d141005040a0981c010df01af35c820461938084c804a94a000802],
        freelyPackedNat%[0x24865045b989e28a9b0522644039302cc11024c90084077c01,
          0x588400602433f87048001001914180b202d0206a701481e0a0a4420000002002],
        freelyPackedNat%[0x20200080015402a820104032162152400472020880010400a10,
          0x01002011188c8000500002000200000002022400202041a02000080800002002],
        freelyPackedNat%[0x100102000d80200000000000400200082811000000000000001,
          0x0000000000000000000000000000800000000440000000000000000000000000],
        freelyPackedNat%[0x100000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000]]⟩,
    ⟨[freelyPackedNat%[0x50000003808808086003000030000a0400000002000180,
          0x2004088000010002000000400000000600000000004000400100004010000002],
        freelyPackedNat%[0x80300000000280000003000000400000000000180,
          0x0004080000000003000000000000000000000000004000500000000008000000],
        freelyPackedNat%[0x40000000008800000003000000000e0400000000000000,
          0x2000048000010000020000000000000600000001004001800100000010004000],
        freelyPackedNat%[0x4000000120800000000000000010080400000000000000,
          0x0000080000000000020000000000000600000001004000000000000000000000],
        freelyPackedNat%[0x20080000400300000010020000000000000000,
          0x0000048000010000020000000000000000000001000001800000004010000000],
        freelyPackedNat%[0x180000000400000000000040400000000000000,
          0x0000080000000002000000000000000000000000000000000000000000000002]],
      [freelyPackedNat%[0x28090a9c4410802038002115020474100c03200c8248d444000,
          0x0dc1203024746b109844a08304000ca0508224021095420508b2049943282951],
        freelyPackedNat%[0x3659f2cb862b85c75b7c707681f3a8c4430687d04ff7c6b8c01,
          0xc35bc32d5f9a3f6c34fafb9afb7ff6c1b77f589e1f8efe2a3eedbb3ec77c9ff5],
        freelyPackedNat%[0x8600000000401000020801040000023000002201100802060,
          0x0000200380000090010110210080210000908180c02000006010408000830008],
        freelyPackedNat%[0x10000000000000000000000000001000,
          0x0020000000000000000000000000000000000000000000000000000000000000]]⟩,
    ⟨[freelyPackedNat%[0x1000000390000000480000048000028001818013000000021e,
          0x1000100000000000400000000000000008000060000000008000000000000000],
        freelyPackedNat%[0x800000000800000400000100000280100003000016,
          0x1000000000000000800000000000000008000440000000010000000000000000]],
      [freelyPackedNat%[0x3efffaffc6ffc5f77b7f79ff87fffcc6ff0787fecfffcfffc61,
          0xcfffe37ffffefffd3dffffbffffffff9f7fffb9effbffe3e7effffbfefffbffd]]⟩⟩
private def candidate21GroupedFastMask194MultipleValues : BitPlane.Words :=
  [freelyPackedNat%[0x2df733b181edb79cb7f737eff1f3ccfe3c1ffe7e03f37f27c7f,
      0xa37c9f7f1beb3fc505e4ff06f93ff1bf90ff8f82f5cbfe39f53d7d72efe54f5f],
    freelyPackedNat%[0x17ededeeffd77bfbdfedeefe7f3f33fff3fe7ff3ff3fbcd93ff,
      0xffb37ccffd9dc9fffb9b27ff66ccffde6f53fffdce76f9f7ffeab3cdbcdffaaf],
    freelyPackedNat%[0x39457b04eb782976e5457ba524955595aa552ad696692a5392a,
      0xf6d6b69949449cecaeb58c525296bb6cd5c622a8a2e1ac935366572799b36669],
    freelyPackedNat%[0x2790ab27cda6b050e16fd2d1c82996273379f2a6d8bc33011cc,
      0xdadabad39f97f689332a5618180cdd6959d4cccecbfb2716655ca5996aea7142],
    freelyPackedNat%[0x3559b6bd654b24a9cbc91e4cda9b4e539634a9924a6416f14da,
      0x36c96a483f497d876f61f237c872bc9cd46de2595ba66280dfd413b8b9a5d545],
    freelyPackedNat%[0x399a39364873c2f58d7562771c1ea75be858b3289379988456c,
      0xbb622c1e52105756b4315d648c5bc92e992a4b125375b52b6670d5ed7209dc76],
    freelyPackedNat%[0x3fe03ac84e7c0ab5f685fd80611ff8a30080c3fcdf80e0a45ef,
      0x3d7d51e2941a779bc7ca21c50d7beeb73e508c1c5eb9d7f18b996921a43d19e4],
    freelyPackedNat%[0x196e90d89ad954e49a54ab832b766a57666be918776956cf325,
      0x56264aa72523d353aecd6c96be2ea312da899534c311a363539e59c5c5b1be72],
    freelyPackedNat%[0x3f3b6f2b0600002719d1ff5ee6c1150e11261909f229b2e637c,
      0x8fafdb2c797ce68c67b3bac8e0cd88281914c30f03c179233c9f89f1f8be3f82],
    freelyPackedNat%[0x124c4c42549258c5d2993562b459655496aad21e9b71e7175c9,
      0x17f813f83fc07d0f4941d4ef5072cbd51deadda8a3de45825fe021f6023fe008],
    freelyPackedNat%[0x22f0f074726380f819a1c5f86cf42ff342a7f6c98bd61217ca4,
      0xf0284bd78140fae02143eb2050fdb0151bf50318a3ff3b5cc08029fffd40200a],
    freelyPackedNat%[0x3c00ff804ffc00ffe081fa006cffd03002bfcff644003217fe3,
      0xefd7a4000140ffff1ebc002050ff7feae8000778a3fffefe3f7fd6000000200a],
    freelyPackedNat%[0x807ff7948020fdfd3e04854855555b57d51528a8a818076aa,
      0xf7d7b7d7bfff851051421430007dbbeafdf5ddaffc2044a0a080280802800000],
    freelyPackedNat%[0x3e7f00000d8020fffb7ffb7adb000008028d0d2998a80a17df9,
      0xefffeffffebf7aefcebdebefaf00800004000318a020c5a0608028080280200a],
    freelyPackedNat%[0x808008290000fdfdbffb7a9355555357f7d7feefffeff894d,
      0x0828482841408510914214305082c415060a2250000081014000000000000000],
    freelyPackedNat%[0x3e7f7ff7db7fdf000480000048000008028d0d2998a81a10b5b,
      0x1828582841408510b142141050824415020a2148a02044a1208028080280200a],
    freelyPackedNat%[0x8080082d80200206c004856caaaaaca808280110001000212,
      0x1000100000000000200000200000800004000210000081004000000000000000],
    freelyPackedNat%[0x1000000300000000000000000000030001030002000200001c,
      0x0000000000000000c00000000000000008000460000000018000000000000000]]
private def candidate21GroupedFastMask194MultipleEdges : ℕ :=
  freelyPackedNat%[0xc040041ec0100103600242b655555e554e9e94dc541d085af,
    0x8c142c1420a0428878a10a182841620a870513bc501062d0f040140401401005]
private def candidate21GroupedFastMask194MultipleStep : List Bool :=
  [false, false, true, false, true, false, false, true, true, false, true, true, false,
    true, false, true]

private def candidate21GroupedFastMask194MultipleStartPacked : Array ℕ :=
  #[freelyPackedNat%[0x3c000,
      0x0000001c000003016000500012000401c0000030140000020000400000000000],
    freelyPackedNat%[0xf0003a0,
      0x00007036000000034000c0000000000002c000a85000000004c2400000442000],
    594794656962159856714586348562233131933767122913401294163073992213454142976,
    freelyPackedNat%[0xec740,
      0x0000e47000000000000000d86a001a0006600190c40000180bc0000170005800],
    freelyPackedNat%[0x29948a20,
      0x0280009a00000009800000009600249180000000008800219080000001047800],
    freelyPackedNat%[0x30980bc0,
      0x00000000002e16cb4000016400002c00000002b800ac00001500000000000000],
    freelyPackedNat%[0xde0,
      0x0000000000001b80000000000000001b0d60000000ce00001880000000000000],
    1682044768240500833465113400489335388014778777522010972907950777919887900672,
    1879932340430227821362901093985333860770091733572188297457462300362875600896,
    7548785066802179143319359134721478611139819131914818690664396330893312,
    freelyPackedNat%[0x258000,
      0x00000000004a80000004a0000000000012600000012400480000000000011a00],
    freelyPackedNat%[0x280000,
      0x00000000004f8013a000000000004da6800000026400004c0000000000000000],
    freelyPackedNat%[0x1520,
      0x00000000000000150000000000000029c00000029800000028d4400000014200],
    4858829428140556906877870313870000293285844501911724248341910537885450240,
    freelyPackedNat%[0x305800,
      0x0002ec00000000000005d2e56e000000000005aad00000002cc0000590000000],
    freelyPackedNat%[0x64800000,
      0x0000018e00000000000000018c000000000000031400000000000000030d8400],
    freelyPackedNat%[0x68801a00,
      0x0000000000003380000000000000668000000660000000000000000000019600],
    freelyPackedNat%[0x375b80,
      0x000001b6000036800000000000006c801ae000000000006ab51a600003480000],
    freelyPackedNat%[0x1cc0,
      0x072000000000001c40000000000000001c20000001c0000037c0000000000000],
    freelyPackedNat%[0x3c0000,
      0x0778000000000000000003b5d4000000000007480000007400000000039c0000],
    6915172400230999396207740986511723070082040869980218493088635432420507648,
    14450586232275450270074012449434219688636891519940504556926266697710080,
    freelyPackedNat%[0x8a44c000,
      0x00044800008880000000000000000043c0000000000000870000000868000000],
    115119691913844197910243842518904320018426384475300026642333696,
    229115081356666291449915345687423928013971544828563276431360,
    4268718738392589881842700446113501396232746041390280047919372825582912031232,
    1798217912994092973342955658628807912231350126665728,
    129205508208048666851229688272723976786052278253472852658356224,
    freelyPackedNat%[0x2900,
      0x0000000000a30000000000000000000000000000000000005100000005080000],
    freelyPackedNat%[0x29a0,
      0x0000000000000000000005300000005280000000000000000000000000000000],
    217189152252384268841719716380672,
    18764122880336846332719994726342118011328154459508116439199160236769280,
    433279013749883096214693478400,
    freelyPackedNat%[0x594000,
      0x000000000000002c800000000000000000000000000000b1000000000002c000],
    286392766677017325660887789048334546596907739529723703721984,
    freelyPackedNat%[0x2e40,
      0x000000000000000000000002e200000000000000000000005c2de00000000000],
    10372731640399540058438955386670454823159196767994795099814689678873853952,
    4304579041201175239590103326766804812710566428672,
    freelyPackedNat%[0xbe800000,
      0x000002f800000000000000000000000000000000000000005ec0000005e80000],
    153864317737798318883142870341666320115120262840279103455625216,
    freelyPackedNat%[0x61c000,
      0x0000030800000000000000000000000030200000000000c00000000000000000],
    5554967171663240639787872376283093241715291108952600393349746675601687707648,
    freelyPackedNat%[0x630000,
      0x0000031600000000000006280000000000000000000000000000000000000000],
    11070401140252064315045348403092348825731578792328440690186430812621111296,
    83509674062326565202942898027287423596366413623431014147783393280,
    freelyPackedNat%[0xcd800000,
      0x00000000000000000000000000000066b30000065c0000000000000000000000],
    165916353069740745949707586034225038710417459122569321545465856,
    1242159471600281077027224594891619686837985556433993728,
    5894201808100690123489880462478376168800486280492047900636396481870215249920,
    2490398790011858572619600127705085410589441584743424,
    18642029189396693814800164444435304895479808,
    freelyPackedNat%[0x3620,
      0x0000000000d80000000006b80000000000000000000000006b40000000000000],
    36920636810921823285776144906346850942976,
    freelyPackedNat%[0x6d8000,
      0x0000000000000000000000000000000000000da8036800000036600000000000],
    23778672960426865615884662738374551905852437837977739600687317481422848,
    547169497364138081505412907008,
    freelyPackedNat%[0x6fc000,
      0x0000000000000000000000037c00000000000000000000de8000000000037800],
    352302334898577477383435730091825526447498187887860254769152,
    freelyPackedNat%[0x38c0,
      0x0000000000000000000000000000000000000000000000007140000000038400],
    12588785336545988348280994692793294425270822765238785076616444245278982144,
    289658162152150418241996682428416]
private def candidate21GroupedFastMask194MultipleStart (r : Fin 1932) : ℕ :=
  ((candidate21GroupedFastMask194MultipleStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask194MultipleNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask194Coeffs
            candidate21GroupedFastMask194MultiplePoints).check
        ⟨candidate21GroupedFastMask194MultipleValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask194MultipleSteps :
    BitPlane.stepCheck candidate21GroupedFastMask194MultipleValues
        candidate21GroupedFastMask194MultipleEdges
        candidate21GroupedFastMask194MultipleStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask194MultipleActivePart0 : List ℕ :=
  [1, 5, 7, 10, 11, 14, 15, 17, 19, 21, 22, 25, 30, 33, 34, 37, 38, 42, 43, 45, 51, 53,
    57, 58, 61, 63, 65, 66, 67, 74, 79, 83, 85, 86, 89, 90, 91, 97, 99, 102, 103, 106,
    107, 109, 111, 113, 114, 121, 122, 125, 126, 129, 130, 134, 135, 137, 142, 143, 145,
    149, 153, 155, 157, 158]
private def candidate21GroupedFastMask194MultipleActivePart1 : List ℕ :=
  [159, 166, 169, 171, 175, 178, 181, 182, 183, 189, 190, 191, 198, 201, 205, 206, 214,
    221, 229, 235, 237, 247, 249, 251, 258, 267, 270, 274, 275, 277, 281, 283, 290, 293,
    297, 298, 306, 313, 321, 327, 329, 333, 339, 343, 350, 359, 362, 366, 367, 373, 375,
    382, 385, 389, 390, 394, 398, 405, 413, 419, 421, 431, 435, 442]
private def candidate21GroupedFastMask194MultipleActivePart2 : List ℕ :=
  [451, 454, 458, 459, 465, 466, 467, 474, 477, 478, 481, 482, 490, 497, 505, 511, 513,
    523, 527, 534, 541, 543, 546, 549, 550, 551, 557, 559, 566, 569, 573, 574, 582, 585,
    589, 597, 603, 605, 610, 615, 619, 625, 626, 635, 638, 642, 643, 649, 651, 658, 661,
    665, 666, 673, 674, 681, 689, 694, 695, 697, 707, 711, 718, 727]
private def candidate21GroupedFastMask194MultipleActivePart3 : List ℕ :=
  [730, 734, 735, 741, 743, 750, 753, 757, 758, 781, 787, 789, 801, 810, 822, 825, 827,
    833, 849, 850, 873, 877, 879, 885, 886, 898, 902, 919, 925, 942, 946, 957, 965, 970,
    971, 994, 1011, 1017, 1034, 1057, 1063, 1077, 1086, 1093, 1103, 1109, 1125, 1126,
    1137, 1149, 1155, 1177, 1178, 1195, 1201, 1218, 1222, 1241, 1247, 1257, 1270, 1287,
    1293, 1305]
private def candidate21GroupedFastMask194MultipleActivePart4 : List ℕ :=
  [1310, 1333, 1339, 1362, 1369, 1374, 1379, 1381, 1385, 1402, 1410, 1413, 1425, 1429,
    1431, 1450, 1453, 1454, 1471, 1477, 1494, 1517, 1523, 1546, 1563, 1569, 1578, 1586,
    1609, 1615, 1638, 1650, 1655, 1661, 1678, 1701, 1705, 1707, 1726, 1730, 1747, 1753,
    1770, 1793, 1799, 1809, 1822, 1839, 1845, 1857, 1862, 1885, 1891, 1914, 1931]
private def candidate21GroupedFastMask194MultipleActive : List ℕ :=
  candidate21GroupedFastMask194MultipleActivePart0 ++
          candidate21GroupedFastMask194MultipleActivePart1 ++
        candidate21GroupedFastMask194MultipleActivePart2 ++
      candidate21GroupedFastMask194MultipleActivePart3 ++
    candidate21GroupedFastMask194MultipleActivePart4
private def candidate21GroupedFastMask194MultipleActiveMask : ℕ :=
  freelyPackedNat%[0x80004000008200000420020800040020082,
    0x000004000208000440000a200000400020840040000082000004040208000400,
    0x00082000004000208000640000a2002404000228420400000820000042002080,
    0x0040020082000044000208000600000820020060002080204020008200000400,
    0x0208000400000c2020044000208000440060a200000600020a40040200282000,
    0x006240a0c480408802c2020606240a0c48060884282022406240a0e4a0408802,
    0x82020406640e0c48040880282020446240a0c48040882282020406240a2c4804,
    0x0a80282020406240e0e48a40ea22c2c66606acca0e68840ea6282c66426acca2]
private def candidate21GroupedFastMask194MultipleR (r : Fin 1932) :=
  BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask194Multiple.cost r) r.val
    (candidate21GroupedFastMask194MultipleStart r)
    candidate21GroupedFastMask194MultipleEdges candidate21GroupedFastMask194MultipleValues
private def candidate21GroupedFastMask194MultipleActiveTest (i : ℕ) : Bool :=
  if h : i < 1932 then candidate21GroupedFastMask194MultipleR ⟨i, h⟩ else true
private theorem candidate21GroupedFastMask194MultipleActivePart0Valid :
    candidate21GroupedFastMask194MultipleActivePart0.all
        candidate21GroupedFastMask194MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask194MultipleActivePart1Valid :
    candidate21GroupedFastMask194MultipleActivePart1.all
        candidate21GroupedFastMask194MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask194MultipleActivePart2Valid :
    candidate21GroupedFastMask194MultipleActivePart2.all
        candidate21GroupedFastMask194MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask194MultipleActivePart3Valid :
    candidate21GroupedFastMask194MultipleActivePart3.all
        candidate21GroupedFastMask194MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask194MultipleActivePart4Valid :
    candidate21GroupedFastMask194MultipleActivePart4.all
        candidate21GroupedFastMask194MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask194MultipleActiveValid :
    candidate21GroupedFastMask194MultipleActive.all
        candidate21GroupedFastMask194MultipleActiveTest =
      true :=
  by
  simp only [candidate21GroupedFastMask194MultipleActive, List.all_append,
    candidate21GroupedFastMask194MultipleActivePart0Valid,
    candidate21GroupedFastMask194MultipleActivePart1Valid,
    candidate21GroupedFastMask194MultipleActivePart2Valid,
    candidate21GroupedFastMask194MultipleActivePart3Valid,
    candidate21GroupedFastMask194MultipleActivePart4Valid, Bool.true_and]
private theorem candidate21GroupedFastMask194MultipleRanges (r : Fin 1932)
    (hg : candidate21GroupedFastMask194Multiple.guard r = true) :
    BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask194Multiple.cost r) r.val
        (candidate21GroupedFastMask194MultipleStart r)
        candidate21GroupedFastMask194MultipleEdges
        candidate21GroupedFastMask194MultipleValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask194MultipleShiftCost
      candidate21GroupedFastMask194MultipleMasks
      candidate21GroupedFastMask194MultipleCover
      candidate21GroupedFastMask194MultipleActive
      candidate21GroupedFastMask194MultipleActiveMask (by decide +kernel)
      (by decide +kernel) candidate21GroupedFastMask194MultipleR _
      candidate21GroupedFastMask194MultipleActiveValid r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask194Multiple.cost v = 0 ∨
      candidate21GroupedFastMask194Multiple.cost v < v.val at hv
  simp only [candidate21GroupedFastMask194MultipleR, BitPlane.rangeCheck, ite_eq_left hv]

theorem candidate21GroupedFastMask194_universal :
    Universal candidate21GroupedFastMask194Matrix.toQuadraticForm' := by
  apply universal_iff_squarefree_representation.mpr
  intro n hn hs
  have hn4 : n % 4 ≠ 0 := by
    have hd := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
    exact fun h ↦ hd (by simpa using Nat.dvd_of_mod_eq_zero h)
  by_cases p : n % 23 = 0
  · let k := n / 23
    have heq : 23*k = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero p)
    have hk : 0 < k := by omega
    have hk4 : k % 4 ≠ 0 := by omega
    have hk23 : k % 23 ≠ 0 := by
      have hd := Nat.squarefree_iff_prime_squarefree.mp hs 23 (by decide)
      intro hz; apply hd
      obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hz
      exact ⟨j, by rw [← heq, hj]; ring⟩
    have hRep := candidate21GroupedFastMask194Multiple.represents_of_bitplane_initials
        candidate21GroupedFastMask194Coeffs (by decide +kernel)
        candidate21GroupedFastMask194MultiplePoints candidate21GroupedFastMask194MultipleValues
        candidate21GroupedFastMask194MultipleEdges candidate21GroupedFastMask194MultipleStep
        candidate21GroupedFastMask194MultipleStart candidate21GroupedFastMask194MultipleNumbers
        candidate21GroupedFastMask194MultipleSteps (by decide +kernel)
        candidate21GroupedFastMask194MultipleRanges (n := k) hk (by trivial) (by
          apply decide_eq_true
          change (k % 1932) % 4 ≠ 0 ∧ (k % 1932) % 23 ≠ 0
          simpa only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 1932),
            Nat.mod_mod_of_dvd k (by decide : 23 ∣ 1932)] using And.intro hk4 hk23)
    simpa only [heq] using hRep
  · have hRep := candidate21GroupedFastMask194Unit.represents_of_bitplane_initials
        candidate21GroupedFastMask194Coeffs (by decide +kernel)
        candidate21GroupedFastMask194UnitPoints candidate21GroupedFastMask194UnitValues
        candidate21GroupedFastMask194UnitEdges candidate21GroupedFastMask194UnitStep
        candidate21GroupedFastMask194UnitStart candidate21GroupedFastMask194UnitNumbers
        candidate21GroupedFastMask194UnitSteps (by decide +kernel)
        candidate21GroupedFastMask194UnitRanges (n := n) hn (p) (by
          apply decide_eq_true
          change (n % 84) % 4 ≠ 0
          simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 84)] using hn4)
    simpa only [one_mul] using hRep

theorem candidate21GroupedFastMask194_target_universal :
    Universal (candidate21FullUpgradeQuadTarget 194).toQuadraticForm' :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := candidate21FullUpgradeQuadTarget 194) (B :=
      candidate21GroupedFastMask194Matrix) (by decide +kernel)
  rw [he]
  exact candidate21GroupedFastMask194_universal

end Freely290
