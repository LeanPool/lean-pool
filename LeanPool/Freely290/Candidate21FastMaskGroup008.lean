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

/-! # Candidate 21 fast mask group 008

Finite checks and representation data for escalation candidate 21.
-/


@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 21 grouped fast mask 138 computation. -/
def candidate21GroupedFastMask138Matrix : ShiftQuaternary :=
  ![![1, 0, -2, -8], ![0, 2, -3, -3], ![0, 0, 5, 10], ![0, 0, 0, 23]]

/-- The packed integer data used for candidate 21 grouped fast mask 138 embedding. -/
def candidate21GroupedFastMask138Embedding : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 93], ![0, 1, 1, 18], ![0, 0, 1, 1], ![0, 0, 0, 23]]

theorem candidate21GroupedFastMask138Embedding_checked :
    matrixSubformCheck candidate21GroupedFastMask138Matrix
        (scaledTernaryPlusMatrix oneTwoThreeCrossTwentyThreeMatrix 1 3105)
        candidate21GroupedFastMask138Embedding =
      true :=
  by decide +kernel

/-- The packed integer data used for candidate 21 grouped fast mask 138 local. -/
abbrev candidate21GroupedFastMask138Local :=
  detFortySixShiftWord7

/-- The packed integer data used for candidate 21 grouped fast mask 138 unit guard. -/
def candidate21GroupedFastMask138UnitGuard (r : Fin 84) : Bool :=
  decide (r.val % 4 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 138 unit masks. -/
def candidate21GroupedFastMask138UnitMasks : List ShiftMaskRow :=
  [⟨0, 0xeea6eeeeaeeeeee6ee6ea⟩, ⟨1, 0x4000004000000800804⟩, ⟨2, 0x800000000000000000⟩]
private def candidate21GroupedFastMask138UnitShiftCost (w : ℕ) :=
  3105 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 138 unit. -/
def candidate21GroupedFastMask138UnitRows (r : Fin 84) :=
  ShiftMaskRow.select candidate21GroupedFastMask138UnitMasks r.val
private theorem candidate21GroupedFastMask138UnitCover :
    detFortySixShiftWord7FastUnitRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask138UnitMasks =
      detFortySixShiftWord7FastUnitRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask138UnitGood (r : Fin 84)
    (hr : candidate21GroupedFastMask138UnitGuard r = true) :
    candidate21GroupedFastMask138Local.localGood
        ((r.val : ℤ) - (3105 : ℤ) * (candidate21GroupedFastMask138UnitRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 84) (by decide) detFortySixShiftWord7.localGood
      (detFortySixShiftWord7.localGood_mod (P := 84) (by decide) (by decide))
      detFortySixShiftWord7FastUnitValues candidate21GroupedFastMask138UnitShiftCost
      candidate21GroupedFastMask138UnitMasks candidate21GroupedFastMask138UnitCover
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask138UnitShiftCost,
    candidate21GroupedFastMask138UnitRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 138 unit. -/
def candidate21GroupedFastMask138Unit :
    NaturalShiftCase candidate21GroupedFastMask138Matrix oneTwoThreeCrossTwentyThreeMatrix
      1 3105 84
    where
  period_pos := by decide
  change := candidate21GroupedFastMask138Embedding
  change_checked := candidate21GroupedFastMask138Embedding_checked
  rows := candidate21GroupedFastMask138UnitRows
  guard := candidate21GroupedFastMask138UnitGuard
  allowed := fun k ↦ k % 23 ≠ 0
  good := candidate21GroupedFastMask138Local.localGood
  good_mod :=
    candidate21GroupedFastMask138Local.localGood_mod (P := 84) (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [one_mul, oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask138Local.represents_unit_of_multiple_shift (c := 3105)
        (w := w) (by decide) h hg
  rows_checked := candidate21GroupedFastMask138UnitGood

/-- The packed integer data used for candidate 21 grouped fast mask 138 multiple guard. -/
def candidate21GroupedFastMask138MultipleGuard (r : Fin 1932) : Bool :=
  decide (r.val % 4 ≠ 0 ∧ r.val % 23 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 138 multiple masks. -/
def candidate21GroupedFastMask138MultipleMasks : List ShiftMaskRow :=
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
      freelyPackedNat%[0xc0084082008204000408620c00840820082,
        0x04200608400c0484482008204200608420c00c4082008004200408460c008408,
        0x2008204200608420c008448000a204200608422c00c4082008004200608620c0,
        0x084082008204204608400c0084080008204200608420c0084082008204200408,
        0x420c0084082008204204608420c008448200a20420060a420c00c40820080040,
        0x00608420c0084082008204220608420c0484080008204200608420c008408200,
        0x8204000608460c0084082008204204608420c048408200820420060a420c0084,
        0x082008204200608460c0084082008204220608400c0084082008204200608422]⟩,
    ⟨2,
      freelyPackedNat%[0x248000280000c20000a4000048000680000,
        0xc20000a0000248000680000c20000a4000248000680000820000a40002480006,
        0x80000c20000800002480206a0000c00000a400024a000280000c20000a400024,
        0x8000680000c2000084000248020680000c20000a600024a000680000c20000a4,
        0x000208000480040c20200a0000248000684000c20000a4000248000680000c20,
        0x000a4000008000480040c20000840002480006a4000c20000a40002480006800,
        0x00820000a4000048000680000c20000a4000248000680000c00000a400224800,
        0x0280000820000a4000208000480000c20000a4000248000680000c00000a4000]⟩,
    ⟨3,
      freelyPackedNat%[0x40040000000000000200000000000,
        0x0000000402000000000000000000000000000000000400000002000000002000,
        0x0000000000004004000000000000020000000000000004000020000000000000,
        0x0000000000000000000240000000000000000200000000000000040000000200,
        0x0000000000000000000000400000000000000000000000000000000000002000,
        0x0000000000000000000000000000004000020000000000000000000020000000,
        0x0000000000000200200000000000000000000000000000000000000000000000,
        0x0400000000000002000000000000400000000000000000000400002002000000]⟩,
    ⟨4,
      freelyPackedNat%[0x220000600000880000000042200,
        0x0044000088000000000220000440000880000000002200004000008800000000,
        0x0200000440000880020000002200004400008800000000002000044000088000,
        0x0000002200004400008800000000022000044000088000000000020000400000,
        0x8800000000422000044000088000000000220000040000880000000002200004,
        0x4000088000000000220000440000880000000002200000400008800000000002,
        0x0000640000880000000002000004400008800200000022000044000088000000,
        0x0002200004400008800000000020000044000088000000000220000040000880]⟩,
    ⟨5,
      freelyPackedNat%[0x40200000000000000000,
        0x2000000000000000000002000002000000000000000000400400000000000000,
        0x0020020000000000000000000000000000000000000000000000000004000000,
        0x0000000000000000000000000000000000000000000000000000000000040040,
        0x0000000000000000000000000000000000000000000000000000000000000002,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0040000040000000000000200000000000000000000000000000000000000000,
        0x0000000400000000000000000000000000000000000000000000000000000000]⟩,
    ⟨6,
      freelyPackedNat%[0x4000000000000000000000000000000000000000000000020000000000000000,
        0x0000000000000000000000000000000000000000000000000000200000000000,
        0x0000000002000000000000000000000000000000400000000000000000000000,
        0x0000000020000020000000000000000000000000000004000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000002000000000000000000002000000000000000000000]⟩,
    ⟨7,
      freelyPackedNat%[0x2000000000000000000,
        0x0000000000020000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000200000000000000000000000000000000000,
        0x0000400000000000000000000000000000000000000000000000000000000000,
        0x0000000004000000000000000020000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000400000002000000000000000000000000000000000000]⟩,
    ⟨8,
      freelyPackedNat%[
        0x200000000000000000000000000000000000000000000000,
        0x0000000000000002000000000000000000000000000000000000000000000000,
        3 × 0x0000000000000000000000000000000000000000000000000000000000000000
  ]⟩,
    ⟨9,
      freelyPackedNat%[0x20,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000002000000000000000400000000]⟩,
    ⟨14,
      freelyPackedNat%[0x200000000000000,
        0x0000000000000000000000002000000000000000000000000000000000000000]⟩]
private def candidate21GroupedFastMask138MultipleShiftCost (w : ℕ) :=
  135 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 138 multiple. -/
def candidate21GroupedFastMask138MultipleRows (r : Fin 1932) :=
  ShiftMaskRow.select candidate21GroupedFastMask138MultipleMasks r.val
private theorem candidate21GroupedFastMask138MultipleCover :
    detFortySixShiftWord7FastMultipleRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask138MultipleMasks =
      detFortySixShiftWord7FastMultipleRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask138MultipleGood (r : Fin 1932)
    (hr : candidate21GroupedFastMask138MultipleGuard r = true) :
    candidate21GroupedFastMask138Local.quotientGood
        ((r.val : ℤ) -
          (135 : ℤ) * (candidate21GroupedFastMask138MultipleRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 1932) (by decide) detFortySixShiftWord7.quotientGood
      (detFortySixShiftWord7.quotientGood_mod (P := 1932) (by decide) (by decide)
        (by decide))
      detFortySixShiftWord7FastMultipleValues
      candidate21GroupedFastMask138MultipleShiftCost
      candidate21GroupedFastMask138MultipleMasks
      candidate21GroupedFastMask138MultipleCover (by decide +kernel) r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask138MultipleShiftCost,
    candidate21GroupedFastMask138MultipleRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 138 multiple. -/
def candidate21GroupedFastMask138Multiple :
    NaturalShiftCase candidate21GroupedFastMask138Matrix oneTwoThreeCrossTwentyThreeMatrix
      23 135 1932
    where
  period_pos := by decide
  change := candidate21GroupedFastMask138Embedding
  change_checked := candidate21GroupedFastMask138Embedding_checked
  rows := candidate21GroupedFastMask138MultipleRows
  guard := candidate21GroupedFastMask138MultipleGuard
  allowed := fun _ ↦ True
  good := candidate21GroupedFastMask138Local.quotientGood
  good_mod :=
    candidate21GroupedFastMask138Local.quotientGood_mod (P := 1932) (by decide)
      (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask138Local.represents_quotient hg
  rows_checked := candidate21GroupedFastMask138MultipleGood

private def candidate21GroupedFastMask138Coeffs : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 23, 0, -2, -8, -3, -3, 10⟩

private def candidate21GroupedFastMask138UnitPoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x1181329123fcfbfeeeaa,
          0xfdff36bb2ffdef0a4eba98eb6ee04028211069ddaf7dfa7aab9abead4048048c],
        freelyPackedNat%[0x1e099e2998ee2e04b129,
          0x5ff0e9246f2d9f4ab46e1540e453777317573bc0be243af10ef5536626686a2e],
        freelyPackedNat%[0x3c3278821df1913a612,
          0x61c71f119017bd89b25e4772433d1587d43b272877aeb19628f3ed0295c9be0e],
        freelyPackedNat%[0x8ed200d028d4eee339b,
          0xdcc4ada43ea5882c4d190b0c7dcb01d591586113da27731d3541519926a6dd8c],
        freelyPackedNat%[0x13b48c8da8c46922f377,
          0x78e2891749612a3f2b616127b60b2b0152645a48981a83e24043a41c0c044d20],
        freelyPackedNat%[0x190a333200b3a9d408b4,
          0x09e80d4881055f9a28f2a0d0000c0e5e20004f6624c003f5ecbc000cfbe90000],
        freelyPackedNat%[0x7746f7d74a,
          0x4605f22226120040000000000000000000000000000000000000000000000000]],
      [0, 18889465931478580854848, 18889465931478580854784]⟩,
    ⟨[freelyPackedNat%[0x600082210004054c008,
          0x4000001200104100001210410468004400440050040002400010800084060040],
        freelyPackedNat%[0x17001ab2110300449041,
          0x0200c110000011451004220414000004004402521482038500504008800e044c],
        freelyPackedNat%[0x7000230110340105008,
          0x0000000000104040001602051008000000000042140203c00000800004080448],
        freelyPackedNat%[0x8a010024000c048,
          0x4000c112000050451002224010600000000000020000020000000000840e0040],
        freelyPackedNat%[0x10001800000300500000,
          0x0200001000100000001002050008004000000002100000450040400084060000],
        freelyPackedNat%[0x600000000004000d048,
          0x0200411000005105100410000000000000000010000000000000000000000000],
        115792089237316195423570985008687907853269984665640564039457584007913129639936],
      [freelyPackedNat%[0x87ec54cccfcbbaa2ea2,
          0xbdff36a92fedae0a4ea888aa6a87bf93deabe98dab7df83aab8a3eb21bb1fb33],
        freelyPackedNat%[0xf16009263435232db4,
          0x9cd92ec4db4e2eb0ede94d32a1955aa83b9915a1ea34083a552d3dd551407ba0],
        freelyPackedNat%[0x87e40da20c0fa32190,
          0x14f3304d518426984e814c2022018cb04e01e92ca35d2c32de2d1bc63251e9b2],
        freelyPackedNat%[0x8b5c1448418990a23a4,
          0x119a28a08201223280e1cc18018501a2b23a0d09401d40121b003a046ad04090],
        freelyPackedNat%[0x8bfc44040500f0327b6,
          0x193a24ed7ceb8a122081cdaac80505a9cd80042dcb200002930200005110b200],
        freelyPackedNat%[0x40000000640f2124b4,
          0x1dff1ecdd9eca4a0c70800000002f00000003080000000080000001300000000],
        freelyPackedNat%[0x88b0080800,
          0xa000000000000000000000000000000000000000000000000000000000000000]]⟩,
    ⟨[freelyPackedNat%[0x17a33fb133475471d5dd,
          0x5e50dd57dc5f55f5b5557755d17a646a65765e7254c713d5d5655d4dc44e1c8c],
        freelyPackedNat%[0x202000005100409004,
          0x02009011040101c0014421145118404020105e7054c113008020000d44481884],
        freelyPackedNat%[0x22024a3000001040000,
          0x010500008100010040000100040002040200010501124340c03400000884c000],
        freelyPackedNat%[0x100000000000002000,
          0x0000000080000000000000000008000000000000000000000000000000000000],
        freelyPackedNat%[0x80000000000000,
          0x0040000000000000000000000000000000000002000000000000000000000000],
        1606938044258990275541962092341162602522202993782792835301376],
      [89202980794122492566142873090593446560792576,
        191561942608236107294793378393807537418414606342160384]⟩,
    ⟨[],
      [freelyPackedNat%[0x1000000000,
          0x0000000000000000000200000004000000000000000004000000800020000040]]⟩⟩
private def candidate21GroupedFastMask138UnitValues : BitPlane.Words :=
  [freelyPackedNat%[0xffffffffff,
      0xfffffffffffffffffffffffffff0000000007fffffffffffffffffe000000000],
    freelyPackedNat%[0x1fffffffffffffffffff,
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
    freelyPackedNat%[0xaaaaaaaaa5555555555,
      0x5555555555555555555555555555555555555555555555555555554aaaaaaaaa],
    freelyPackedNat%[0x13333333336666666666,
      0x666666666666666666666666666666666666199999999a666666666ccccccccc],
    freelyPackedNat%[0x16969696962d2d2d2d2d,
      0x2d2d2d2d2d2d2d2d2d2d2d2d2d22d2d2d2d2b4b4b4b4b6d2d2d2d2da5a5a5a5a],
    freelyPackedNat%[0x4db24db2449b649b649,
      0xb649b649b649b649b649b649b6449b649b64d926d926d89b649b648c936c936c],
    freelyPackedNat%[0xdb692496d2492db6d24,
      0x92db6d2492db6d2492db6d2492d2492db6d24b6db4924a492db6d25a4925b6da],
    freelyPackedNat%[0x924db6db6b6db6db649,
      0x249249b6db6db649249249b6db649249249b6db6d924936db6db64936db6db6c],
    freelyPackedNat%[0xe38e38e3838e38e3871,
      0xc71c71c71c71c78e38e38e38e3871c71c71c71c71e38e38e38e3871c71c71c70],
    freelyPackedNat%[0xfc0fc0fc03f03f03f81,
      0xf81f81f81f81f80fc0fc0fc0fc07e07e07e07e07e03f03f03f03f81f81f81f80],
    freelyPackedNat%[0x1000fff0003ffc003ffe,
      0x001ffe001ffe000fff000fff0008007ff8000007ffc000003ffc000001ffe000],
    freelyPackedNat%[0x1fff0000003fffffc000,
      0x001fffffe000000ffffff000000fff8000007ff8000003ffc000001ffe000000],
    freelyPackedNat%[0xc000000000,
      0x001ffffffffffff0000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0xffffffffff,
      0xffe0000000000000000000000000000000000000000000000000000000000000]]
private def candidate21GroupedFastMask138UnitEdges : ℕ :=
  freelyPackedNat%[0xfffffffff7fffffffff,
    0xfffffffffffffffffffffffffff7ffffffffbffffffffdffffffffefffffffff]
private def candidate21GroupedFastMask138UnitStep : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate21GroupedFastMask138UnitStartPacked : Array ℕ :=
  #[15220917155221155889933464938655515622626410979354541424983932928,
    648906726974920895682436065726029660727234049081344, 366430252993531622824647589888]
private def candidate21GroupedFastMask138UnitStart (r : Fin 84) : ℕ :=
  ((candidate21GroupedFastMask138UnitStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask138UnitNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask138Coeffs
            candidate21GroupedFastMask138UnitPoints).check
        ⟨candidate21GroupedFastMask138UnitValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask138UnitSteps :
    BitPlane.stepCheck candidate21GroupedFastMask138UnitValues
        candidate21GroupedFastMask138UnitEdges candidate21GroupedFastMask138UnitStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask138UnitActive : List ℕ :=
  [2, 11, 23, 50, 71, 74]
private def candidate21GroupedFastMask138UnitActiveMask : ℕ :=
  0x4800004000000800804
private def candidate21GroupedFastMask138UnitR (r : Fin 84) :=
  BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask138Unit.cost r) r.val
    (candidate21GroupedFastMask138UnitStart r) candidate21GroupedFastMask138UnitEdges
    candidate21GroupedFastMask138UnitValues
private theorem candidate21GroupedFastMask138UnitRanges (r : Fin 84)
    (hg : candidate21GroupedFastMask138Unit.guard r = true) :
    BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask138Unit.cost r) r.val
        (candidate21GroupedFastMask138UnitStart r) candidate21GroupedFastMask138UnitEdges
        candidate21GroupedFastMask138UnitValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask138UnitShiftCost
      candidate21GroupedFastMask138UnitMasks candidate21GroupedFastMask138UnitCover
      candidate21GroupedFastMask138UnitActive candidate21GroupedFastMask138UnitActiveMask
      (by decide +kernel) (by decide +kernel) candidate21GroupedFastMask138UnitR _
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask138Unit.cost v = 0 ∨
      candidate21GroupedFastMask138Unit.cost v < v.val at hv
  simp only [candidate21GroupedFastMask138UnitR, BitPlane.rangeCheck, ite_eq_left hv]

private def candidate21GroupedFastMask138MultiplePoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x4235f3c46b2fdf00d6d93b1f90fc3,
          0xc61b9513e51afe5aa767d6fc39af4228f865f058e089b9256c6f895fdcc2276a],
        freelyPackedNat%[0x5e76eba11711dd8cf7899b421e895,
          0x5610b5150c443f37116adeb7764adde6d0cdef2e77c9904e5d45880868546c04],
        freelyPackedNat%[0x202be47012f68674aab1f142bdc14,
          0xb4cb84048ca64709c07afdec1695b712402c6e0d08d1821ae8d390bb4c9b89ae],
        freelyPackedNat%[0x338b3fc7f8915ad0f18909b8caca5,
          0xc34f6a3240797818ca7ee5643422b8cdc4de98f810e1e1ca9a687c38f54ca9c0],
        freelyPackedNat%[0x3c459fe920f8db63d13f52cd444e6,
          0x779fe9ad4352d01ca87a23bf4866f801c6d8bd95748a4c340073103a9f9fa000],
        freelyPackedNat%[0x305b7c79607c06fd2070223f2c102,
          0xf7df8aece36c2be35781050404eda032e6eed7842e18cfaff6b8f5c500348000],
        freelyPackedNat%[0x43b4000a090112612990083e047e2,
          0xafdf23fc03ad4dcfbdd77adbf0f1278c180024202681c0100974080140500048],
        freelyPackedNat%[0x75ebfdeded5ecf96d237f0e4df998,
          0x003014828c403020400100000386000000a121118025001009640000406c8048],
        freelyPackedNat%[0x102000001c00000000000,
          0x4000910100801c0000000000009ec0000000062213c000000058100000700000],
        713623846352980051943746520408972309112553472],
      [1684996666696914987166688442938726917102321526408785782267998896128,
        freelyPackedNat%[0x40000000,
          0x0000000000000000000000000000000001000000000000000000000000001001],
        freelyPackedNat%[0x20000000040000000,
          0x0000000010000000000000000000000000000000000000000000020000000011]]⟩,
    ⟨[freelyPackedNat%[0x500040100c45088608220840d82,
          0x80100000c4204809428142012101000cd004410080802104682a001546803002],
        freelyPackedNat%[0x400040180401024500201810084,
          0x400010004404481922004400420000464064412000802000a028140744423002],
        freelyPackedNat%[0x200000280c0405034704020858402,
          0x401000400424401822004401a200304610040121021260046008140042801000],
        freelyPackedNat%[0x1000200c044102830c00980cc02,
          0xc0001080c420498822004200000100028044000085d44000602a141202401000],
        freelyPackedNat%[0x201000200c0845838308000840182,
          0xc0000040800440881201470022001040c1440101015441040022140040400000],
        freelyPackedNat%[0x2050000810044102460c020814106,
          0x8100104080000800020005008001104201204001878660000820000000000000],
        freelyPackedNat%[0x500008140000010100021048404,
          0x40000000c000081020000000000000000020010187c440000020000000400000],
        freelyPackedNat%[0x80008000048180,
          0x0000000000000000400000000000200000000001830000000020000100000000],
        22300745198530663993557014690197433177079808,
        17126972312471518572699431633393941636592959488],
      [freelyPackedNat%[0x5221f385a3a1a21010f1184121279,
          0x360f8b1f09c3b6060976905410ae4a212413169860018e2904452b40993086c8],
        freelyPackedNat%[0x578dd60202c1983400b05927a1061,
          0x2209861f091a0240097010ae14ac02312898949460009a500381890800140664],
        freelyPackedNat%[0x4eab6e07a260124418c1c46723019,
          0x36e0013e21888244817ca83c184c44002a1b04ca2001944a1710a18099284799],
        freelyPackedNat%[0x5128a017c14218243010942600008,
          0x3c89800f13c39426806618a018b64f102c118cde10210eb913454108b8210e38],
        freelyPackedNat%[0x1800b596c01208703842940020260,
          0x3848462b301b1460843000320c4acfa10481300a3029028105d5002020384000],
        freelyPackedNat%[0x540138124001180000d2cd01a3019,
          0x06c44a0300c31224082418640c92083122130a425820104001540a0000180048],
        freelyPackedNat%[0x40ac1968003926028c0092700061,
          0x1800a8133050b0200008800000fc400000810012382180000000080000248000],
        freelyPackedNat%[0xa04021002b020100010040020000,
          0x20004c0200000200000000000046800004000002000180800000000000080000],
        freelyPackedNat%[0x200,
          0x00000000000020000000000000d8000000000002500000000000000000000000]]⟩,
    ⟨[freelyPackedNat%[0x40481000990100180020010600080,
          0x0000000009020000610200040000001000004078000090240040140200000000],
        freelyPackedNat%[0x2080000810000180020010600280,
          0x0008000008000000601000000000000000404028000010000000000004000000],
        freelyPackedNat%[0x200000100000000210000040,
          0x0000000004020000000000000000001000004038000000040000080200002000],
        freelyPackedNat%[0x80000010100180000010601040,
          0x0000000000000000402000000000001000000038000000000000000000000000],
        freelyPackedNat%[0x400000180100000020000000000,
          0x000000000c0200000000000400000000000000300000000000001c0200000000],
        freelyPackedNat%[0x1080,
          0x0000000000000000200000000000000000004010000000000000080000000000]],
      [freelyPackedNat%[0x14038c8362e2286020d0d061a0039,
          0x2a25030430c900668c4038600e080ea10e82a08400090ed3160501a8110c45f8],
        freelyPackedNat%[0x29904528020cc005834e063014c05,
          0x855264d8822443d2028d548bf0001148f139880000564101e086825022874a05],
        freelyPackedNat%[0x4000014400000000000000,
          0x1000000000100000000000000000400000000200000000000000000080000000]]⟩,
    ⟨[freelyPackedNat%[0x10000000001800000048100,
          0x4000900300801c000000000001ff800000000403ff8000000070000000400000],
        freelyPackedNat%[0x10000000001010000000200,
          0x4000000000801c00000000000202000000000003118000000070000000000000],
        freelyPackedNat%[0x2000000000000000000,
          0x0000090000002000000000000000000000000000000100000000000000300000]],
      [freelyPackedNat%[0x7fb7edefe6deffe7e7cfdef9b6c3f,
          0xbfff66fcf37dc3ff9fdffffbfc007fefffffbbc4007eeffbff8fe3fdff8fdfff]]⟩⟩
private def candidate21GroupedFastMask138MultipleValues : BitPlane.Words :=
  [freelyPackedNat%[0x6bb9f3fc673fcf879fdf3e898efc7,
      0x87dbe1f3f70effca976fd376fbfff37af90df87bffffe925edff5f5dfc812f6f],
    freelyPackedNat%[0x7e7e7e7f9ff9f3f9fe7fe7fe7fff9,
      0xf9fcffffcff3bfbf79bbbd9db7fffd9db7f64fbffff7f7ff527efcb7ebfffa93],
    freelyPackedNat%[0x5952db34b5ad554cb4cab59caa964,
      0xab2a4a9696a86aa94b5b6b4c515554abaa6ce2aaaaaca38f38abcaf2d62ba639],
    freelyPackedNat%[0x517fb48605b5feb2060eb6dfc359a,
      0x41726d3f39d6cc3291b6485539999ce293bf34cb3338c636e34d712c8d323120],
    freelyPackedNat%[0x32ce0c118c55cd8f93998c7427370,
      0x590e3b72b34e65d03e34a9a144b4bd03c15965e69694416ea95aeb17d4e9756b],
    freelyPackedNat%[0x42aad4d8b1665ab4bb6df0e13b5ac,
      0x95f04c68d664c96c223f5025ead924336c9836ccdb2e8aab83936eaf014d7c3e],
    freelyPackedNat%[0x59904da21dfa0bfa0353694932dda,
      0x148571a8f191710636b9f69660e1cd779f2248b0e3cf10cccd9c523467f199b2],
    freelyPackedNat%[0xdae955496b5d5556754ddbe88ad,
      0x40952b7da2aa54287afce739be54aa5a2562a5d256ad539cf8ca74b936555e74],
    freelyPackedNat%[0x292fff1ff9da00810716df1e8fbf,
      0xbf2ae6c040818c508321842031cc6c6235d3d3c9ce6b2360f6386f3e87b21f80],
    freelyPackedNat%[0x63630e1991d13270647989a5bcecf,
      0xa7d355717bcde9a0bc3f07c1c1694f83c15d22ee94b4436f092c77c147db6048],
    freelyPackedNat%[0x3838f89f1ce3e6e7389f5da64e71,
      0x99ecccff03b1dbdf003ef801ff24d003fa0121de4d9b3c0009646ffeb8480048],
    freelyPackedNat%[0x7c03f019ee003d806fe605ff93201,
      0xfe00ddfcfc81c7ffffc00001ff1c3ffc000127fe3c7efffff6e3800000380048],
    freelyPackedNat%[0x3ffee10103def940801dbdbf7e,
      0x2010897d7f3e2a2040010001fda95ffffb5ffd1356a5409009340801402c8000],
    freelyPackedNat%[0x7ffc001810303ffff3e7fa0048100,
      0x601044fcff7fd9dfbffefffe0364c000000123313264c090096c180140648048],
    freelyPackedNat%[0x1000203deffbf7fbdb93e7f,
      0xbfff768280401220400100000249600004a002225b4080000048100000480000],
    freelyPackedNat%[0x7ffffff7efefc0000810000048100,
      0x6010cd8180c036204001000002db200004a12112c92440900924080140248048],
    freelyPackedNat%[0x18103002100c1804246c180,
      0x4000890100802400000000000092400000000220924080000048100000480000],
    freelyPackedNat%[0x1000000000200,
      0x00001002000038000000000000e3800000000400e38100000070000000700000],
    5619787790029717109657223479686344418151890944,
    17126972312471518810383919176186954417224810496]
private def candidate21GroupedFastMask138MultipleEdges : ℕ :=
  freelyPackedNat%[0xc081801080e0c0212361c0,
    0x30086ec1c0601f102000800001fff00002509399fff2e04804be0c00a03e4024]
private def candidate21GroupedFastMask138MultipleStep : List Bool :=
  [false, false, true, false, true, false, false, true, true, false, true, true, false,
    true, false, true]

private def candidate21GroupedFastMask138MultipleStartPacked : Array ℕ :=
  #[freelyPackedNat%[0x38000,
      0x0000001a000003016000500012000401c0000028100000010000200000000000],
    freelyPackedNat%[0x11800440,
      0x0000843e00000003a000e00000000000036000d0640000000602e00000442000],
    679769281503207697418789827542935797382224271685065760507496087961348622336,
    freelyPackedNat%[0x1188a0,
      0x00010c84000000000000010480001f8007c001e8f000001d0e400001b8006200],
    freelyPackedNat%[0x188a80,
      0x029800000000000a200000009a00001300000000000000259280000001249000],
    freelyPackedNat%[0x36000000,
      0x000000000000000d6000019c000033000000000000c600000000000000000000],
    freelyPackedNat%[0xf00,
      0x0001d80000001d0000000000000000000000039800e400001c4000037800dc00],
    3540541981926921699483437014506397369687257074864818584886441400961597440,
    freelyPackedNat%[0x43000000,
      0x0428000000000010800000010600002080000408000000000000000000000000],
    freelyPackedNat%[0x4da68000,
      0x00000118000022c00000022800000000000000000000004480110000021c0000],
    64402279640268967115942635978553327036732740155093572594434048,
    freelyPackedNat%[0x29c000,
      0x05300000005280000000000000000000148000028d4400508000000000000000],
    2464227122643490191878543282571594646914022996284741718533096615469629132800,
    freelyPackedNat%[0x16a0,
      0x0000000000000000000002d16600590000000000016200000015e00000000000],
    freelyPackedNat%[0x5faf5780,
      0x0002ec00005d00000005c8000000000000000000017000002dc00005b0000000],
    40804977757868542293343460567878977718283473912604689774545993728,
    freelyPackedNat%[0x1a20,
      0x0000000000000000000000000000003419e00670000000000019000000018e00],
    631555779545675206260356745289917458165644747455070208,
    freelyPackedNat%[0x1b00,
      0x0000000000000000000000000000000000000003540000003500000000000000],
    2489119976079194032565650730719919517851510223360,
    174189573156980400822350752092961563523890437931647052546048,
    freelyPackedNat%[0x1ca0,
      0x000001c8000000000000000000000000000000000000000038c0000003880000],
    freelyPackedNat%[0x1da0,
      0x0003a4000000000000000000000000000000000000000000001cc00000000000],
    freelyPackedNat%[0x3c8000,
      0x0000000000000000000000000000000000000788000000780000000000000000],
    13372133547100522854234903251745207686326430720340375967042321434142208, 0,
    freelyPackedNat%[0x3f0000,
      0x0003ec00000000000000000000000000000000000000007d00000007c8000000],
    200867255535285369735865419700004228692952344301069907525632,
    freelyPackedNat%[0x80800000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    7205423186153799566958719488127442108361133336109826762851286072525062144,
    14504451414591893174886251179199685616411478415597946751476930147650560,
    freelyPackedNat%[0x8a000000,
      0x0898000000000000000000000000004400000000000000000000000000000000],
    113289132121895696259518938778440091165038160378653005949435904,
    47353747702096851143148004706722250752,
    4070815637308429971353815708473993779890767847767681728691785365375827312640,
    1701187905877841468390857882641971831173971655524352,
    48849128845804088859519355998330421248,
    freelyPackedNat%[0x25a0,
      0x0000000000960000000958025400004a40000000000000000000000000000000],
    26031601069829364166930198452374501064704, 10836786603517440,
    8585772455407461352496714452194722155734791946081778030614479883590434816,
    freelyPackedNat%[0x2760,
      0x0000000000000000000000000000000000000004e80000004e40000000000000],
    161792, 13894409606317315785572800445491935419826176,
    freelyPackedNat%[0x2860,
      0x0000028400000000000000000000000000000000000000005040000005000000],
    17470045440313614586944225776388720676516869585806290967755139441491968,
    freelyPackedNat%[0x528000,
      0x0000000000000000000000028e00000000000a30000000a28000000000000000],
    freelyPackedNat%[0x53c000,
      0x0000029c00000029a000000000000000000000000298000000000000052c0000],
    0,
    freelyPackedNat%[0x550000,
      0x00054c0000000000000000000000000000000000000000a90000000a88000000],
    271484650059413146667766341825453268677374238865733105745920,
    freelyPackedNat%[0xad800000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    9690051871034558636431062864622423453361196639382342188394599210639425536,
    4041965465801930568471926362149859411709801791488,
    freelyPackedNat%[0xb2000000,
      0x0b18000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0x2ce0,
      0x0000000000005980000005940000000000000000000000000000000000000000],
    2116254370855207406972246302528532719288391261224960,
    5145058652709319937035012046326160444748172886865394045953240944463551922176,
    2155520809408009630379877070771571112076255051120640, 894605106527808622583349248, 0]
private def candidate21GroupedFastMask138MultipleStart (r : Fin 1932) : ℕ :=
  ((candidate21GroupedFastMask138MultipleStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask138MultipleNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask138Coeffs
            candidate21GroupedFastMask138MultiplePoints).check
        ⟨candidate21GroupedFastMask138MultipleValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask138MultipleSteps :
    BitPlane.stepCheck candidate21GroupedFastMask138MultipleValues
        candidate21GroupedFastMask138MultipleEdges
        candidate21GroupedFastMask138MultipleStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask138MultipleActivePart0 : List ℕ :=
  [1, 5, 7, 10, 11, 14, 15, 17, 19, 21, 22, 25, 30, 33, 34, 37, 38, 42, 43, 45, 51, 53,
    57, 58, 61, 63, 65, 66, 67, 74, 79, 83, 85, 86, 89, 90, 91, 97, 99, 102, 103, 106,
    107, 109, 111, 113, 114, 121, 122, 125, 126, 129, 130, 134, 135, 142, 145, 149, 155,
    157, 158, 169, 175, 178]
private def candidate21GroupedFastMask138MultipleActivePart1 : List ℕ :=
  [181, 191, 193, 195, 198, 201, 203, 214, 218, 221, 226, 227, 237, 241, 247, 249, 250,
    267, 270, 273, 277, 283, 287, 290, 293, 295, 306, 310, 313, 318, 319, 329, 333, 339,
    341, 342, 359, 361, 362, 365, 375, 379, 382, 385, 387, 398, 402, 405, 410, 411, 421,
    425, 431, 433, 434, 445, 451, 454, 457, 467, 471, 474, 477, 478]
private def candidate21GroupedFastMask138MultipleActivePart2 : List ℕ :=
  [479, 490, 493, 494, 497, 502, 503, 513, 517, 523, 525, 526, 541, 559, 563, 582, 586,
    605, 609, 625, 646, 651, 655, 661, 674, 678, 697, 701, 709, 730, 733, 743, 747, 766,
    769, 770, 781, 789, 793, 835, 839, 858, 862, 881, 885, 927, 931, 934, 950, 954, 961,
    973, 977, 982, 985, 1006, 1019, 1023, 1030, 1033, 1042, 1046, 1065, 1066]
private def candidate21GroupedFastMask138MultipleActivePart3 : List ℕ :=
  [1069, 1111, 1115, 1129, 1134, 1138, 1157, 1161, 1165, 1198, 1201, 1203, 1207, 1213,
    1226, 1230, 1249, 1253, 1295, 1299, 1306, 1318, 1322, 1341, 1345, 1387, 1391, 1410,
    1414, 1433, 1437, 1465, 1479, 1483, 1489, 1502, 1506, 1513, 1525, 1529, 1534, 1571,
    1575, 1594, 1598, 1606, 1609, 1617, 1621, 1663, 1667, 1681, 1686, 1690, 1705, 1709,
    1713, 1755, 1759, 1778, 1782, 1789, 1801, 1805]
private def candidate21GroupedFastMask138MultipleActivePart4 : List ℕ :=
  [1810, 1847, 1851, 1861, 1870, 1873, 1874, 1893, 1897]
private def candidate21GroupedFastMask138MultipleActive : List ℕ :=
  candidate21GroupedFastMask138MultipleActivePart0 ++
          candidate21GroupedFastMask138MultipleActivePart1 ++
        candidate21GroupedFastMask138MultipleActivePart2 ++
      candidate21GroupedFastMask138MultipleActivePart3 ++
    candidate21GroupedFastMask138MultipleActivePart4
private def candidate21GroupedFastMask138MultipleActiveMask : ℕ :=
  freelyPackedNat%[0x220000640200880000000042200,
    0x2044000088000000000222000442000880000000002202404400008800000000,
    0x4220020440020880020000002200004400008800000000022000044004088000,
    0x0000002200004400208a40000000222000044200088000000000260000440240,
    0x8800400002422002044000488000000000220000440000880000000002202006,
    0x4000088024000020220000440020884000020002200004400008800020006822,
    0x00c26400e4880248200682200c24400a4880268000682200c24400a488224800,
    0x0682200c24400a4a80248200682240c66606acca0e68840ea6282c66426acca2]
private def candidate21GroupedFastMask138MultipleR (r : Fin 1932) :=
  BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask138Multiple.cost r) r.val
    (candidate21GroupedFastMask138MultipleStart r)
    candidate21GroupedFastMask138MultipleEdges candidate21GroupedFastMask138MultipleValues
private def candidate21GroupedFastMask138MultipleActiveTest (i : ℕ) : Bool :=
  if h : i < 1932 then candidate21GroupedFastMask138MultipleR ⟨i, h⟩ else true
private theorem candidate21GroupedFastMask138MultipleActivePart0Valid :
    candidate21GroupedFastMask138MultipleActivePart0.all
        candidate21GroupedFastMask138MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask138MultipleActivePart1Valid :
    candidate21GroupedFastMask138MultipleActivePart1.all
        candidate21GroupedFastMask138MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask138MultipleActivePart2Valid :
    candidate21GroupedFastMask138MultipleActivePart2.all
        candidate21GroupedFastMask138MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask138MultipleActivePart3Valid :
    candidate21GroupedFastMask138MultipleActivePart3.all
        candidate21GroupedFastMask138MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask138MultipleActivePart4Valid :
    candidate21GroupedFastMask138MultipleActivePart4.all
        candidate21GroupedFastMask138MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask138MultipleActiveValid :
    candidate21GroupedFastMask138MultipleActive.all
        candidate21GroupedFastMask138MultipleActiveTest =
      true :=
  by
  simp only [candidate21GroupedFastMask138MultipleActive, List.all_append,
    candidate21GroupedFastMask138MultipleActivePart0Valid,
    candidate21GroupedFastMask138MultipleActivePart1Valid,
    candidate21GroupedFastMask138MultipleActivePart2Valid,
    candidate21GroupedFastMask138MultipleActivePart3Valid,
    candidate21GroupedFastMask138MultipleActivePart4Valid, Bool.true_and]
private theorem candidate21GroupedFastMask138MultipleRanges (r : Fin 1932)
    (hg : candidate21GroupedFastMask138Multiple.guard r = true) :
    BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask138Multiple.cost r) r.val
        (candidate21GroupedFastMask138MultipleStart r)
        candidate21GroupedFastMask138MultipleEdges
        candidate21GroupedFastMask138MultipleValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask138MultipleShiftCost
      candidate21GroupedFastMask138MultipleMasks
      candidate21GroupedFastMask138MultipleCover
      candidate21GroupedFastMask138MultipleActive
      candidate21GroupedFastMask138MultipleActiveMask (by decide +kernel)
      (by decide +kernel) candidate21GroupedFastMask138MultipleR _
      candidate21GroupedFastMask138MultipleActiveValid r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask138Multiple.cost v = 0 ∨
      candidate21GroupedFastMask138Multiple.cost v < v.val at hv
  simp only [candidate21GroupedFastMask138MultipleR, BitPlane.rangeCheck, ite_eq_left hv]

theorem candidate21GroupedFastMask138_universal :
    Universal candidate21GroupedFastMask138Matrix.toQuadraticForm' := by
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
    have hRep := candidate21GroupedFastMask138Multiple.represents_of_bitplane_initials
        candidate21GroupedFastMask138Coeffs (by decide +kernel)
        candidate21GroupedFastMask138MultiplePoints candidate21GroupedFastMask138MultipleValues
        candidate21GroupedFastMask138MultipleEdges candidate21GroupedFastMask138MultipleStep
        candidate21GroupedFastMask138MultipleStart candidate21GroupedFastMask138MultipleNumbers
        candidate21GroupedFastMask138MultipleSteps (by decide +kernel)
        candidate21GroupedFastMask138MultipleRanges (n := k) hk (by trivial) (by
          apply decide_eq_true
          change (k % 1932) % 4 ≠ 0 ∧ (k % 1932) % 23 ≠ 0
          simpa only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 1932),
            Nat.mod_mod_of_dvd k (by decide : 23 ∣ 1932)] using And.intro hk4 hk23)
    simpa only [heq] using hRep
  · have hRep := candidate21GroupedFastMask138Unit.represents_of_bitplane_initials
        candidate21GroupedFastMask138Coeffs (by decide +kernel)
        candidate21GroupedFastMask138UnitPoints candidate21GroupedFastMask138UnitValues
        candidate21GroupedFastMask138UnitEdges candidate21GroupedFastMask138UnitStep
        candidate21GroupedFastMask138UnitStart candidate21GroupedFastMask138UnitNumbers
        candidate21GroupedFastMask138UnitSteps (by decide +kernel)
        candidate21GroupedFastMask138UnitRanges (n := n) hn (p) (by
          apply decide_eq_true
          change (n % 84) % 4 ≠ 0
          simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 84)] using hn4)
    simpa only [one_mul] using hRep

theorem candidate21GroupedFastMask138_target_universal :
    Universal (candidate21FullUpgradeQuadTarget 138).toQuadraticForm' :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := candidate21FullUpgradeQuadTarget 138) (B :=
      candidate21GroupedFastMask138Matrix) (by decide +kernel)
  rw [he]
  exact candidate21GroupedFastMask138_universal

/-- The integral matrix for the candidate 21 grouped fast mask 182 computation. -/
def candidate21GroupedFastMask182Matrix : ShiftQuaternary :=
  ![![1, 0, -2, -6], ![0, 2, -3, -7], ![0, 0, 5, 10], ![0, 0, 0, 23]]

/-- The packed integer data used for candidate 21 grouped fast mask 182 embedding. -/
def candidate21GroupedFastMask182Embedding : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 74], ![0, 1, 1, 44], ![0, 0, 1, 5], ![0, 0, 0, 23]]

theorem candidate21GroupedFastMask182Embedding_checked :
    matrixSubformCheck candidate21GroupedFastMask182Matrix
        (scaledTernaryPlusMatrix oneTwoThreeCrossTwentyThreeMatrix 1 4094)
        candidate21GroupedFastMask182Embedding =
      true :=
  by decide +kernel

/-- The packed integer data used for candidate 21 grouped fast mask 182 local. -/
abbrev candidate21GroupedFastMask182Local :=
  detFortySixShiftWord7

/-- The packed integer data used for candidate 21 grouped fast mask 182 unit guard. -/
def candidate21GroupedFastMask182UnitGuard (r : Fin 84) : Bool :=
  decide (r.val % 4 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 182 unit masks. -/
def candidate21GroupedFastMask182UnitMasks : List ShiftMaskRow :=
  [⟨0, 0xeea6eeeeaeeeeee6ee6ea⟩, ⟨1, 0x4800004000000800804⟩]
private def candidate21GroupedFastMask182UnitShiftCost (w : ℕ) :=
  4094 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 182 unit. -/
def candidate21GroupedFastMask182UnitRows (r : Fin 84) :=
  ShiftMaskRow.select candidate21GroupedFastMask182UnitMasks r.val
private theorem candidate21GroupedFastMask182UnitCover :
    detFortySixShiftWord7FastUnitRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask182UnitMasks =
      detFortySixShiftWord7FastUnitRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask182UnitGood (r : Fin 84)
    (hr : candidate21GroupedFastMask182UnitGuard r = true) :
    candidate21GroupedFastMask182Local.localGood
        ((r.val : ℤ) - (4094 : ℤ) * (candidate21GroupedFastMask182UnitRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 84) (by decide) detFortySixShiftWord7.localGood
      (detFortySixShiftWord7.localGood_mod (P := 84) (by decide) (by decide))
      detFortySixShiftWord7FastUnitValues candidate21GroupedFastMask182UnitShiftCost
      candidate21GroupedFastMask182UnitMasks candidate21GroupedFastMask182UnitCover
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask182UnitShiftCost,
    candidate21GroupedFastMask182UnitRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 182 unit. -/
def candidate21GroupedFastMask182Unit :
    NaturalShiftCase candidate21GroupedFastMask182Matrix oneTwoThreeCrossTwentyThreeMatrix
      1 4094 84
    where
  period_pos := by decide
  change := candidate21GroupedFastMask182Embedding
  change_checked := candidate21GroupedFastMask182Embedding_checked
  rows := candidate21GroupedFastMask182UnitRows
  guard := candidate21GroupedFastMask182UnitGuard
  allowed := fun k ↦ k % 23 ≠ 0
  good := candidate21GroupedFastMask182Local.localGood
  good_mod :=
    candidate21GroupedFastMask182Local.localGood_mod (P := 84) (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [one_mul, oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask182Local.represents_unit_of_multiple_shift (c := 4094)
        (w := w) (by decide) h hg
  rows_checked := candidate21GroupedFastMask182UnitGood

/-- The packed integer data used for candidate 21 grouped fast mask 182 multiple guard. -/
def candidate21GroupedFastMask182MultipleGuard (r : Fin 1932) : Bool :=
  decide (r.val % 4 ≠ 0 ∧ r.val % 23 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 182 multiple masks. -/
def candidate21GroupedFastMask182MultipleMasks : List ShiftMaskRow :=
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
      freelyPackedNat%[0x600800e0020040240200480600800e00200,
        0xe0240280480600800e00220c0242280480600000600200402402804c0600800e,
        0x00200e0240280484600800e00220c0240280480602800600200c024024040060,
        0x0800e00200c0244280484600800e00200c0242280480602800e00200402402c0,
        0x400600800e00200e0264280480600800e04220c0240280480600800600200c02,
        0x40280480600800e00200c0260280484600800e04200c0240280480602000e002,
        0x00c02402c0440600800e00200c0244280480600800e00200c024028048060000,
        0x0e00200c02402004c0600800e00200c0260280480600800e04200c0242280480]⟩,
    ⟨2,
      freelyPackedNat%[0x400400a2480044000288200400400a0080,
        0x044000288200000440a2080004000088000400400a2480040000288200402400,
        0xa2080044000288200400440a2080044000288020400400a2080040000288a004,
        0x00400a0080044000288200000000a20800440002882004004008248004400028,
        0x8a00400400a2080044000288200400040a208004400028800040040082080040,
        0x000288200400400a2080044000288200400400a2080004000088200400400a20,
        0x80044000288a00402400a2080044000288200400000a20800040000882204004,
        0x0082080044000288200402400a0080044000288200000400a208004400028822]⟩,
    ⟨3,
      freelyPackedNat%[0x80000000000040000,
        0x0000000000004000000000000000020020000800800000000000000000000000,
        0x4000000000000000020020000000000000000200000008000000000008000000,
        0x0000000000000000000000400600000000000000000000000000000000000000,
        0x0000000000400400000000000000004000000000000000020000000800000000,
        0x0000000000000000004000000000000000020000000000000200000008000000,
        0x0000000000000000000000000000000000000200400000000000002000000080,
        0x0000000000000800000000000000400000000000006000000000000000000000]⟩,
    ⟨4,
      freelyPackedNat%[0x80800000000280000004200808000000000,
        0x0200040400080800000000202000404000808400000002820004040008080000,
        0x0000202000404000808000000002020004000008084000000020200000420080,
        0x8000000002020004040008080000000020200040400080800000000282000404,
        0x0008080000000020200040400080800000000202000404000808400000002000,
        0x0040400080800000000002000404000808000000002020004040008080000000,
        0x0200000404000808000000000020004040008080000000020200040000080800,
        0x0000002020000042008080000000020200040400080800000000202000400000]⟩,
    ⟨5,
      freelyPackedNat%[0x2000000000000000000000,
        0x0000000000000400000000004000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000040000000000000000000000000000,
        0x0000000000000000000000000000000000000000200000000002000000000000,
        0x0000000000000000000000000000000000000000000002000000000020000020,
        0x0000000000000000000000000000000004000000000040000000000000000000,
        0x0002000000000000000000000000000000000040000000000400000600000000,
        0x0020000000000000000000000000000000000000000000000000000000004000]⟩,
    ⟨6,
      freelyPackedNat%[
        0x400000000000000002,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000040000000,
        2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000200000000000000000000000000000000000000000000,
        0x0000000000000000000000002000000000000000000000000000000000000000,
        0x0000000000004000000000000000000000000000000000000000000000000000
  ]⟩,
    ⟨7,
      freelyPackedNat%[
        0x2000,
        0x0000000000000000000000000000000000000000000000004000000000000000,
        0x0000000000000000000000000000000000000000000000000000040000000000,
        0x0000002000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000004,
        2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000020000000000000000000000000000000000000
  ]⟩]
private def candidate21GroupedFastMask182MultipleShiftCost (w : ℕ) :=
  178 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 182 multiple. -/
def candidate21GroupedFastMask182MultipleRows (r : Fin 1932) :=
  ShiftMaskRow.select candidate21GroupedFastMask182MultipleMasks r.val
private theorem candidate21GroupedFastMask182MultipleCover :
    detFortySixShiftWord7FastMultipleRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask182MultipleMasks =
      detFortySixShiftWord7FastMultipleRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask182MultipleGood (r : Fin 1932)
    (hr : candidate21GroupedFastMask182MultipleGuard r = true) :
    candidate21GroupedFastMask182Local.quotientGood
        ((r.val : ℤ) -
          (178 : ℤ) * (candidate21GroupedFastMask182MultipleRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 1932) (by decide) detFortySixShiftWord7.quotientGood
      (detFortySixShiftWord7.quotientGood_mod (P := 1932) (by decide) (by decide)
        (by decide))
      detFortySixShiftWord7FastMultipleValues
      candidate21GroupedFastMask182MultipleShiftCost
      candidate21GroupedFastMask182MultipleMasks
      candidate21GroupedFastMask182MultipleCover (by decide +kernel) r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask182MultipleShiftCost,
    candidate21GroupedFastMask182MultipleRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 182 multiple. -/
def candidate21GroupedFastMask182Multiple :
    NaturalShiftCase candidate21GroupedFastMask182Matrix oneTwoThreeCrossTwentyThreeMatrix
      23 178 1932
    where
  period_pos := by decide
  change := candidate21GroupedFastMask182Embedding
  change_checked := candidate21GroupedFastMask182Embedding_checked
  rows := candidate21GroupedFastMask182MultipleRows
  guard := candidate21GroupedFastMask182MultipleGuard
  allowed := fun _ ↦ True
  good := candidate21GroupedFastMask182Local.quotientGood
  good_mod :=
    candidate21GroupedFastMask182Local.quotientGood_mod (P := 1932) (by decide)
      (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask182Local.represents_quotient hg
  rows_checked := candidate21GroupedFastMask182MultipleGood

private def candidate21GroupedFastMask182Coeffs : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 23, 0, -2, -6, -3, -7, 10⟩

private def candidate21GroupedFastMask182UnitPoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x225181329,
          0x123a4eb898eb6eeb480402821103eb69ddaf7dfbeaa7aab9abeac06d4048048c],
        freelyPackedNat%[0xbade099e2,
          0x998ab46c1540e45c7177773175734c3bc0be243aa2af10ef5536ae2626686a6e],
        freelyPackedNat%[0x36a3c3278,
          0x8219b25c47724331bdd1587d43b794a72877aeb0c1d9628f36d1848295c9be0e],
        freelyPackedNat%[0x75a8ed200,
          0xd02c4d1b0b0c7dc900f01d5915857f6113da2771d531d3541d1846d926a6dd8c],
        freelyPackedNat%[0xdfb3b48c8,
          0xda8f2b616127b60a19b2b0152644fe5a48981a83913e24043a4064fc0c044d60],
        freelyPackedNat%[0x7390a333,
          0x200a28f2a0d000019fc0e5e2000673cf6624c00399ff5ecbc001eaecfbe90000],
        25108406941546723055343157692830665664409421777856138051584],
      [316912650057057350374175801344]⟩,
    ⟨[freelyPackedNat%[0x112600082,
          0x2100001010410464008004400440000050040001002400010000208084060000],
        freelyPackedNat%[0x1137001ab,
          0x21151004220414080000004004441082521482001438500504006068800e040c],
        freelyPackedNat%[0x110700023,
          0x0110001602051000008000000004100042140201003c00000000406004080408],
        freelyPackedNat%[0x1000008a,
          0x01051002224010680000000000001000020000000420000000006000840e0000],
        freelyPackedNat%[0x1000180,
          0x0000001002050000008004000004000002100001100450040400602084060000],
        freelyPackedNat%[0x100600000,
          0x0005100410000008000000000000008010000000040000000000000000000000]],
      [freelyPackedNat%[0xcc887ec54,
          0xccca4ea888aa6a80b73bf93deabbeb698dab7dfaea83aab8abeb1f123bb1fb73],
        freelyPackedNat%[0xa2c0f1600,
          0x9260ede94d32a193ed55aa83b9926515a1ea340ae943a552dbdc941571407ba0],
        freelyPackedNat%[0x4087e40,
          0xda284e814c2022012418cb04e0196a692ca35d2c41c32de2d1bd02063251e9f2],
        freelyPackedNat%[0xe808b5c14,
          0x484280e1cc18018345101a2b23a1e10d09401d4222c121b003a013046ad04090],
        freelyPackedNat%[0x208bfc44,
          0x04022081cdaac8011c505a9cd80101042dcb200200c02930200002005110b200],
        freelyPackedNat%[0xe8c040000,
          0x0000c70800000002e22f000000028c30800000006a00800000019d1300000000]]⟩,
    ⟨[freelyPackedNat%[0x3357a33fb,
          0x1335b5557755d17f4ea646a6576534de7254c713d57d5d5655d4ecedc44e1c8c],
        freelyPackedNat%[0x4020200,
          0x000001442114511404840402010514de7054c110003008020000c4ad44481884],
        freelyPackedNat%[0x2222024a,
          0x300040000100040020002040200141010501124041340c03400048000884c000],
        freelyPackedNat%[0x10000,
          0x0000000000000000008000000001000000000000000000000000000000000000],
        926336713898529563388567880069503262826162535781116082147406479677425597808640],
      [6129982163463555433433388425513886792108767615750504512,
        53919893334301279589334030174039261347274288845081144962207220498432]⟩,
    ⟨[], [53919893334307409571497493729472694735699802731873253729822971002944]⟩⟩
private def candidate21GroupedFastMask182UnitValues : BitPlane.Words :=
  [28269553036454048839704993825172880842197216012479531438439211738224132096,
    freelyPackedNat%[0xfffffffff,
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
    freelyPackedNat%[0xaaaaaaaaa,
      0xaaa5555555555555555555555555555555555555555555555554aaaaaaaaaaaa],
    freelyPackedNat%[0x333333333,
      0x333666666666666666666666666199999999999a666666666666cccccccccccc],
    freelyPackedNat%[0x969696969,
      0x696d2d2d2d2d2d2d2d2d2d2d2d2cb4b4b4b4b4b52d2d2d2d2d2c5a5a5a5a5a5a],
    freelyPackedNat%[0xdb24db24d,
      0xb249b649b649b649b649b649b64926d926d926d9b649b649b648936c936c936c],
    freelyPackedNat%[0x496db6924,
      0x96d492db6d2492db6d2492db6d24924b6db4924b6d2492db6d25b6da4925b6da],
    freelyPackedNat%[0x924924db6,
      0xdb69249249b6db6db649249249b6db6db6d9249249b6db6db64924936db6db6c],
    freelyPackedNat%[0xe38e38e38,
      0xe38e38e38e38e38e3871c71c71c71c71c71e38e38e38e38e3871c71c71c71c70],
    freelyPackedNat%[0xfc0fc0fc0,
      0xfc0fc0fc0fc0fc0fc07e07e07e07e07e07e03f03f03f03f03f81f81f81f81f80],
    freelyPackedNat%[0xfff000fff,
      0x000fff000fff000fff8007ff8007ff8007ffc003ffc003ffc001ffe001ffe000],
    freelyPackedNat%[0xffffff000,
      0x000ffffff000000ffffff8000007fffff8000003fffffc000001fffffe000000]]
private def candidate21GroupedFastMask182UnitEdges : ℕ :=
  freelyPackedNat%[0x7ffffffff,
    0xfff7fffffffffff7fffffffffffbfffffffffffdfffffffffffeffffffffffff]
private def candidate21GroupedFastMask182UnitStep : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate21GroupedFastMask182UnitStartPacked : Array ℕ :=
  #[2402953008077713729905888138586849565395428851951402483712,
    3278209544184001601805750586079309141379121152, 294977914109257950062182400]
private def candidate21GroupedFastMask182UnitStart (r : Fin 84) : ℕ :=
  ((candidate21GroupedFastMask182UnitStartPacked.getD (r.val / 32) 0) >>>
      (8 * (r.val % 32))) %
    256

private theorem candidate21GroupedFastMask182UnitNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask182Coeffs
            candidate21GroupedFastMask182UnitPoints).check
        ⟨candidate21GroupedFastMask182UnitValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask182UnitSteps :
    BitPlane.stepCheck candidate21GroupedFastMask182UnitValues
        candidate21GroupedFastMask182UnitEdges candidate21GroupedFastMask182UnitStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask182UnitActive : List ℕ :=
  [2, 11, 23, 50, 71, 74]
private def candidate21GroupedFastMask182UnitActiveMask : ℕ :=
  0x4800004000000800804
private def candidate21GroupedFastMask182UnitR (r : Fin 84) :=
  BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask182Unit.cost r) r.val
    (candidate21GroupedFastMask182UnitStart r) candidate21GroupedFastMask182UnitEdges
    candidate21GroupedFastMask182UnitValues
private theorem candidate21GroupedFastMask182UnitRanges (r : Fin 84)
    (hg : candidate21GroupedFastMask182Unit.guard r = true) :
    BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask182Unit.cost r) r.val
        (candidate21GroupedFastMask182UnitStart r) candidate21GroupedFastMask182UnitEdges
        candidate21GroupedFastMask182UnitValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask182UnitShiftCost
      candidate21GroupedFastMask182UnitMasks candidate21GroupedFastMask182UnitCover
      candidate21GroupedFastMask182UnitActive candidate21GroupedFastMask182UnitActiveMask
      (by decide +kernel) (by decide +kernel) candidate21GroupedFastMask182UnitR _
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask182Unit.cost v = 0 ∨
      candidate21GroupedFastMask182Unit.cost v < v.val at hv
  simp only [candidate21GroupedFastMask182UnitR, BitPlane.rangeCheck, ite_eq_left hv]

private def candidate21GroupedFastMask182MultiplePoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x27156e44864061318ea4ff22a9d8723e3a5fd51d,
          0xef6271120de308ff193fb3b99aa9fe6646186ec193d2bffc2532b5a8ffc56d16],
        freelyPackedNat%[0x3f1e1acabfe681cb4b13db457b0f27034be2fa4e,
          0x2d92a1fc85dfbf6a0bc3580ec7a5cc0fee68331336260b9c5765dc27453bde8c],
        freelyPackedNat%[0x3255250a8a0f3ed1975d81be8030c8d2444e2a0b,
          0x0f4017d9c4287b6820059751899c76d52bc4e00b9746a6a44ef62489df928d96],
        freelyPackedNat%[0xf281a1818afe1c0ef491a07d6a95aec34684a02,
          0xf40c0169a56a47e324c14ed2259ef79b7c5889399dd27920fed9dfc14bb44848],
        freelyPackedNat%[0x2a0851308897bce417852795cebe032b0362446b,
          0x42efd7221a051f61e8610fd9b9f90930129084a1154dd4d701228481568ff0c0],
        freelyPackedNat%[0x2a9949a29df8bea06a32e45010290b0a0768fe79,
          0xaff7a50f872be19d5f9e852641900700015090333b75fb33df5d7b4e20080000],
        freelyPackedNat%[0x152cfc5b452a638187b0341000a90b2b8528d77e,
          0xd7fffeebfffafebeb77e7ffd7e7de4fe78afe6d0008006042082082001002040],
        freelyPackedNat%[0x1fb727b7dad5dc7a68dec3efff56f5fecddba0d4,
          0x0c911290a910202644240224440800901090c488209000042082002001082000],
        freelyPackedNat%[0x41900000600004032018000000000000003800,
          0x0000000000000000000004000000000100000010000007000000000000000080]],
      [336719690685623434772561788929, 0, 19807040628566084467105464352]⟩,
    ⟨[freelyPackedNat%[0x240004942300012200466000000140020204045,
          0x5802001018010c40001600101a05800004000010020000508110002c40024010],
        freelyPackedNat%[0x20a00085c304012100106080021118000c05044,
          0x480202190800120000800800100c800010010010020000418004004410004000],
        freelyPackedNat%[0xa08800156405010020560090021048200c04005,
          0x588600141080164000920810020480201400801000000011810c00e040002010],
        freelyPackedNat%[0xa4a80085e305010300100090020108220e01441,
          0x5000021500801a0000820808100484004000000010000001000c004410000000],
        freelyPackedNat%[0xa4880001e304002300564090020110020604440,
          0x400200091880020000800008100880000401801000000000910000e000002000],
        freelyPackedNat%[0x80a900014400000320502080020050020600004,
          0x4000000010811c0000800000020c000004008000020000400000002000000000],
        freelyPackedNat%[0x4a900006000012120104000001000000400005,
          0x1800020408000040000000000008040010008010000000000000000000000000],
        freelyPackedNat%[0x200004800100000000000000000000020001400,
          0x0800000000010000000000000000040000000000000000000000000000000000],
        freelyPackedNat%[0x20000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000]],
      [freelyPackedNat%[0x25254192a0000d0d810a91368804a268d21aaa98,
          0xa658d1e226680092af212286e1b0394380182e6bc0f2b6042821f7018ad51564],
        freelyPackedNat%[0x15a028a48107afcccc1888549716e868d71502b2,
          0x04018c200436a0a4532145c4e5f0701fa9cc20416d3df70c46c12e1327f40d6e],
        freelyPackedNat%[0x5950500a10286ed48ba18e68cc4ea1c4003a93a,
          0x241904e06668e01e5221e7a66190698b28e609610ca2dc8c2c83df01a061942b],
        freelyPackedNat%[0x11242316a0050e8444e01042c8d020385f03092a,
          0x06588dc2a440001c460147636540091623fa426221cba8a006c3c00189010de0],
        freelyPackedNat%[0x20342182018a00c9c080099656c602319e180a0a,
          0xa758b0a020460036900136a30070681c0a361da0c4872fa26800a4008c780200],
        freelyPackedNat%[0x10800306810a2341859201821940e200850c2322,
          0x813820600050a020e041700201901b4183c01d86e8b8040820a0001000000000],
        freelyPackedNat%[0x904aa6010f238984d81030308808219204a810,
          0x2000598060140103482080008402008120104008201002000000000000080080],
        freelyPackedNat%[0x2080481020000000000000000100000000020100,
          0x00000000000000040000030000501200a000000c040004800000080000000040]]⟩,
    ⟨[freelyPackedNat%[0x8001804084140200108221000400132601010,
          0x100001800000000300000100008e000039080000061210080900004010400000],
        freelyPackedNat%[0x20800200c000040200100021000400000600000,
          0x5000000008008002000200000000800000000000060200080800000000002000],
        freelyPackedNat%[0x8000004000100200100001000000000600000,
          0x0000009000000000000000000008000001000000060a00000100000010004000],
        freelyPackedNat%[0x1800000140000000000000800030000000,
          0x0000000000000000000100000004000039000000000200000000000000000000],
        freelyPackedNat%[0x4100000000001000000000000000,
          0x0000001000000000000000000080000000000000000000000000004010000000],
        freelyPackedNat%[0x40000000001800800000000000,
          0x000000c000000000000000000018000000000000020000000000000000000000]],
      [freelyPackedNat%[0x1a02f86a006242d0c5a31d4c1d0287c4807aaa8,
          0x8059a400261a40b4700014e3e100595c022265e2a10169a046e1d100ad2598ab],
        freelyPackedNat%[0x1452464101811a908004c608041f14028098450b,
          0x03202a2e51e50e4003fcea0c86612603c485920540248052321cae3b431a0754],
        freelyPackedNat%[0x200000000040000000000000000000000,
          0x0000000000000000000000000800000000000000000000000000000000000140]]⟩,
    ⟨[freelyPackedNat%[0x81900000600000032010000000000000000000,
          0x0800000000000004000000000000000000000010000004000000000000000000],
        freelyPackedNat%[0x100000600000012030000000000000002800,
          0x0000000000000000000004000000000000000010000004000000000000000000],
        freelyPackedNat%[0x1000,
          0x0000000000000000000000000000000000000000000002000000000000000000]],
      [freelyPackedNat%[0x3f766fe7fb9fbebfdcdecffde7ff3fffcf9fc7ff,
          0xe7ffff2ffffffffbfffefbffff63ffffc6ffffeff9fdf9f7feffffbfefffbfff]]⟩⟩
private def candidate21GroupedFastMask182MultipleValues : BitPlane.Words :=
  [freelyPackedNat%[0x3f0ffe649b81b3f1dc05ff2b9ff333bc3f9fc01f,
      0xeec67b1fcc67bbf719f77fb19ee1f8c63fddfec1cfdebff7353cbd7aefcd4f17],
    freelyPackedNat%[0xbf9ff9fe6fe7d7f2ffb3fd7f9dcfc7ff86fffe0,
      0xdffda4f6ffda45bff649b7ff699edffdfb22f7feb7236feeffeb53c5bdbffaeb],
    freelyPackedNat%[0x364957ea06d7813bd1552bee10df41155adaab55,
      0x8b4aa973ab556b1d2ad29d2d55c98d4b6a4a5cb5aab61aa2536537179b6b6659],
    freelyPackedNat%[0x2c6c7ab0aa652b5375a672b35d3595d9930f3398,
      0x5c70f1a10c5a7f5e3c1d71ce968c5670768a88d9b53fbb12e55e45a969d27190],
    freelyPackedNat%[0x2adcd67598acd98e30aa16672d53b28788c668d2,
      0xf40bd466a8ed26ba13b5c4ed225b0df52a594b75236c6e901fd61398bb45d553],
    freelyPackedNat%[0x2785787919358a8bf10edadb73dcfd16e57b7364,
      0x66770273cf300eebcc91d970c28f71838b4f9599456b5cc5667075d57019dc9e],
    freelyPackedNat%[0x38e182c649c7609d89f663b43bea159b0e007c66,
      0xf7bc7c480c383ff4f1e90670e2f3fe3c0da801c0777590de0b98a911a47d19fa],
    freelyPackedNat%[0x115348565eaad54cbb6bd55e916a3e865cc61555,
      0x42a94ac266ac976d5aebed254f484aa89d5c536a5d291d9c539d39c5c769be5c],
    freelyPackedNat%[0x2c24c5120c9ad59adf1cb2a7550055cef5aef333,
      0x8f5e9d0cd1c1c45420d18ca2485a66a1be1ed9f87a3e1c647c9fc9f9f9763f20],
    freelyPackedNat%[0x2b969806cac99d4ee50db39867367185f47a43d,
      0xf48ef28fa8ef27a63b25f103f413942ed08f6573a4afe6805fe201de0077e040],
    freelyPackedNat%[0x327ed9ea709f1e1b0ecf0bc1e97c7935054d5295,
      0xf360128f560127dd8025fcd8444bed41b09f3a0824bffa7b808209fffe8020c0],
    freelyPackedNat%[0x3d01d9fd80ffe01ff2003bfe017f813ffab03015,
      0xffffed70000127fbffda0400445bfbfe4f60001824bff9ffff7df600000020c0],
    freelyPackedNat%[0x24091edff50001bff6fec00107fffeaa54aa541,
      0xfb6eed7f56eff822442401240013ed6f6f6fbb73ffd002842082082001080080],
    freelyPackedNat%[0x3d3fb6000030001ffedfe7ffee80012aa54aad55,
      0xf7fffffffffedfd9bbdbfcdbbbb4040120008008249001842082082001082040],
    freelyPackedNat%[0x240d8120020001bff6ff7ffeefffffffffff7fe,
      0x04911280a91120224424012444581691b090c48c000005000000000000000080],
    freelyPackedNat%[0x3d3fb7edffefffe0012010000000012aa54aad54,
      0x0c911280a9112026442403244448129090904484249004842082082001082040],
    freelyPackedNat%[0x240d8120030000401b018001100000000000800,
      0x0800000000000004000002000010040120008008000001000000000000000080],
    freelyPackedNat%[0x81000000400000020020000000000000003000,
      0x0000000000000000000004000000000000000010000006000000000000000000]]
private def candidate21GroupedFastMask182MultipleEdges : ℕ :=
  freelyPackedNat%[0x160ec090038000201d81c000880009552a55eaa,
    0x064889405488901322120392222c0b48d848624e124803c21041041000841060]
private def candidate21GroupedFastMask182MultipleStep : List Bool :=
  [false, false, true, false, true, false, false, true, true, false, true, true, false,
    true, false, true]

private def candidate21GroupedFastMask182MultipleStartPacked : Array ℕ :=
  #[freelyPackedNat%[0x3c000,
      0x0000001c000003016000500012000401400000200c0000010000200000000000],
    freelyPackedNat%[0xf0003a0,
      0x00007036000000034000c8000000000002e000b0540000000502400000442000],
    594794656962159856714583355406879834688447675886740567903499985597275061760,
    freelyPackedNat%[0xec740,
      0x0000e47000000000000000d86a001a0006600190c00000178b80000168005800],
    freelyPackedNat%[0x279389a0,
      0x0260009600000008c00000008a002210c0000000008200200fc0000000f87800],
    freelyPackedNat%[0xb00,
      0x00000000002b000000000154000029800000029000a200001400000000000000],
    freelyPackedNat%[0x1a0cc0,
      0x000194000000000000000000000000184000030000be002f17000002d800b200],
    23037149328008030466836982316383203327879411328103521176734662656,
    freelyPackedNat%[0x3d000000,
      0x000000f20000000f0003b0000000001d40000398000000390000000001c40000],
    3761775278414293761801089375783793346724281854269939555366016804571379200,
    freelyPackedNat%[0x244000,
      0x0000000000000000000480011e00000011c00000000000468000000000011600],
    freelyPackedNat%[0x4fa74000,
      0x04e00000000000136000000000004c8000000002612e004aa480000000000000],
    freelyPackedNat%[0x14e0,
      0x00000000000029948000028c0000000000000000000000002840000000014000],
    freelyPackedNat%[0x1600,
      0x0002bc0000000000000000000000570015a00000015800000000000558000000],
    freelyPackedNat%[0x1780,
      0x05dae400005c00000005b8016c000000000005a0000000002cc0000588000000],
    freelyPackedNat%[0x63000000,
      0x00000188000000000000030d8000002fc0000000000000000000000002f40000],
    freelyPackedNat%[0x66000000,
      0x0658000000003280000000000000000000000648019000000018e00000000000],
    freelyPackedNat%[0x35c000,
      0x000001ac006ab4c000069000000000001a200000000000678000000003380000],
    3166189940082864892802842278311701195557759281019239656341441567386333347840,
    freelyPackedNat%[0x3a8000,
      0x074398000000000000000395c80000000000000000000071801c40000001c200],
    6708497449080617884436825780936168569160168460996869054420634614605283328,
    freelyPackedNat%[0x1fc0,
      0x00000000007ebf0000000001f200000000000003e1ec00003d40000000000000],
    freelyPackedNat%[0x81800000,
      0x000000000080800000000000000000000000000000000000000000080001fe00],
    105656176410028610616906210995873032350575832034353551796862976,
    freelyPackedNat%[0x2240,
      0x0000000000000000000000000000000022000000000000000021c00004240000],
    3971872201621807972904087872013638626424975949335315435083229547800398135296,
    1683649886205200161770999664810259198511626672289280, 706012678654943438028555264,
    61089356690549774315016079964616572133864446042119509156269391872,
    freelyPackedNat%[0x2580,
      0x0000000000000000000000000000004ac0000000000000004a80000000000000],
    121725556852618513372303628494843440998948740974480072808333312,
    912912382742375198826942376799133716266909202531745792,
    freelyPackedNat%[0x9a800000,
      0x0000026800000000000000000000000000000004cc0000000000000004c80000],
    3550992259452428184073015491990343899320273759232,
    freelyPackedNat%[0x4f6760,
      0x00000000000000000000000000009d00000000000000009c8000000000000000],
    freelyPackedNat%[0x2800,
      0x0000000000000027e00000000000000000000000000000004f80000000000000],
    8906757580426556868964141774298675385649503402874728930582199718033489920,
    8999877236214895178814921644409241189996452092932721161046339962529644544,
    17739644906985120984894641025204577421981137972415532167804043956846592,
    freelyPackedNat%[0xa7000000,
      0x0000000000000000000000000000000000000000000000000029400000000000],
    freelyPackedNat%[0x54c000,
      0x0a9000000000544000000002a000000000000000000000a78000000000000000],
    272269287772397278131434855342873603903378357113000122384384,
    4947171781379616328177594598981712880509511898260007584663620772720573153280,
    9800479812442600578159416964745287377401078344316828076963237560649252864,
    4076219410368221420303325483931323725481515155456,
    freelyPackedNat%[0xb4800000,
      0x000002d000b3800000000000000000002cc00000000000000000000000000000],
    145829627516503367505463855434166851109833357087761024826736640,
    freelyPackedNat%[0x5b8000,
      0x000000000000000000000000000000002da0000000000000002d800000000000],
    5201597758707563466294326330201796214523881173181049094488110369999694069760,
    freelyPackedNat%[0x5cc000,
      0x0000000000000000000005c80000000000000005c40000000000000000000000],
    911533535977316255124352512,
    78161466472757287002377543949658218021360823696424517360402038784,
    freelyPackedNat%[0x602fe0,
      0x0000000000000000000000000000005f80000000000000005f40000000000000],
    13581167626289152, 1167330587768938778827894186711689167520343935460311040,
    21190518080380402878608273858397429709479280788612289839215198215077888,
    65962939290826450192851425366412301312,
    freelyPackedNat%[0x650000,
      0x0000032600000000000000000000c90000000000000000c88000000000000000],
    freelyPackedNat%[0x3360,
      0x0cd0000000000033000000000000000000000000000000006540000000000000],
    0, 261769848947129371409124509614080]
private def candidate21GroupedFastMask182MultipleStart (r : Fin 1932) : ℕ :=
  ((candidate21GroupedFastMask182MultipleStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask182MultipleNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask182Coeffs
            candidate21GroupedFastMask182MultiplePoints).check
        ⟨candidate21GroupedFastMask182MultipleValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask182MultipleSteps :
    BitPlane.stepCheck candidate21GroupedFastMask182MultipleValues
        candidate21GroupedFastMask182MultipleEdges
        candidate21GroupedFastMask182MultipleStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask182MultipleActivePart0 : List ℕ :=
  [1, 5, 7, 10, 11, 14, 15, 17, 19, 21, 22, 25, 30, 33, 34, 37, 38, 42, 43, 45, 51, 53,
    57, 58, 61, 63, 65, 66, 67, 74, 79, 83, 85, 86, 89, 90, 91, 97, 99, 102, 103, 106,
    107, 109, 111, 113, 114, 121, 122, 125, 126, 129, 130, 134, 135, 137, 142, 143, 145,
    149, 153, 155, 157, 158]
private def candidate21GroupedFastMask182MultipleActivePart1 : List ℕ :=
  [159, 166, 169, 171, 175, 178, 183, 189, 193, 195, 198, 199, 201, 203, 206, 218, 221,
    222, 229, 235, 241, 245, 247, 258, 263, 267, 270, 275, 277, 281, 287, 289, 290, 291,
    293, 298, 310, 313, 314, 321, 327, 333, 337, 339, 350, 358, 359, 361, 362, 367, 373,
    379, 382, 383, 385, 390, 402, 405, 406, 413, 419, 425, 429, 431]
private def candidate21GroupedFastMask182MultipleActivePart2 : List ℕ :=
  [442, 445, 451, 454, 459, 465, 467, 471, 474, 475, 477, 482, 494, 497, 498, 505, 511,
    517, 521, 523, 534, 539, 543, 546, 551, 557, 563, 566, 567, 569, 574, 586, 589, 590,
    597, 603, 609, 613, 615, 625, 626, 634, 635, 638, 643, 649, 655, 658, 659, 661, 666,
    678, 681, 682, 689, 694, 695, 701, 705, 707, 727, 735, 750, 758]
private def candidate21GroupedFastMask182MultipleActivePart3 : List ℕ :=
  [770, 773, 781, 797, 803, 814, 819, 827, 833, 841, 842, 850, 865, 873, 902, 911, 919,
    934, 942, 957, 965, 970, 982, 1003, 1011, 1026, 1034, 1049, 1055, 1057, 1073, 1095,
    1103, 1117, 1118, 1126, 1141, 1149, 1177, 1178, 1187, 1190, 1195, 1210, 1218, 1233,
    1241, 1253, 1279, 1287, 1297, 1302, 1307, 1310, 1322, 1325, 1333, 1355, 1366, 1371,
    1379, 1385, 1394, 1402]
private def candidate21GroupedFastMask182MultipleActivePart4 : List ℕ :=
  [1417, 1425, 1453, 1463, 1465, 1471, 1486, 1494, 1509, 1517, 1534, 1555, 1563, 1578,
    1586, 1598, 1601, 1607, 1609, 1642, 1647, 1655, 1670, 1678, 1693, 1694, 1701, 1738,
    1739, 1747, 1762, 1770, 1785, 1793, 1805, 1831, 1839, 1849, 1854, 1862, 1877, 1883,
    1885, 1923, 1931]
private def candidate21GroupedFastMask182MultipleActive : List ℕ :=
  candidate21GroupedFastMask182MultipleActivePart0 ++
          candidate21GroupedFastMask182MultipleActivePart1 ++
        candidate21GroupedFastMask182MultipleActivePart2 ++
      candidate21GroupedFastMask182MultipleActivePart3 ++
    candidate21GroupedFastMask182MultipleActivePart4
private def candidate21GroupedFastMask182MultipleActiveMask : ℕ :=
  freelyPackedNat%[0x80800000000282000404200808000002002,
    0x0200040400080c00000000206000404000808400000002824004040008080000,
    0x4000202000404000828020000002020004040208084008000020240048420080,
    0x8000002002020004040008480600000020200040600080800002000282000404,
    0x0008080000400420200040400080804000000202000406020808400820002024,
    0x004040008080000a20c20640042c82084c0600a20820640042c8208488400a20,
    0x820640042c8a08482400a20820640042c82086c0400a20820640042e82284884,
    0x00a2082064004aca20848a40ea22c2c66606acca0e68840ea6282c66426acca2]
private def candidate21GroupedFastMask182MultipleR (r : Fin 1932) :=
  BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask182Multiple.cost r) r.val
    (candidate21GroupedFastMask182MultipleStart r)
    candidate21GroupedFastMask182MultipleEdges candidate21GroupedFastMask182MultipleValues
private def candidate21GroupedFastMask182MultipleActiveTest (i : ℕ) : Bool :=
  if h : i < 1932 then candidate21GroupedFastMask182MultipleR ⟨i, h⟩ else true
private theorem candidate21GroupedFastMask182MultipleActivePart0Valid :
    candidate21GroupedFastMask182MultipleActivePart0.all
        candidate21GroupedFastMask182MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask182MultipleActivePart1Valid :
    candidate21GroupedFastMask182MultipleActivePart1.all
        candidate21GroupedFastMask182MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask182MultipleActivePart2Valid :
    candidate21GroupedFastMask182MultipleActivePart2.all
        candidate21GroupedFastMask182MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask182MultipleActivePart3Valid :
    candidate21GroupedFastMask182MultipleActivePart3.all
        candidate21GroupedFastMask182MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask182MultipleActivePart4Valid :
    candidate21GroupedFastMask182MultipleActivePart4.all
        candidate21GroupedFastMask182MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask182MultipleActiveValid :
    candidate21GroupedFastMask182MultipleActive.all
        candidate21GroupedFastMask182MultipleActiveTest =
      true :=
  by
  simp only [candidate21GroupedFastMask182MultipleActive, List.all_append,
    candidate21GroupedFastMask182MultipleActivePart0Valid,
    candidate21GroupedFastMask182MultipleActivePart1Valid,
    candidate21GroupedFastMask182MultipleActivePart2Valid,
    candidate21GroupedFastMask182MultipleActivePart3Valid,
    candidate21GroupedFastMask182MultipleActivePart4Valid, Bool.true_and]
private theorem candidate21GroupedFastMask182MultipleRanges (r : Fin 1932)
    (hg : candidate21GroupedFastMask182Multiple.guard r = true) :
    BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask182Multiple.cost r) r.val
        (candidate21GroupedFastMask182MultipleStart r)
        candidate21GroupedFastMask182MultipleEdges
        candidate21GroupedFastMask182MultipleValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask182MultipleShiftCost
      candidate21GroupedFastMask182MultipleMasks
      candidate21GroupedFastMask182MultipleCover
      candidate21GroupedFastMask182MultipleActive
      candidate21GroupedFastMask182MultipleActiveMask (by decide +kernel)
      (by decide +kernel) candidate21GroupedFastMask182MultipleR _
      candidate21GroupedFastMask182MultipleActiveValid r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask182Multiple.cost v = 0 ∨
      candidate21GroupedFastMask182Multiple.cost v < v.val at hv
  simp only [candidate21GroupedFastMask182MultipleR, BitPlane.rangeCheck, ite_eq_left hv]

theorem candidate21GroupedFastMask182_universal :
    Universal candidate21GroupedFastMask182Matrix.toQuadraticForm' := by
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
    have hRep := candidate21GroupedFastMask182Multiple.represents_of_bitplane_initials
        candidate21GroupedFastMask182Coeffs (by decide +kernel)
        candidate21GroupedFastMask182MultiplePoints candidate21GroupedFastMask182MultipleValues
        candidate21GroupedFastMask182MultipleEdges candidate21GroupedFastMask182MultipleStep
        candidate21GroupedFastMask182MultipleStart candidate21GroupedFastMask182MultipleNumbers
        candidate21GroupedFastMask182MultipleSteps (by decide +kernel)
        candidate21GroupedFastMask182MultipleRanges (n := k) hk (by trivial) (by
          apply decide_eq_true
          change (k % 1932) % 4 ≠ 0 ∧ (k % 1932) % 23 ≠ 0
          simpa only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 1932),
            Nat.mod_mod_of_dvd k (by decide : 23 ∣ 1932)] using And.intro hk4 hk23)
    simpa only [heq] using hRep
  · have hRep := candidate21GroupedFastMask182Unit.represents_of_bitplane_initials
        candidate21GroupedFastMask182Coeffs (by decide +kernel)
        candidate21GroupedFastMask182UnitPoints candidate21GroupedFastMask182UnitValues
        candidate21GroupedFastMask182UnitEdges candidate21GroupedFastMask182UnitStep
        candidate21GroupedFastMask182UnitStart candidate21GroupedFastMask182UnitNumbers
        candidate21GroupedFastMask182UnitSteps (by decide +kernel)
        candidate21GroupedFastMask182UnitRanges (n := n) hn (p) (by
          apply decide_eq_true
          change (n % 84) % 4 ≠ 0
          simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 84)] using hn4)
    simpa only [one_mul] using hRep

theorem candidate21GroupedFastMask182_target_universal :
    Universal (candidate21FullUpgradeQuadTarget 182).toQuadraticForm' :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := candidate21FullUpgradeQuadTarget 182) (B :=
      candidate21GroupedFastMask182Matrix) (by decide +kernel)
  rw [he]
  exact candidate21GroupedFastMask182_universal

/-- The integral matrix for the candidate 21 grouped fast mask 174 computation. -/
def candidate21GroupedFastMask174Matrix : ShiftQuaternary :=
  ![![1, 0, -2, -6], ![0, 2, -3, -5], ![0, 0, 5, 16], ![0, 0, 0, 23]]

/-- The packed integer data used for candidate 21 grouped fast mask 174 embedding. -/
def candidate21GroupedFastMask174Embedding : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 44], ![0, 1, 1, 10], ![0, 0, 1, -25], ![0, 0, 0, 23]]

theorem candidate21GroupedFastMask174Embedding_checked :
    matrixSubformCheck candidate21GroupedFastMask174Matrix
        (scaledTernaryPlusMatrix oneTwoThreeCrossTwentyThreeMatrix 1 3956)
        candidate21GroupedFastMask174Embedding =
      true :=
  by decide +kernel

/-- The packed integer data used for candidate 21 grouped fast mask 174 local. -/
abbrev candidate21GroupedFastMask174Local :=
  detFortySixShiftWord7

/-- The packed integer data used for candidate 21 grouped fast mask 174 unit guard. -/
def candidate21GroupedFastMask174UnitGuard (r : Fin 84) : Bool :=
  decide (r.val % 4 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 174 unit masks. -/
def candidate21GroupedFastMask174UnitMasks : List ShiftMaskRow :=
  [⟨0, 0xeea6eeeeaeeeeee6ee6ea⟩, ⟨1, 0x4800004000000800804⟩]
private def candidate21GroupedFastMask174UnitShiftCost (w : ℕ) :=
  3956 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 174 unit. -/
def candidate21GroupedFastMask174UnitRows (r : Fin 84) :=
  ShiftMaskRow.select candidate21GroupedFastMask174UnitMasks r.val
private theorem candidate21GroupedFastMask174UnitCover :
    detFortySixShiftWord7FastUnitRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask174UnitMasks =
      detFortySixShiftWord7FastUnitRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask174UnitGood (r : Fin 84)
    (hr : candidate21GroupedFastMask174UnitGuard r = true) :
    candidate21GroupedFastMask174Local.localGood
        ((r.val : ℤ) - (3956 : ℤ) * (candidate21GroupedFastMask174UnitRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 84) (by decide) detFortySixShiftWord7.localGood
      (detFortySixShiftWord7.localGood_mod (P := 84) (by decide) (by decide))
      detFortySixShiftWord7FastUnitValues candidate21GroupedFastMask174UnitShiftCost
      candidate21GroupedFastMask174UnitMasks candidate21GroupedFastMask174UnitCover
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask174UnitShiftCost,
    candidate21GroupedFastMask174UnitRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 174 unit. -/
def candidate21GroupedFastMask174Unit :
    NaturalShiftCase candidate21GroupedFastMask174Matrix oneTwoThreeCrossTwentyThreeMatrix
      1 3956 84
    where
  period_pos := by decide
  change := candidate21GroupedFastMask174Embedding
  change_checked := candidate21GroupedFastMask174Embedding_checked
  rows := candidate21GroupedFastMask174UnitRows
  guard := candidate21GroupedFastMask174UnitGuard
  allowed := fun k ↦ k % 23 ≠ 0
  good := candidate21GroupedFastMask174Local.localGood
  good_mod :=
    candidate21GroupedFastMask174Local.localGood_mod (P := 84) (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [one_mul, oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask174Local.represents_unit_of_multiple_shift (c := 3956)
        (w := w) (by decide) h hg
  rows_checked := candidate21GroupedFastMask174UnitGood

/-- The packed integer data used for candidate 21 grouped fast mask 174 multiple guard. -/
def candidate21GroupedFastMask174MultipleGuard (r : Fin 1932) : Bool :=
  decide (r.val % 4 ≠ 0 ∧ r.val % 23 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 174 multiple masks. -/
def candidate21GroupedFastMask174MultipleMasks : List ShiftMaskRow :=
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
      freelyPackedNat%[0x2480006a0000c40000ac0002480002a0000,
        0x860000ac00020c0044a0000c60000ac000248000680000c40000ac0402480002,
        0xa0000c60000ac0000480246a0000c60000a800224a000680000c60000ac00024,
        0x80006a0000860000ac0002480206a0000c200008a00024a0006a0000c40000ac,
        0x0002480002a0040c60200ac0002480046a4000c200008e000248000680000c60,
        0x000ac0002480006a0040c60200ac00020c0204a4000c60000a800024a0006a00,
        0x00c60000ac0402480006a0000c60000ac00000c0004a0000c200008e00224800,
        0x06a0000c60000ac0402480006a0040860200ac0000480006a4000c60000ac002]⟩,
    ⟨2,
      freelyPackedNat%[0x80080000220202640400c80800800040202,
        0x00440400c8080080000220200642400c80800800002202026400008808008000,
        0x4020200600400c8482080000220200640404c808008000022020024040088080,
        0x080000220200440400c8480080000220200642404c8080080000220200240400,
        0xc8080080004020000640400c8080080000200200640400c80800800002202006,
        0x4040088080080000220000640400c8480080000200200640400c808008000022,
        0x0200240000c8080080000220200600400c8082080000220200640400c8080080,
        0x000220200640000c8080080000220000400400c8082080000200200642400c80]⟩,
    ⟨3,
      freelyPackedNat%[0x40000000000200000000402000,
        0x4020000000000000020000000000000000000400020400000000004000000004,
        0x0200000000000000200000000000000000000000004000200000040000040000,
        0x0000000000402000000000000000000000400000000000000000000000400000,
        0x0000000004020000000000000000000000000004000000000000000020000000,
        0x0000040000000000000000000000000000000200000000000000000000000000,
        0x0000400000000000200000000000000000002000002000000400000000000000,
        0x0000000000000002000002000000004020000000020000000000000000000000]⟩,
    ⟨4,
      freelyPackedNat%[0x40004080008000000200020400040800080,
        0x2000000002044004080008000000200000400040800080000002000204002408,
        0x0008020000000020400000800080000002000204000408000800000024002000,
        0x0040800080000002000204000008000800000022000040004080048000000240,
        0x0200000408000802000000002040004080008000000200020400040800080000,
        0x0020002040004080008000000200020440000800080000002000204000408000,
        0x8000000240020000040800080000002000204000408000800000022002040004,
        0x0800080000002000204000408000800000020002040004080008000000200000]⟩,
    ⟨5,
      freelyPackedNat%[0x2000000000020000000000000000000000000000000,
        0x0000000000000000000040000020000000000000000000000000000000000000,
        0x0000000000000040000000000400000000000000000000000000000000000000,
        0x0000000000000000000400000000000000002000000020000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000040000000400000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000020]⟩,
    ⟨6,
      freelyPackedNat%[0x20000000000000000000000000000000000000000000000000000000000,
        0x0000000040200000000000000000000000000000000000000000000000020040,
        0x0000000000000000000000000000000000000000000000000000000002000000,
        0x0004000000000000000020000000000000020000000000000000400000000000,
        0x0000000000000000000000000000000000000000200000000040000000000000,
        0x0000000000000400000000000000400000000000000000000000000000000000,
        0x0000000000000000000000000000000004000000000000000020000000000000]⟩,
    ⟨7,
      freelyPackedNat%[0x2000000000000000000000,
        0x0000000000000020000000000000000000000000000000000000000000000000,
        0x0000000000000000000200000000000000040000000000000000000000000000,
        0x0000000400000000000000000000000000000000000000000000000000000000,
        0x0000000000004000000000000000000000000000000000000000000000000000]⟩,
    ⟨8,
      freelyPackedNat%[
        0x4000000000000,
        5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000020000000000000000000000000000000000
  ]⟩]
private def candidate21GroupedFastMask174MultipleShiftCost (w : ℕ) :=
  172 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 174 multiple. -/
def candidate21GroupedFastMask174MultipleRows (r : Fin 1932) :=
  ShiftMaskRow.select candidate21GroupedFastMask174MultipleMasks r.val
private theorem candidate21GroupedFastMask174MultipleCover :
    detFortySixShiftWord7FastMultipleRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask174MultipleMasks =
      detFortySixShiftWord7FastMultipleRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask174MultipleGood (r : Fin 1932)
    (hr : candidate21GroupedFastMask174MultipleGuard r = true) :
    candidate21GroupedFastMask174Local.quotientGood
        ((r.val : ℤ) -
          (172 : ℤ) * (candidate21GroupedFastMask174MultipleRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 1932) (by decide) detFortySixShiftWord7.quotientGood
      (detFortySixShiftWord7.quotientGood_mod (P := 1932) (by decide) (by decide)
        (by decide))
      detFortySixShiftWord7FastMultipleValues
      candidate21GroupedFastMask174MultipleShiftCost
      candidate21GroupedFastMask174MultipleMasks
      candidate21GroupedFastMask174MultipleCover (by decide +kernel) r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask174MultipleShiftCost,
    candidate21GroupedFastMask174MultipleRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 174 multiple. -/
def candidate21GroupedFastMask174Multiple :
    NaturalShiftCase candidate21GroupedFastMask174Matrix oneTwoThreeCrossTwentyThreeMatrix
      23 172 1932
    where
  period_pos := by decide
  change := candidate21GroupedFastMask174Embedding
  change_checked := candidate21GroupedFastMask174Embedding_checked
  rows := candidate21GroupedFastMask174MultipleRows
  guard := candidate21GroupedFastMask174MultipleGuard
  allowed := fun _ ↦ True
  good := candidate21GroupedFastMask174Local.quotientGood
  good_mod :=
    candidate21GroupedFastMask174Local.quotientGood_mod (P := 1932) (by decide)
      (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask174Local.represents_quotient hg
  rows_checked := candidate21GroupedFastMask174MultipleGood

private def candidate21GroupedFastMask174Coeffs : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 23, 0, -2, -6, -3, -5, 16⟩

private def candidate21GroupedFastMask174UnitPoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x2251813,
          0x2912349d7531d6ddda40201410883d6d3bb5efbf7553d55cd1f5c06d404804cc],
        freelyPackedNat%[0x3ade099,
          0xe2998568dc2a81c8a389bbb98baba9877817c48751578877aa9bae2626686a6e],
        freelyPackedNat%[0x36a3c32,
          0x78821364b88ee4866dec8ac3ea1db294e50ef5d660ecb1479f688482b5c9be4e],
        freelyPackedNat%[0x75a8ed2,
          0x00d0289a361618fb880580eac8ac2fec227b44ee6a98e9aa0e8c46d906a6ddcc],
        freelyPackedNat%[0x5fb3b48,
          0xc8da8e56c6c24f6c10cf9580a9321fcb49130350489f12021d2064fc0c044d20],
        freelyPackedNat%[0x7390a3,
          0x33200451e141a0000cfe072f10000e79ecc498004cffaf65e000eaecdbe90000]],
      []⟩,
    ⟨[freelyPackedNat%[0x1126000,
          0x8221000024208208c0040022002200000a0080000012000080002080a4060000],
        freelyPackedNat%[0x1137001,
          0xab211a200c44082800000002002202104a4290400a1c280282006068800e040c],
        freelyPackedNat%[0x1107000,
          0x2301100028040a20000400000000020008428040001e00000000406004080408],
        freelyPackedNat%[0x100000,
          0x8a010a2004448020c000000000000200004000000210000000006000840e0040],
        freelyPackedNat%[0x10001,
          0x8000000024040a00000400200000000000420000080228020200602084060000],
        freelyPackedNat%[0x1006000,
          0x00000a2008200000000000000000001002000000020000000000000020000000]],
      [freelyPackedNat%[0x4c887ec,
          0x54ccc49d511154d505bbdfc9ef55fd6d31b56fbf7541d55c51f51f121bb1fb33],
        freelyPackedNat%[0x22c0f16,
          0x009261dbd29a65433f6aad541dcc8ca2b43d468174a1d2a969ee941551407ba0],
        freelyPackedNat%[0x4087e,
          0x40da209d029840440922c6582700ed4d25946ba520e196f168de02061251e9b2],
        freelyPackedNat%[0x6808b5c,
          0x14484501c39830031a2a80d1591d3c21a12803a8116090d801d013044ad04090],
        freelyPackedNat%[0x208bfc,
          0x44040441039b559008e082d4e6c0202085b9640000601498100002005110b200],
        freelyPackedNat%[0x68c0400,
          0x0000018e100000001711780000001186100000003500400000009d1300000000]]⟩,
    ⟨[freelyPackedNat%[0x3357a33,
          0xfb133b6aaaeeaba2fa75323532bb269bce4a98e26abeaeab2aeaecedc44e1c8c],
        freelyPackedNat%[0x40202,
          0x00000002884228a2202420201008229bce0a9822001804010400c4ad44481884],
        freelyPackedNat%[0x222202,
          0x4a30008000020008010001020100282020a02248209a0601a00048000884c000],
        freelyPackedNat%[0x100,
          0x0000000000000000000400000000200000000000000000000000000000000000],
        3618502788666131106986593281521497120415019327800213855201275452012355387392],
      []⟩,
    ⟨[], [421249166674420308734280346841976522693588251507569186580977418304]⟩⟩
private def candidate21GroupedFastMask174UnitValues : BitPlane.Words :=
  [110427941548648235961239170466912114065172498381808101656050444976259072,
    freelyPackedNat%[0x7ffffff,
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
    freelyPackedNat%[0x2aaaaaa,
      0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa],
    freelyPackedNat%[0x3333333,
      0x33333cccccccccccd33333333333333333333333333333333333cccccccccccc],
    freelyPackedNat%[0x1696969,
      0x69696a5a5a5a5a5a4969696969695696969696969696969696965a5a5a5a5a5a],
    freelyPackedNat%[0x5b24db2,
      0x4db2436c936c936c8db24db24db264db24db24db5b24db24db24936c936c936c],
    freelyPackedNat%[0x496db69,
      0x2496d925b6da4925bb692496db6912496db692493692496db692b6da4925b6da],
    freelyPackedNat%[0x124924d,
      0xb6db624924936db6cdb24924924d9b6db6db249224db6db6db2424936db6db6c],
    freelyPackedNat%[0x638e38e,
      0x38e38c71c71c71c711c38e38e38e238e38e3c71c471c71c71c38c71c71c71c70],
    freelyPackedNat%[0x7c0fc0f,
      0xc0fc0f81f81f81f81e03f03f03f03c0fc0fc07e0781f81f81fc0f81f81f81f80],
    freelyPackedNat%[0x7ff000f,
      0xff000ffe001ffe001ffc003ffc003ff000fff8007fe001ffe000ffe001ffe000],
    freelyPackedNat%[0x7fffff0,
      0x00000fffffe000001fffffc000003fffff0000007ffffe000000fffffe000000]]
private def candidate21GroupedFastMask174UnitEdges : ℕ :=
  freelyPackedNat%[0x3ffffff,
    0xfffff7ffffffffffefffffffffffdfffffffffffbfffffffffff7fffffffffff]
private def candidate21GroupedFastMask174UnitStep : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate21GroupedFastMask174UnitStartPacked : Array ℕ :=
  #[2329393222116151064704687481283325239571908029017864798208,
    3166705818191348486098071994716067333849219072, 285306507047937758399037440]
private def candidate21GroupedFastMask174UnitStart (r : Fin 84) : ℕ :=
  ((candidate21GroupedFastMask174UnitStartPacked.getD (r.val / 32) 0) >>>
      (8 * (r.val % 32))) %
    256

private theorem candidate21GroupedFastMask174UnitNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask174Coeffs
            candidate21GroupedFastMask174UnitPoints).check
        ⟨candidate21GroupedFastMask174UnitValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask174UnitSteps :
    BitPlane.stepCheck candidate21GroupedFastMask174UnitValues
        candidate21GroupedFastMask174UnitEdges candidate21GroupedFastMask174UnitStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask174UnitActive : List ℕ :=
  [2, 11, 23, 50, 71, 74]
private def candidate21GroupedFastMask174UnitActiveMask : ℕ :=
  0x4800004000000800804
private def candidate21GroupedFastMask174UnitR (r : Fin 84) :=
  BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask174Unit.cost r) r.val
    (candidate21GroupedFastMask174UnitStart r) candidate21GroupedFastMask174UnitEdges
    candidate21GroupedFastMask174UnitValues
private theorem candidate21GroupedFastMask174UnitRanges (r : Fin 84)
    (hg : candidate21GroupedFastMask174Unit.guard r = true) :
    BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask174Unit.cost r) r.val
        (candidate21GroupedFastMask174UnitStart r) candidate21GroupedFastMask174UnitEdges
        candidate21GroupedFastMask174UnitValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask174UnitShiftCost
      candidate21GroupedFastMask174UnitMasks candidate21GroupedFastMask174UnitCover
      candidate21GroupedFastMask174UnitActive candidate21GroupedFastMask174UnitActiveMask
      (by decide +kernel) (by decide +kernel) candidate21GroupedFastMask174UnitR _
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask174Unit.cost v = 0 ∨
      candidate21GroupedFastMask174Unit.cost v < v.val at hv
  simp only [candidate21GroupedFastMask174UnitR, BitPlane.rangeCheck, ite_eq_left hv]

private def candidate21GroupedFastMask174MultiplePoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x156b1587bef74e3daa007444a9e9fe625af2e4eec0c3a8,
          0x8bf9edb9655afbc1b0ef773b7199fed7ba9fb07b766d53e09bcb4d9de9f3eddc],
        freelyPackedNat%[0x6486c23d853dd91328db85589d384cdb6af9790cd48f4,
          0x503adb12706ec2a83c74e66f30d214e8f29f19c3e6a6d697e9d069e499b2fa44],
        freelyPackedNat%[0xaff5032b419adcd2c08b1a786dbeb5c3f5b9498b10359,
          0x5a99aba7d9b52e82f9b4bbb48f31b122524cf4ab1645ca54809b053d65cdb382],
        freelyPackedNat%[0xd5ee0d161a061a45839c65bc5cc23c86f8a7f14337064,
          0x2708ec9df7db42661a792d99b7d8428c57e71a5d3a0b0d9060c6761529fd6b8c],
        freelyPackedNat%[0x43a48d26528c4178329070d173c641b412bd71ce5d291,
          0xec3ca14c412483712f782b1f7ef8e55990470ec8e1eec1ab9e45004574fec008],
        freelyPackedNat%[0xcbd60935fb90fbafbb7fd801822881dc16f1f8c7cebf7,
          0xafdffaf8bc1f7eced09f40e020170d0084062d4b74be87ef1daa5b680a001000],
        freelyPackedNat%[0x1b22970c2003004c02038d401e10889b61ebd3547fb577,
          0xefc34ff7f4ff5cb5edd66b3f7a0cbafc79e9c02081404f00820120100d000004],
        freelyPackedNat%[0x17dcdede3fb65e3bfc54708fb9956778be1cad28554000,
          0x51250a058490412a11044360000508081050060091404880220120500d001004],
        freelyPackedNat%[0x30120c001a000002200102000102000800000000c00,
          0x002810000000004002000000008000000000050000000e00c000000010000008]],
      [151115727451837236772864]⟩,
    ⟨[freelyPackedNat%[0xd032100040080a040810510020000004ce09202044018,
          0x0000c0a000820002120018006220120301069f26010002026e50102081204028],
        freelyPackedNat%[0xb120000000000200408051200000000092c0400052c02,
          0x000040a008a00001100000306020120104061a26010002000240020041004000],
        freelyPackedNat%[0xfa2f1540050212005090502020014946ce18403254428,
          0x6000c08800a008050000900060a010030404110400020a030a0006048530008a],
        freelyPackedNat%[0xc41c01004110122440c0410020024806880860304482c,
          0x210040104878048118880900422012120402bd448000080422401604c7002020],
        freelyPackedNat%[0x1db3005080110100410801024200208041ad8601242c12,
          0x0000409102d00400080800384020120301064b6000000a042a40060090000000],
        freelyPackedNat%[0x1e70400014102120410d00024000001421611602006c2e,
          0x03000021406000001208010000a0000104003306910000006010800010000000],
        freelyPackedNat%[0x8e2004000004180050805004210208460008401014000,
          0x4000800a0a80000112009000008000000000020010000a006000000000000008],
        freelyPackedNat%[0x200010402080008100000010201040400002000808,
          0x0020000100000002000000002000000200000220000000000000000010000000],
        freelyPackedNat%[0x80000000000000000000000000000000000000,
          0x0000000000000080000000000000000000000000000000000000000000000000]],
      [freelyPackedNat%[0x8088b43a60c5d08428a69a82b41239000694c5a0301,
          0x1c462d40b500d030c17564c2955fed64586000984afd61f8018d29ca28c90c54],
        freelyPackedNat%[0x40a8801a40c4818120029b0438242000068241a0101,
          0x98023b4000045030e4312081185769047848008844d45018002269ca08800444],
        freelyPackedNat%[0x40c012ba40e482212c2282c80c029800229d4900200,
          0x8c9733000500821021614443181d892cb80000080ae091d8800e6080200a1c04],
        freelyPackedNat%[0xc0a0200a602101202d2c43caec048100240e89a8241,
          0x889a0200a500b278447560c60003e9e0a88800884a45e0c811a4219220021f54],
        freelyPackedNat%[0xaa001841a481a70a2208c09086a000000a8c81181,
          0x84450900b4041228006340c6080644a43861009062e00060012c08c300011004],
        freelyPackedNat%[0x8008200801a4420200a6c90eb03001012004c189340,
          0x00cf130000000338242102c004534508820000110c1134108000201000000000],
        freelyPackedNat%[0x408206a04004d026088602c62882200004898820080,
          0x000434040100a008010004008101000000000000000001808000004000001000],
        freelyPackedNat%[0x160081000001002001008000100000840000200,
          0x0400000000040000001002440440000002110080000005000000000008000000],
        freelyPackedNat%[0x1000,
          0x0010000000000100000000000000000000000000000000000000000000000000]]⟩,
    ⟨[freelyPackedNat%[0x40183002600504098330090e08241001c062c008001,
          0x9041010001006003204660f10010cc40b091008326703000088a431948080550],
        freelyPackedNat%[0x845c00404120c60c8dc4010804180882347e7800420e9,
          0x34042802b281040f01831288d4a86050102048c61a129020000408028e0c1008],
        freelyPackedNat%[0x1010000000008401800000040000310060600000000,
          0x00000000001000000000000002800000000000020200000028000000c0004000],
        freelyPackedNat%[0x4010000820004008000000040800380040000000000,
          0x0000000000000002002000000000000000000000020000000000000000000000],
        freelyPackedNat%[0x4000000000000000080000000000000,
          0x1000000000000000000000000010000000000000000000000000020040000000],
        freelyPackedNat%[0x10000000000000000000000000100040000000000,
          0x0000000000000001000000000000000000000002000000000000000000000000],
        freelyPackedNat%[0x8000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000]],
      [freelyPackedNat%[0x400000000000000882d0800010000000000400f00,
          0x0000104000008000000004000040000408080200008000100100200000010004],
        freelyPackedNat%[0x1008000000004000000000000000000000000042000000,
          0x0080000000001800000000000000002200000000410000000000000001020000],
        freelyPackedNat%[0x200000000000000100000000000000000000000200,
          0x4000000000000000000000000000000000000000000000000000000000000000]]⟩,
    ⟨[freelyPackedNat%[0x20000a0012000002200002010201040800800001000,
          0x003800010000018000000000000000000000040000000e008000000010000000],
        freelyPackedNat%[0x2000000010000002200001010200000000800000c00,
          0x0000100000000180000000000000000000000600000002000000000000000000],
        freelyPackedNat%[0x40000000000000000000002000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000]],
      [freelyPackedNat%[0x1ff9fe7f1f7cdff3bf45fcffcfaf5fcc3f73f1ffffe3ff,
          0xefc7effefffffe7cffdfff8fffeffffffffff9fdfdffe1ff77fffdffafffbfff]]⟩⟩
private def candidate21GroupedFastMask174MultipleValues : BitPlane.Words :=
  [freelyPackedNat%[0x79fc7f306ae3d3f1d3c34c6fcbd42fe79fde07f61ff4e,
      0xe841ffa62f27f40cbc67f4077919fe4fbc9fd03be66fefe50bebcb9bbfe55f5f],
    freelyPackedNat%[0x19e7f9fcffdbffcfebffcff9ff5ffdbffeefff93fe1ffd,
      0x77be7cffd6d99fff5bb99ffeb7f673ff5b667ff6db9b9fdfff55be66fe5ffaaf],
    freelyPackedNat%[0x1e02eea0af7e908bb6e902ee68556feaa0abb4a6d55534,
      0xab2ae964b4b4d3562e8b2d55a4bd1b362d2cb2ae9746c54c5d32d92e74b35665],
    freelyPackedNat%[0x4eeffc89b2103f575ff113007ce70bfdec9580006a6,
      0xb232cd36defe759857755a6909d030a4a92a9b35dfee66596ee56cd5b96a6148],
    freelyPackedNat%[0xd3662195b0d579a79d36a8de98e5957ec58b5562d325e,
      0x80d7a40a7c8bd145f52ad922ec428ba15f01fea26d5a2d07dea09dd2f4a5f54b],
    freelyPackedNat%[0x1b6cc8d46ed25dcd58262c544c962a64c570d66449bb84,
      0xc35b69c298ed686565ed6232ce9b6d266eb51b35739749a99786ef65d909fc72],
    freelyPackedNat%[0x1e80ef208f6e610fa68027fa30db74ba859fe98809a3db,
      0xed9c4e12d0ef7c79ba3083b28f1baefbb04214367de571c218cb09069e3d39e2],
    freelyPackedNat%[0xaadb56aa246d55ad36a814b55ebab95d05664d63a89f7,
      0x4b74bae8659c212b292ca2e6dba8fad6d5cd6568d0c6348cbaf2ae370ab1ae78],
    freelyPackedNat%[0x1ff84a95608a310a99a1abfe8f7a64f04a22c25299871c,
      0x4e8dda8e055a71143cbaf198f08e34e2e8a6bb2f1647838f82fc2f97f83e3f88],
    freelyPackedNat%[0xd328d664cf35960e232ce73166c48e76cb47514b4aa17,
      0xf528ef0b7e8bc055d12b42db24cac8f712a93a7086f8450fdf010fb80d3fd00c],
    freelyPackedNat%[0x11c1f158df02ce0b03ee0d93f067a0eed07f0d5d15f9e0,
      0x4525e5f1049fbec0133fbe40244ff70212fec12097bfb37042012feffac01004],
    freelyPackedNat%[0x1e03fe803ffc000bfc220fec307fdf2040fff2a015e7ff,
      0xbae20001049ffe3fecc0024024cffffded00072097fff0ff3dfed0001800100c],
    freelyPackedNat%[0x2fedf50009083ffccf2101877eff69f48854a40b5f7,
      0xbacaf5fa7ff440aa11144364008af7f5edaefa7ff9404a80a20120500d000008],
    freelyPackedNat%[0x1ffe00003001b08bffddfdeff790201040c88d4a55f3ff,
      0xffe7effefb6bbf95ecebbedbdbb0000000000120914049806201205005001004],
    freelyPackedNat%[0x30120a0012003ffeefdefe7e7cfe69f7ff7ffff5a08,
      0x45350a048494412a1114436424c5080a1251058000000d004000000008000008],
    freelyPackedNat%[0x1ffefedf6fff6f74002200001010201040c88d4a555608,
      0x452d1a058494416a131441242445080a125104a0914044802201205005001004],
    freelyPackedNat%[0x30120b001b088003302101818301960800800000400,
      0x0008100100000040020002400080000000000100000009004000000008000008],
    freelyPackedNat%[0xc0000000000000002000002000000000001800,
      0x003000000000018000000000000000000000060000000e008000000010000000]]
private def candidate21GroupedFastMask174MultipleEdges : ℕ :=
  freelyPackedNat%[0x180907800d844001981081c0c181cb06446a52aaf04,
    0x229e8d02c24a20f5098a21b212628405092883d048a027c0710090280e800806]
private def candidate21GroupedFastMask174MultipleStep : List Bool :=
  [false, false, true, false, true, false, false, true, true, false, true, true, false,
    true, false, true]

private def candidate21GroupedFastMask174MultipleStartPacked : Array ℕ :=
  #[freelyPackedNat%[0x3c000,
      0x0000001c000003416000500012000401c0000030140000020000200000000000],
    freelyPackedNat%[0x100003e0,
      0x0000783a000000032000b8000000000002c000a85000000004c2400000442000],
    651416745750910852487995178137216205509408693402476477292269017009308058112,
    freelyPackedNat%[0x104800,
      0x0000f07600000000000000e870001b8006c001a8d00000198c80000188005e00],
    freelyPackedNat%[0x2a950a60,
      0x029000a20000000a000000009e00269300000000008c002291000000010c8400],
    freelyPackedNat%[0x30000bc0,
      0x00000000002e96c00000000000000000000002d000b2000015c0000000000000],
    3014984755723775942201129621082335517280021665921292959140546426641629696,
    1625499299596113583216633701985134930327896012445796494981319197644692652032,
    freelyPackedNat%[0x3f9f8000,
      0x03e800f6000000000003d1e000000000000000000000003b8000000001d40000],
    3754550012708406000813093356652097356575240771161695312843237636364566528,
    freelyPackedNat%[0x244000,
      0x0000000000478011c00000000000000011a00000011800450000000000011200],
    2265953753625389577846006965052186188843555296579732429894523778317886160896,
    freelyPackedNat%[0x1580,
      0x0000000000000000000002ad54000029c00000029000000028d4200000000000],
    freelyPackedNat%[0x5b0016a0,
      0x0002cc0000000000000588000000000000000000016000000015e00568000000],
    freelyPackedNat%[0x300000,
      0x00000000005faf800005e80176000000000005d2dc0000000000000000000000],
    freelyPackedNat%[0x66800000,
      0x00000198000000000000000000000032d9400003240000000000000003118400],
    3010707398382451663591773603002977092704283425549112323044644342337273699840,
    freelyPackedNat%[0x38dc20,
      0x00000000000037800006eb7000006d801b2000000000006c3580000000000000],
    freelyPackedNat%[0x1d40,
      0x074000000000001ce0000000000000000000000399ca00003900000000000000],
    freelyPackedNat%[0x3dc000,
      0x00000000007b0000000003c4000000000000077801dc0000000000000001da00],
    7191727533142436069066194276564224306790625855398231348343547386092847104,
    55330090739925556181807965758478179525144460964009856059007303680,
    freelyPackedNat%[0x44c000,
      0x0000000000000000000000000000004440000000000000878000000000000000],
    219698560738533826734252629812613709834543071399009132216320,
    freelyPackedNat%[0x2380,
      0x00000000000000000008d0000000000000000000000000000000000000000000],
    8061239733051378503723794847139590313863905672587788000149354172951560192,
    3379722536376562127191116833985619392419646818816,
    freelyPackedNat%[0x98000000,
      0x0000000000000000000000025a00960025400000000000000000000004a40000],
    freelyPackedNat%[0x2660,
      0x0000000000004c80000000000000000000000000000000004c40000000000000],
    1818108036839694405523221651160162873023800876728320,
    4546097497674782880017824473053865453009725884678158809570490229843325776384,
    17577885226982217148011153952168325769530578967365890919075018812424192,
    17793564932490076404782180120759338339661140169383317634068144675880960,
    freelyPackedNat%[0x540000,
      0x0000000000a78000000000000000000000000005380000a68000000000000000],
    265207548320087262300730892543612971627113828204731929985024,
    138196671806273163696608739941339983816909457477388423462562816,
    9579623929345302537995072889066287783064615955313916416557934716351676416,
    3996293539576687667395241788169184097811484901376,
    freelyPackedNat%[0xb2000000,
      0x00000000000058c000000000000000002c40000000000000580000000002be00],
    143820954961179629676555150303353256952159534004762038950166528,
    freelyPackedNat%[0x2e00,
      0x0005bc0000000000000005bad60000002d4000000000000059c0000000000000],
    5229867311744017615566560602199038806849352335208631990536259677263931375616,
    150248707140396151206071162788094384117881124865749570295955456,
    20327799787031582405178929375612801527922407803707808000953261605257216,
    78161763065814284023027127412524395548918114453889794434689662976,
    freelyPackedNat%[0x607000,
      0x0000000000000000000000000000005f80000000000000be8000000000000000],
    freelyPackedNat%[0x618000,
      0x0000000000000030600000000000000000000000000000000030400000000000],
    21298357867049006617090151100699043765745080780784110433778223533785088,
    11042794154864902059895609379643240790217021137945433284918765352800747520,
    2360530667957157871121823398016397804043970172625408,
    freelyPackedNat%[0xcc800000,
      0x0000000000000000000000000000cc0000000000000000000000000000000000],
    freelyPackedNat%[0x3380,
      0x00000000000066c0000000000000000000000000000000006680000000000000],
    68787548781869396422772015369507831808,
    5908336584618917198126546842484319516927106415458223351974761491400144977920,
    22754194987075139989160129490745538451331453689582118112932373224751104,
    freelyPackedNat%[0x3540,
      0x0000000000000000000000000000000000000000034e00000000000000000000],
    freelyPackedNat%[0x6b4000,
      0x0000000000d60000000000000000000000000000000000d58000000000000000],
    338178855993957426188233509619313912989827169869414942113792, 15199648742375424,
    12009038643415580991435504623674125389857747208809351874909614041565495296,
    539741857128425799856018161664]
private def candidate21GroupedFastMask174MultipleStart (r : Fin 1932) : ℕ :=
  ((candidate21GroupedFastMask174MultipleStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask174MultipleNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask174Coeffs
            candidate21GroupedFastMask174MultiplePoints).check
        ⟨candidate21GroupedFastMask174MultipleValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask174MultipleSteps :
    BitPlane.stepCheck candidate21GroupedFastMask174MultipleValues
        candidate21GroupedFastMask174MultipleEdges
        candidate21GroupedFastMask174MultipleStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask174MultipleActivePart0 : List ℕ :=
  [1, 5, 7, 10, 11, 14, 15, 17, 19, 21, 22, 25, 30, 33, 34, 37, 38, 42, 43, 45, 51, 53,
    57, 58, 61, 63, 65, 66, 67, 74, 79, 83, 85, 86, 89, 90, 91, 97, 99, 102, 103, 106,
    107, 109, 111, 113, 114, 121, 122, 125, 126, 129, 130, 134, 135, 137, 142, 143, 145,
    149, 153, 155, 157, 158]
private def candidate21GroupedFastMask174MultipleActivePart1 : List ℕ :=
  [159, 166, 169, 171, 182, 183, 189, 191, 193, 194, 195, 205, 206, 214, 217, 218, 229,
    235, 237, 241, 251, 258, 263, 274, 275, 281, 283, 286, 287, 293, 297, 298, 306, 309,
    310, 314, 321, 327, 329, 333, 341, 343, 350, 355, 361, 362, 365, 366, 367, 373, 375,
    378, 379, 389, 390, 394, 398, 401, 402, 413, 419, 421, 425, 435]
private def candidate21GroupedFastMask174MultipleActivePart2 : List ℕ :=
  [442, 445, 447, 458, 459, 465, 467, 470, 471, 478, 481, 482, 490, 493, 494, 505, 511,
    513, 517, 527, 534, 539, 550, 551, 557, 559, 562, 563, 566, 573, 574, 582, 585, 586,
    597, 603, 605, 609, 617, 619, 626, 631, 638, 642, 643, 646, 649, 651, 654, 655, 665,
    666, 674, 677, 678, 689, 695, 711, 718, 734, 741, 746, 757, 787]
private def candidate21GroupedFastMask174MultipleActivePart3 : List ℕ :=
  [797, 803, 810, 814, 826, 833, 845, 849, 866, 877, 879, 881, 895, 902, 918, 925, 941,
    946, 961, 965, 971, 977, 986, 987, 994, 1010, 1017, 1030, 1033, 1046, 1049, 1063,
    1066, 1079, 1086, 1102, 1109, 1121, 1125, 1142, 1155, 1171, 1178, 1194, 1201, 1217,
    1222, 1229, 1238, 1247, 1263, 1270, 1286, 1293, 1297, 1298, 1306, 1309, 1322, 1339,
    1349, 1355, 1362, 1366]
private def candidate21GroupedFastMask174MultipleActivePart4 : List ℕ :=
  [1378, 1385, 1401, 1429, 1431, 1447, 1454, 1469, 1470, 1477, 1493, 1502, 1513, 1523,
    1529, 1538, 1539, 1546, 1549, 1562, 1569, 1585, 1586, 1615, 1631, 1638, 1654, 1661,
    1677, 1705, 1707, 1723, 1730, 1742, 1746, 1753, 1769, 1789, 1799, 1815, 1822, 1838,
    1845, 1861, 1891, 1907, 1914, 1930]
private def candidate21GroupedFastMask174MultipleActive : List ℕ :=
  candidate21GroupedFastMask174MultipleActivePart0 ++
          candidate21GroupedFastMask174MultipleActivePart1 ++
        candidate21GroupedFastMask174MultipleActivePart2 ++
      candidate21GroupedFastMask174MultipleActivePart3 ++
    candidate21GroupedFastMask174MultipleActivePart4
private def candidate21GroupedFastMask174MultipleActiveMask : ℕ :=
  freelyPackedNat%[0x40004080008000000200020400040800080,
    0x200002000204400408000a00000020002040004080008000000600020400240c,
    0x02080200402000206000408000a0000002000204004408200800040024062040,
    0x0040800080402042000204000408000800400022002040004080048002400240,
    0x020400040c02082200042000204000408002a004000220020400440820080000,
    0x0020042040004080008200640600ca4c40840a0228200640604ca0c008408022,
    0x8200640640ca0c00a4080228200644600ca0e60840a0228204640620ca0c0084,
    0x080228200640600ea0c00a40ea22c2c66606acca0e68840ea6282c66426acca2]
private def candidate21GroupedFastMask174MultipleR (r : Fin 1932) :=
  BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask174Multiple.cost r) r.val
    (candidate21GroupedFastMask174MultipleStart r)
    candidate21GroupedFastMask174MultipleEdges candidate21GroupedFastMask174MultipleValues
private def candidate21GroupedFastMask174MultipleActiveTest (i : ℕ) : Bool :=
  if h : i < 1932 then candidate21GroupedFastMask174MultipleR ⟨i, h⟩ else true
private theorem candidate21GroupedFastMask174MultipleActivePart0Valid :
    candidate21GroupedFastMask174MultipleActivePart0.all
        candidate21GroupedFastMask174MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask174MultipleActivePart1Valid :
    candidate21GroupedFastMask174MultipleActivePart1.all
        candidate21GroupedFastMask174MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask174MultipleActivePart2Valid :
    candidate21GroupedFastMask174MultipleActivePart2.all
        candidate21GroupedFastMask174MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask174MultipleActivePart3Valid :
    candidate21GroupedFastMask174MultipleActivePart3.all
        candidate21GroupedFastMask174MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask174MultipleActivePart4Valid :
    candidate21GroupedFastMask174MultipleActivePart4.all
        candidate21GroupedFastMask174MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask174MultipleActiveValid :
    candidate21GroupedFastMask174MultipleActive.all
        candidate21GroupedFastMask174MultipleActiveTest =
      true :=
  by
  simp only [candidate21GroupedFastMask174MultipleActive, List.all_append,
    candidate21GroupedFastMask174MultipleActivePart0Valid,
    candidate21GroupedFastMask174MultipleActivePart1Valid,
    candidate21GroupedFastMask174MultipleActivePart2Valid,
    candidate21GroupedFastMask174MultipleActivePart3Valid,
    candidate21GroupedFastMask174MultipleActivePart4Valid, Bool.true_and]
private theorem candidate21GroupedFastMask174MultipleRanges (r : Fin 1932)
    (hg : candidate21GroupedFastMask174Multiple.guard r = true) :
    BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask174Multiple.cost r) r.val
        (candidate21GroupedFastMask174MultipleStart r)
        candidate21GroupedFastMask174MultipleEdges
        candidate21GroupedFastMask174MultipleValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask174MultipleShiftCost
      candidate21GroupedFastMask174MultipleMasks
      candidate21GroupedFastMask174MultipleCover
      candidate21GroupedFastMask174MultipleActive
      candidate21GroupedFastMask174MultipleActiveMask (by decide +kernel)
      (by decide +kernel) candidate21GroupedFastMask174MultipleR _
      candidate21GroupedFastMask174MultipleActiveValid r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask174Multiple.cost v = 0 ∨
      candidate21GroupedFastMask174Multiple.cost v < v.val at hv
  simp only [candidate21GroupedFastMask174MultipleR, BitPlane.rangeCheck, ite_eq_left hv]

theorem candidate21GroupedFastMask174_universal :
    Universal candidate21GroupedFastMask174Matrix.toQuadraticForm' := by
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
    have hRep := candidate21GroupedFastMask174Multiple.represents_of_bitplane_initials
        candidate21GroupedFastMask174Coeffs (by decide +kernel)
        candidate21GroupedFastMask174MultiplePoints candidate21GroupedFastMask174MultipleValues
        candidate21GroupedFastMask174MultipleEdges candidate21GroupedFastMask174MultipleStep
        candidate21GroupedFastMask174MultipleStart candidate21GroupedFastMask174MultipleNumbers
        candidate21GroupedFastMask174MultipleSteps (by decide +kernel)
        candidate21GroupedFastMask174MultipleRanges (n := k) hk (by trivial) (by
          apply decide_eq_true
          change (k % 1932) % 4 ≠ 0 ∧ (k % 1932) % 23 ≠ 0
          simpa only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 1932),
            Nat.mod_mod_of_dvd k (by decide : 23 ∣ 1932)] using And.intro hk4 hk23)
    simpa only [heq] using hRep
  · have hRep := candidate21GroupedFastMask174Unit.represents_of_bitplane_initials
        candidate21GroupedFastMask174Coeffs (by decide +kernel)
        candidate21GroupedFastMask174UnitPoints candidate21GroupedFastMask174UnitValues
        candidate21GroupedFastMask174UnitEdges candidate21GroupedFastMask174UnitStep
        candidate21GroupedFastMask174UnitStart candidate21GroupedFastMask174UnitNumbers
        candidate21GroupedFastMask174UnitSteps (by decide +kernel)
        candidate21GroupedFastMask174UnitRanges (n := n) hn (p) (by
          apply decide_eq_true
          change (n % 84) % 4 ≠ 0
          simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 84)] using hn4)
    simpa only [one_mul] using hRep

theorem candidate21GroupedFastMask174_target_universal :
    Universal (candidate21FullUpgradeQuadTarget 174).toQuadraticForm' :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := candidate21FullUpgradeQuadTarget 174) (B :=
      candidate21GroupedFastMask174Matrix) (by decide +kernel)
  rw [he]
  exact candidate21GroupedFastMask174_universal

end Freely290
