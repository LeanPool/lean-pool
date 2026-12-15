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

/-! # Candidate 21 fast mask group 006

Finite checks and representation data for escalation candidate 21.
-/


@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 21 grouped fast mask 162 computation. -/
def candidate21GroupedFastMask162Matrix : ShiftQuaternary :=
  ![![1, 0, -2, -8], ![0, 2, -3, -1], ![0, 0, 5, 9], ![0, 0, 0, 23]]

/-- The packed integer data used for candidate 21 grouped fast mask 162 embedding. -/
def candidate21GroupedFastMask162Embedding : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 91], ![0, 1, 1, 5], ![0, 0, 1, -1], ![0, 0, 0, 23]]

theorem candidate21GroupedFastMask162Embedding_checked :
    matrixSubformCheck candidate21GroupedFastMask162Matrix
        (scaledTernaryPlusMatrix oneTwoThreeCrossTwentyThreeMatrix 1 3634)
        candidate21GroupedFastMask162Embedding =
      true :=
  by decide +kernel

/-- The packed integer data used for candidate 21 grouped fast mask 162 local. -/
abbrev candidate21GroupedFastMask162Local :=
  detFortySixShiftWord7

/-- The packed integer data used for candidate 21 grouped fast mask 162 unit guard. -/
def candidate21GroupedFastMask162UnitGuard (r : Fin 84) : Bool :=
  decide (r.val % 4 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 162 unit masks. -/
def candidate21GroupedFastMask162UnitMasks : List ShiftMaskRow :=
  [⟨0, 0xeea6eeeeaeeeeee6ee6ea⟩, ⟨1, 0x4800004000000800804⟩]
private def candidate21GroupedFastMask162UnitShiftCost (w : ℕ) :=
  3634 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 162 unit. -/
def candidate21GroupedFastMask162UnitRows (r : Fin 84) :=
  ShiftMaskRow.select candidate21GroupedFastMask162UnitMasks r.val
private theorem candidate21GroupedFastMask162UnitCover :
    detFortySixShiftWord7FastUnitRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask162UnitMasks =
      detFortySixShiftWord7FastUnitRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask162UnitGood (r : Fin 84)
    (hr : candidate21GroupedFastMask162UnitGuard r = true) :
    candidate21GroupedFastMask162Local.localGood
        ((r.val : ℤ) - (3634 : ℤ) * (candidate21GroupedFastMask162UnitRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 84) (by decide) detFortySixShiftWord7.localGood
      (detFortySixShiftWord7.localGood_mod (P := 84) (by decide) (by decide))
      detFortySixShiftWord7FastUnitValues candidate21GroupedFastMask162UnitShiftCost
      candidate21GroupedFastMask162UnitMasks candidate21GroupedFastMask162UnitCover
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask162UnitShiftCost,
    candidate21GroupedFastMask162UnitRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 162 unit. -/
def candidate21GroupedFastMask162Unit :
    NaturalShiftCase candidate21GroupedFastMask162Matrix oneTwoThreeCrossTwentyThreeMatrix
      1 3634 84
    where
  period_pos := by decide
  change := candidate21GroupedFastMask162Embedding
  change_checked := candidate21GroupedFastMask162Embedding_checked
  rows := candidate21GroupedFastMask162UnitRows
  guard := candidate21GroupedFastMask162UnitGuard
  allowed := fun k ↦ k % 23 ≠ 0
  good := candidate21GroupedFastMask162Local.localGood
  good_mod :=
    candidate21GroupedFastMask162Local.localGood_mod (P := 84) (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [one_mul, oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask162Local.represents_unit_of_multiple_shift (c := 3634)
        (w := w) (by decide) h hg
  rows_checked := candidate21GroupedFastMask162UnitGood

/-- The packed integer data used for candidate 21 grouped fast mask 162 multiple guard. -/
def candidate21GroupedFastMask162MultipleGuard (r : Fin 1932) : Bool :=
  decide (r.val % 4 ≠ 0 ∧ r.val % 23 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 162 multiple masks. -/
def candidate21GroupedFastMask162MultipleMasks : List ShiftMaskRow :=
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
      freelyPackedNat%[0xc0084082008204200608620400840820082,
        0x04200608420c0484482002204200600420c00c4082008204200608460c008400,
        0x2008204200608420c008448200a204200608422c00c408200820420060862040,
        0x004082008204204608420c0084082008204200602420c0084082008204200608,
        0x420c0004082008204224608420c008448200a20420060a420c00c40820082042,
        0x00608420c0084082008204220608420c0484082000204200608420c008408200,
        0x8204200608460c0004002008204204608420c048408200020420060a422c0084,
        0x08200820420060866040084002008204220608420c0084082008204200600422]⟩,
    ⟨2,
      freelyPackedNat%[0x48000680000c20000a0000248000680000,
        0xc20000a4000248000680000820000ac000248000680000c20000800002480006,
        0x80000c00000a4000248020280000c20000a400024a000680000c200008400024,
        0x8000680000c20000a4000248020680000c20000ac00020a000480000c20000a0,
        0x000248000680040c20000a4000248000684000c20000a4000008000480000c20,
        0x00084000248000680040c20000a4000248020684000820000a400004a0006800,
        0x00c20000a4000248000680000c00000a4000248000280000820000a400020800,
        0x0480000c20000a4000248000680040c00000a4000248000284000c20000ac000]⟩,
    ⟨3,
      freelyPackedNat%[0x20000000040000000004000800000000000,
        0x0000000000000000000008000002000000000000000400000000040000002008,
        0x0000002000000004000000400000000000000000000000000000000000000080,
        0x0000000000000000000040000000000000000200000000000000040000000004,
        0x0000000000000000000000000000000000000000000000000200000000000000,
        0x0000000000000000000000000000004000000000080000000000002000000000,
        0x0000000000000000200800000020000000000000004000800000000000000000,
        0x0000000000000000008002008000000200000000000000040000000002000000]⟩,
    ⟨4,
      freelyPackedNat%[0x200000440000880000000042200,
        0x0044000088000000000020000440000880000000002200004400008800000000,
        0x4220000440000880020000000200004000008800000000022000044000088000,
        0x0800002200000400008800000000022000044000088000000000220000440000,
        0x8800008000422000004000088000000000020000440000880000000002000004,
        0x4000088000000000220000440000880000000002200004400008800000000020,
        0x0000440000880000800002200000400008800200000022000040000088000000,
        0x0002200004400008800000000022000044000088002000000220000400000880]⟩,
    ⟨5,
      freelyPackedNat%[0x20000000000000000000000000,
        0x2000000000000000000000040000000000000000000000000000000000000000,
        0x0000020000000000000000000000000400000000000000000000000004000000,
        0x0000000000000000000000000000000000000000000000000020000000000040,
        0x0000000000000002000000000000000000000000000000000000000200200000,
        0x0000000000000000000000000000000000000000000400000000000000000002,
        0x0000000040000000000000000000000000000000000000004004000000000000,
        0x0200000000000000000000000000000000000000000000000000000040000000]⟩,
    ⟨6,
      freelyPackedNat%[0x200000000000000000000000000000000000000000000,
        0x0000000000000000000000002000000000000000000000000000000000000000,
        0x0000000000004000000000000000000000000000000000000000000000000000,
        0x0000000000000000040000000000000000200000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000004000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000]⟩,
    ⟨7,
      freelyPackedNat%[0x200000000000,
        0x0000000000000000000000000000000000000000000000000000000002000000,
        0x0000000000000000000000000000000000000000000004000000000000000000,
        0x0000000000000000000000000000000000000000000000000040000000000000,
        0x0002000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000004000,
        0x0000000000000000000000000000000000000000000000000000000000000000]⟩]
private def candidate21GroupedFastMask162MultipleShiftCost (w : ℕ) :=
  158 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 162 multiple. -/
def candidate21GroupedFastMask162MultipleRows (r : Fin 1932) :=
  ShiftMaskRow.select candidate21GroupedFastMask162MultipleMasks r.val
private theorem candidate21GroupedFastMask162MultipleCover :
    detFortySixShiftWord7FastMultipleRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask162MultipleMasks =
      detFortySixShiftWord7FastMultipleRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask162MultipleGood (r : Fin 1932)
    (hr : candidate21GroupedFastMask162MultipleGuard r = true) :
    candidate21GroupedFastMask162Local.quotientGood
        ((r.val : ℤ) -
          (158 : ℤ) * (candidate21GroupedFastMask162MultipleRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 1932) (by decide) detFortySixShiftWord7.quotientGood
      (detFortySixShiftWord7.quotientGood_mod (P := 1932) (by decide) (by decide)
        (by decide))
      detFortySixShiftWord7FastMultipleValues
      candidate21GroupedFastMask162MultipleShiftCost
      candidate21GroupedFastMask162MultipleMasks
      candidate21GroupedFastMask162MultipleCover (by decide +kernel) r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask162MultipleShiftCost,
    candidate21GroupedFastMask162MultipleRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 162 multiple. -/
def candidate21GroupedFastMask162Multiple :
    NaturalShiftCase candidate21GroupedFastMask162Matrix oneTwoThreeCrossTwentyThreeMatrix
      23 158 1932
    where
  period_pos := by decide
  change := candidate21GroupedFastMask162Embedding
  change_checked := candidate21GroupedFastMask162Embedding_checked
  rows := candidate21GroupedFastMask162MultipleRows
  guard := candidate21GroupedFastMask162MultipleGuard
  allowed := fun _ ↦ True
  good := candidate21GroupedFastMask162Local.quotientGood
  good_mod :=
    candidate21GroupedFastMask162Local.quotientGood_mod (P := 1932) (by decide)
      (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask162Local.represents_quotient hg
  rows_checked := candidate21GroupedFastMask162MultipleGood

private def candidate21GroupedFastMask162Coeffs : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 23, 0, -2, -8, -3, -1, 9⟩

private def candidate21GroupedFastMask162UnitPoints : BitPlane.Vector :=
  ⟨⟨[536899582962987368616098930429809404786145326799650480191257900664213499020428,
        664029248162063492065084358473423245210973863214020851766584320281381500906094,
        freelyPackedNat%[0xd,
          0x47864f1042c9791dc90cfdd1587d43b529ca1debac0ecb1479b6848295c9be0e],
        freelyPackedNat%[0xb,
          0x51da401a05346c2c31f700f01d591587d844f689dca98e9aa0e8c6d926a6dd8c],
        freelyPackedNat%[0xf,
          0x6769191b50ad85849ed819b2b015264796922606a089f12021d204fc0c044d60],
        freelyPackedNat%[0xe,
          0x7214666400a3ca8340001fc0e5e20004f3d9893000cffaf65e000aecfbe90000]],
      []⟩,
    ⟨[265960067231548654964318742603835834033231954807120912303519232827460967333888,
        281338960310949712737894950284062720109136400129122814857068162003156268352524,
        237916588553519134015572905979452793107975416677699008826878662679927171056648,
        231584297533153195250647483939517980757405583081620183444813448489915571372032,
        14474342438489273269750215213010588551254233570638540122700071556768275496960,
        5427754183025550846140248427548702744469504748226506331868024114615957848064],
      [freelyPackedNat%[0x9,
          0x10fd8a99993aa222a9aa377bf93deabada636adf7e541d55c51f5f121bb1fb73],
        637709436719224473641587113391120648645716760387672505615719137793503089687520,
        58376241257691374271281626176267760951890661101516382931109909122634101156274,
        7879271983228541600599738428208124434767431195688546118553320428498081300624,
        471083007054316965841858560293106471523612758475871090944832431886752937980416,
        173914290280382808575130374299409603788447822930975755571278549433458330959872]⟩,
    ⟨[774031842395193708039175525891590812638160647838678052117684789545921653120140,
        58009564542572192327236661052978121076051720351564388287599759125535844210820,
        494039214579857607429243090928191943762529433826607767416434124366552739659776,
        56539106072908298546665707095982970862053014771678394344117914400729333760,
        6901746346790563787434755862277025455047257401437800369427772388409344],
      []⟩,
    ⟨[], [12855504354165458309124874525494336958956475902879790136295488]⟩⟩
private def candidate21GroupedFastMask162UnitValues : BitPlane.Words :=
  [210624583337090428153010028576187950832998674927101021571797483520,
    freelyPackedNat%[0xf,
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff],
    617557809265686375592378586713002175217439918216749778038777055157226266340010,
    741069371118950025460856577468688677100050988748716681914723431134250526362828,
    freelyPackedNat%[0xd,
      0x2d2d2d2d2cb4b4b4b4b4ad2d2d2d2d2d2d2d2d2d2d69696969696a5a5a5a5a5a],
    728093448278130710022335772619446601177308762328206505153200726548919029109612,
    330833531066438380741021808103686807721422339973183151881669450361352782984922,
    529336274711647838408382146034863127814315805993456364688418592717389853809516,
    823410412354154889863910509062873897973440562998111118837241617636297443581040,
    940588047958406489562492738745984999627147082634195586125937312546713046097792,
    freelyPackedNat%[0xf,
      0xe001ffe001fc003ffc003f8007ff8007e001fff000fe001ffe000fe001ffe000],
    freelyPackedNat%[0xf,
      0xfffe000001ffffc000003ffff8000007fffe000000ffffe000000ffffe000000]]
private def candidate21GroupedFastMask162UnitEdges : ℕ :=
  926336713898424251096899310910183931782358371500535559012111216819593805823999
private def candidate21GroupedFastMask162UnitStep : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate21GroupedFastMask162UnitStartPacked : Array ℕ :=
  #[2157753721539171512568552614241252670967323867058402230272,
    2921397621007511631541179093716935357283434496, 262336915394395893510701056]
private def candidate21GroupedFastMask162UnitStart (r : Fin 84) : ℕ :=
  ((candidate21GroupedFastMask162UnitStartPacked.getD (r.val / 32) 0) >>>
      (8 * (r.val % 32))) %
    256

private theorem candidate21GroupedFastMask162UnitNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask162Coeffs
            candidate21GroupedFastMask162UnitPoints).check
        ⟨candidate21GroupedFastMask162UnitValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask162UnitSteps :
    BitPlane.stepCheck candidate21GroupedFastMask162UnitValues
        candidate21GroupedFastMask162UnitEdges candidate21GroupedFastMask162UnitStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask162UnitActive : List ℕ :=
  [2, 11, 23, 50, 71, 74]
private def candidate21GroupedFastMask162UnitActiveMask : ℕ :=
  0x4800004000000800804
private def candidate21GroupedFastMask162UnitR (r : Fin 84) :=
  BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask162Unit.cost r) r.val
    (candidate21GroupedFastMask162UnitStart r) candidate21GroupedFastMask162UnitEdges
    candidate21GroupedFastMask162UnitValues
private theorem candidate21GroupedFastMask162UnitRanges (r : Fin 84)
    (hg : candidate21GroupedFastMask162Unit.guard r = true) :
    BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask162Unit.cost r) r.val
        (candidate21GroupedFastMask162UnitStart r) candidate21GroupedFastMask162UnitEdges
        candidate21GroupedFastMask162UnitValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask162UnitShiftCost
      candidate21GroupedFastMask162UnitMasks candidate21GroupedFastMask162UnitCover
      candidate21GroupedFastMask162UnitActive candidate21GroupedFastMask162UnitActiveMask
      (by decide +kernel) (by decide +kernel) candidate21GroupedFastMask162UnitR _
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask162Unit.cost v = 0 ∨
      candidate21GroupedFastMask162Unit.cost v < v.val at hv
  simp only [candidate21GroupedFastMask162UnitR, BitPlane.rangeCheck, ite_eq_left hv]

private def candidate21GroupedFastMask162MultiplePoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x1201f283a91fa72c501c4cbd7f3d,
          0x4ac18f9c56b21285a8c4811a96b8d342d4be3b19b264a5bb2b0fb711c0b4e070],
        freelyPackedNat%[0x1235e67720d0f8f1500711434ca9,
          0x1bcd7586ece40b2032b4371d9d4e879227956ae8ef3190fbaf23331b9fa8f272],
        freelyPackedNat%[0x1b9eb6d84c49436a35d9dd658fe0,
          0x514a2207dd92870537371b18d6631d03a2f8471010e1b1cf04f09a7be242c04a],
        freelyPackedNat%[0xc4e22de7da392ce3a955859a4ab,
          0x6d34c7322352c324cf49550ebc44a39216fcd05087569241093b7589abdb24fc],
        freelyPackedNat%[0x22403fffe4b26a028b083ca759f,
          0x101babbd92f8344567c0d70bcaa759eb4d00515853f76f2e3a851048d2b47a00],
        freelyPackedNat%[0x22e524f8ec86dc7e77a84703821,
          0xbd3aaf8f91ab7bbe983f08c001dc05400008415025477d659f7ae6b400008000],
        freelyPackedNat%[0x17d515202510e2807812005038ae,
          0xb739ebe7f17ff7f8fbeeffe3bc33fabf5f77faaf48a000804004010020088048],
        freelyPackedNat%[0x11fbe3dfe3df3f7e87f1ff8ed359,
          0x44c558000c0250a01429140010108008250a112840a000804804800008090048],
        freelyPackedNat%[0x800180050204000c00000800002,
          0x080600c000000000000000000080000000004000000000000000000000000000]],
      [256, 0, 256]⟩,
    ⟨[freelyPackedNat%[0x2052602001000140005448013a,
          0x80020c0404c04880285900109400d602e12801108042018002048801809921a0],
        freelyPackedNat%[0x2a550086189004002040dc08109,
          0x0440a00444ce00c0a1008c308404d8c1d408004000400002810d80a142802124],
        freelyPackedNat%[0x204406021890000000441c88020,
          0x9542a804444808400050843490200000650000d400000000830c808130090000],
        freelyPackedNat%[0x9526c11080040400001400031,
          0x9540ac0404c80880a000802004005c81bc30014000420180810d80a0e4010180],
        freelyPackedNat%[0x281022c01801010400459c8402b,
          0x15008404000000400000042004244642b50001d4800008808201808114010000],
        freelyPackedNat%[0x220102040800000000458028021,
          0x15032000000040c02140040000040640a1080000800000820000080000090000],
        freelyPackedNat%[0x22c402020011010000400400001,
          0x8003040060c40800001080141000800020080100000000000000800000000000],
        freelyPackedNat%[0x4000020000001000000480008,
          0x0000000000000000000100200000020200000000000000000000000020010000]],
      [freelyPackedNat%[0x151029838812ae2a30a880042244,
          0x4a0443ba9831330540a461882843010c02067a295b2486697c02370409645852],
        freelyPackedNat%[0x1d520d138a20a6a6309a80151cc4,
          0x6abc00338b312339522471ca0b49210402c052086b1c64197450254e0040901a],
        freelyPackedNat%[0x15200110c660c0c808220041840,
          0x62b8530b1110941204a0328961db013c0247200154ace0710450520c01240c40],
        freelyPackedNat%[0x44289108a3421a4381300201c00,
          0x00b810d111318223448010ca21d8201800c31e29329cb2051802404a00240008],
        freelyPackedNat%[0x850088208442aa2017b02340284,
          0x4aa003d9830084010422210a09cb20380081bc0211a1d6400440104209420048],
        freelyPackedNat%[0x1100a0018e00cb203c9902250640,
          0x083c406200118419568072096108010c00804408661800182080010008000000],
        freelyPackedNat%[0x802a8900c26a288182a20113c84,
          0x2a00409802000006040000000200000000022020000000004800010008000000],
        freelyPackedNat%[0x400050000000002202000200000,
          0x0000002000000000000000004040200000002000100002000000000000008000]]⟩,
    ⟨[freelyPackedNat%[0x768c0001748e0b000882213808,
          0x4088002109401001428580002202030800000a00000092511200008248004012],
        freelyPackedNat%[0x46000000b00003140082011808,
          0x1201200008a00200100380000140000100100000000080148000081000010040],
        freelyPackedNat%[0x18000000006010004,
          0x0010000004401001000000000000028000000000000080000200010040002200],
        freelyPackedNat%[0x6000000308003000000011844,
          0x0000000000000000000100080000020000000000000080000000000000000000],
        freelyPackedNat%[0x20000001008000000080000000,
          0x000000000c400001000000000000030000000000000000000000018040000000],
        freelyPackedNat%[0x48,
          0x0000000000000000000080000000000000000000000000000000010000000000]],
      [freelyPackedNat%[0x4000081c2000100288100000000,
          0x200443020000042c000042400800000400013423140000002810420001240800],
        freelyPackedNat%[0xc0021400400010001000000c000,
          0x040001002010008a0000000400b09810a2060010408308200004000400000500],
        freelyPackedNat%[0x80000000000000000200000020,
          0x0000880000000000000000000400000000000000000000000000000000000400]]⟩,
    ⟨[freelyPackedNat%[0x100060004000c02000c00002,
          0x080200c000000000000000000000000000004000000000000000000000000000],
        freelyPackedNat%[0x4000c00000000002,
          0x0806000000000000000000000000000000004000000000000000000000000000]],
      [freelyPackedNat%[0x1fd9efff9ecf3ffc3fdf7b3ee7b1,
          0xf7f9ff3ff3bffffefffe7ff7fffffcffffffbfffffff7feffdfffe7fbfffdfff]]⟩⟩
private def candidate21GroupedFastMask162MultipleValues : BitPlane.Words :=
  [freelyPackedNat%[0x1cde7e1e7ef3f8f0ffc3670e83bc,
      0x3f387cff35bc86fb7f425f7dfd06fbbfc86f85fe86fddfec92f6f5ebbf922f6f],
    freelyPackedNat%[0x1f3f9fe7f9fcff3ff0fcfcfffc7f,
      0xcfcffff3cf73fb0ddefde18b7bfb0f6f3fb0fbbdfb06b7dbffa92f96fd7ffa93],
    freelyPackedNat%[0x1aacb4d2d29aa96959555659b526,
      0xa55d3a59576d36643265336736b665192c99d69b36628e49c79c7d5e5ac6a639],
    freelyPackedNat%[0x12bffaa8189abdd695205662ff5b,
      0x5809d26bf959dfb7648a45baa420494d4e9d64addfb3dcab1b71962591a53120],
    freelyPackedNat%[0x6638861b18698f1bcd331287046,
      0xc4ccb92b303753592ba8ea2e8a7310581ba857e8acab36a0b754af62fa93756b],
    freelyPackedNat%[0x1852ad2ca2172996da66beb0c658,
      0xa9a13eb2952ee0906d70923bb540917ee48167724c3baf0555c1f7d5e02a7c3e],
    freelyPackedNat%[0x12cc0c7a419d42bfe4026dcd42bf,
      0x50a1adc6b1d79d2aa830da8b5f9d299c86ad7f8f910e4b386666c4468cf399b2],
    freelyPackedNat%[0x86aa6d55535a9eaaba8a955ebaa,
      0xaa04e557e262b1632469f6ebce4e9c655244d518b1630eb1ce7c669726cb5e74],
    freelyPackedNat%[0x848be7fb7fa94019220adc1e3b9,
      0xf7f3f2380385162cc5aa172c58d8b00f878f3534e9d38d41b07b07e7d0f51f80],
    freelyPackedNat%[0x1cb4c961d81ca50e230cb199933d,
      0x3b3d345f3bfa4770ee02fc0ff08fe27a22fa27e8aea3f281b78486f828f66048],
    freelyPackedNat%[0x8c4f979ce3f67cd9c1f3e49ec34,
      0xc7c37fc3c3fda820fbd4142fafa0a275d80a16d700a3fd7e000487ffd7010048],
    freelyPackedNat%[0x1704e681bfc067f0803fc0c9ffc0,
      0x0ff880c3fc000020ffffebd00080a27ffff5880000a3fffffffb780000010048],
    freelyPackedNat%[0x800f6fe502045fddfd00061eff6,
      0xf4054863fffdaf7f1429142050d00075daf5aed7affc02804804810028098000],
    freelyPackedNat%[0x17fb1000302027ffbfcfffd60002,
      0x0c034823ffffffdfebd6ebdfafaf5d800000600000a002804804810028088048],
    freelyPackedNat%[0x8041900200045fddfefff97eff4,
      0xf7fdffbc000250a01429142050d0a20a250a3128500000000000000000010000],
    freelyPackedNat%[0x17fbf6ffefdfd800402000400002,
      0x0c034860000250a0142914205050a20a250a112850a002804804810028088048],
    freelyPackedNat%[0x80419003020620260300068100b,
      0x0802004000000000000000000080000000002000000000000000000000010000],
    freelyPackedNat%[0x40000000800000800000,
      0x0004008000000000000000000000000000004000000000000000000000000000]]
private def candidate21GroupedFastMask162MultipleEdges : ℕ :=
  freelyPackedNat%[0x4020c8038103101701800740805,
    0x8603a470000128500a148a10286851051285389428500140240240801404c024]
private def candidate21GroupedFastMask162MultipleStep : List Bool :=
  [false, false, true, false, true, false, false, true, true, false, true, true, false,
    true, false, true]

private def candidate21GroupedFastMask162MultipleStartPacked : Array ℕ :=
  #[freelyPackedNat%[0x38000,
      0x0000001a000003016000500012000401c0000028100000010000200000000000],
    freelyPackedNat%[0x100003e0,
      0x00007838000000034000c80000000000030000b8580000000542800000482200],
    623119531809175803354440604862904556174988464195162420200187005163035705856,
    freelyPackedNat%[0xf4780,
      0x0000e87200000000000000e06e001b0006a001a0cc0000188c00000170005a00],
    freelyPackedNat%[0x27134980,
      0x0258009400000009000000008c00229100000000008600211040000001007e00],
    freelyPackedNat%[0x2a000000,
      0x000000000029800a400001440000280000000000009e00000000000000000000],
    freelyPackedNat%[0xbe0,
      0x00017400000016c00000000000000000000002d000b2000016000002b0000000],
    2904287235645652928365677046538287992605401753586483000595256383077613568,
    freelyPackedNat%[0x39000000,
      0x038000000000000000000000de00001ac0000350000000000000000000000000],
    freelyPackedNat%[0x3f1f0000,
      0x000000f600001e40000001dc00000000000000000000003b000ea00001d00000],
    53936781694123484427841492988056049390219704229152433331240960,
    freelyPackedNat%[0x240000,
      0x0470000000460000000000000000000011600002291000438000000000000000],
    2180979452571205438349466434904899525679875514328041570106028287707001725440,
    freelyPackedNat%[0x52001460,
      0x00000000000000000005128540004f8000000000013a00000013600000000000],
    freelyPackedNat%[0x58abd5c0,
      0x0002b400005580000005480000000000000000000150000029c0000530000000],
    37920122233912589852742991857127768287116870059657841564125757440,
    freelyPackedNat%[0x60801800,
      0x0000000000000000000000000000002fd7c005e8000000000017600000017200],
    2855235694580509618066611811614351169034326417131761360556102833005362937856,
    freelyPackedNat%[0x1a80,
      0x0698000000000000000693400000000019e000033400000032c0000000000000],
    2489119976079194032834805977181945545231926143488,
    9625907595598948820477050074347770094813184,
    freelyPackedNat%[0x1c20,
      0x000001c0000000000000000000000000000000000000000037c0000003780000],
    0,
    freelyPackedNat%[0x3a0000,
      0x000000000000000000000001c800000000000718000000710000000000000000],
    12725094827078707208842891533415462518585556410110144107831477108211712,
    13102534176249759084682838295923775524772117690056347104338226490497536,
    freelyPackedNat%[0x3dc000,
      0x0003d800000000000000000000000000000000000000007a80000007a0000000],
    195374791516742098196717570201358256564573611559526443515904,
    freelyPackedNat%[0x7e000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    7039781273828415628993896862019480554363794976873954176370982087274004480,
    105254441898966843141180930292487663176074376012347156998521856,
    freelyPackedNat%[0x84800000,
      0x0840000000000000000000000000000000000000000000838000000000000000],
    108468317989054419360850492773015640550251427419332701900505088,
    214990734436993816161421147650556109934148370952610501361664,
    3971872201679400632409494993145504744969691068192458623997310991595168858112,
    1660265860031980692539043048089893526455791504064512, 691505568829595433977249792,
    59443852134090597014585348617970683772608135558926696549065949184,
    24755542193857275828353262970381883408384,
    4183893849395214092453248481759231045479481867801465692831973864050689985536,
    8408699525697615950292416788216907522956425888246545434586013539372105728,
    freelyPackedNat%[0x2680,
      0x0000000000000000000000000000000000000004cc0000004c80000000000000],
    158208, 13545960462585204196585391929875817958473728,
    freelyPackedNat%[0x2780,
      0x0000027600000000000000000000000000000000000000004e80000004e00000],
    17200445973642108188997555625518524369780498141580885242944103338999808,
    freelyPackedNat%[0x508000,
      0x0000000000000000000000000000000000000a08000000a00000000000000000],
    freelyPackedNat%[0x520000,
      0x0000028e00000028c000000000000000000000000288000000000000050c0000],
    0,
    freelyPackedNat%[0x540000,
      0x00053c0000000000000000000000000029600000000000a50000000a48000000],
    265207548323935122051597370969857045053960356416293343068160,
    freelyPackedNat%[0xa9800000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    9441589002546482729483824940584923087325201185794106612682316273000906752,
    3950621613467419908087560060455179216982122430464,
    freelyPackedNat%[0xaf000000,
      0x0ae8000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0x2c20,
      0x00000000000058000000057c0000000000000000000000000000000000000000],
    2087024338108588517840675228212528297869568188088320,
    5074384770117156123503354392520096848375975186924755077712355708997254250496,
    2110408364336449226909005360154016395052025731088384, 880097996692186781882253312, 0]
private def candidate21GroupedFastMask162MultipleStart (r : Fin 1932) : ℕ :=
  ((candidate21GroupedFastMask162MultipleStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask162MultipleNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask162Coeffs
            candidate21GroupedFastMask162MultiplePoints).check
        ⟨candidate21GroupedFastMask162MultipleValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask162MultipleSteps :
    BitPlane.stepCheck candidate21GroupedFastMask162MultipleValues
        candidate21GroupedFastMask162MultipleEdges
        candidate21GroupedFastMask162MultipleStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask162MultipleActivePart0 : List ℕ :=
  [1, 5, 7, 10, 11, 14, 15, 17, 19, 21, 22, 25, 30, 33, 34, 37, 38, 42, 43, 45, 51, 53,
    57, 58, 61, 63, 65, 66, 67, 74, 79, 83, 85, 86, 89, 90, 91, 97, 99, 102, 103, 106,
    107, 109, 111, 113, 114, 121, 122, 125, 126, 129, 130, 134, 135, 137, 142, 143, 145,
    149, 153, 155, 157, 158]
private def candidate21GroupedFastMask162MultipleActivePart1 : List ℕ :=
  [159, 169, 175, 178, 181, 183, 191, 195, 198, 201, 203, 214, 218, 221, 226, 227, 237,
    241, 247, 249, 250, 267, 270, 273, 283, 287, 290, 293, 295, 306, 310, 313, 318, 319,
    327, 329, 333, 339, 341, 342, 359, 361, 362, 365, 375, 379, 382, 385, 387, 398, 402,
    405, 410, 411, 421, 425, 431, 433, 434, 435, 445, 447, 451, 454]
private def candidate21GroupedFastMask162MultipleActivePart2 : List ℕ :=
  [457, 467, 471, 474, 477, 478, 479, 490, 494, 497, 502, 503, 513, 517, 523, 525, 526,
    541, 543, 546, 549, 559, 563, 566, 569, 571, 582, 586, 589, 594, 595, 603, 605, 609,
    610, 615, 617, 618, 625, 646, 651, 655, 674, 678, 697, 701, 743, 747, 753, 766, 770,
    789, 793, 801, 822, 825, 835, 839, 858, 862, 881, 885, 927, 931]
private def candidate21GroupedFastMask162MultipleActivePart3 : List ℕ :=
  [950, 954, 961, 973, 977, 982, 999, 1019, 1023, 1026, 1030, 1042, 1046, 1065, 1066,
    1069, 1077, 1098, 1111, 1115, 1129, 1134, 1138, 1157, 1161, 1198, 1203, 1207, 1226,
    1230, 1249, 1253, 1275, 1287, 1295, 1299, 1305, 1306, 1318, 1322, 1341, 1345, 1387,
    1391, 1410, 1414, 1433, 1437, 1465, 1479, 1483, 1502, 1506, 1513, 1525, 1529, 1534,
    1571, 1575, 1581, 1594, 1598, 1617, 1621]
private def candidate21GroupedFastMask162MultipleActivePart4 : List ℕ :=
  [1663, 1667, 1686, 1690, 1698, 1709, 1713, 1755, 1759, 1778, 1782, 1789, 1801, 1805,
    1810, 1847, 1851, 1870, 1874, 1893, 1897]
private def candidate21GroupedFastMask162MultipleActive : List ℕ :=
  candidate21GroupedFastMask162MultipleActivePart0 ++
          candidate21GroupedFastMask162MultipleActivePart1 ++
        candidate21GroupedFastMask162MultipleActivePart2 ++
      candidate21GroupedFastMask162MultipleActivePart3 ++
    candidate21GroupedFastMask162MultipleActivePart4
private def candidate21GroupedFastMask162MultipleActiveMask : ℕ :=
  freelyPackedNat%[0x220000440000880000000042200,
    0x2044000088000000000220040440000880000000002200004400208800000000,
    0x4220020440000880020000002200004400008800000000022000044006088080,
    0x0800002200004400008840000000022000044200088004000020260000440044,
    0x8800008000422002044000088000000000220000440000880240000202200004,
    0x4002088000000000220000440000884000020686280c24400a488024a0006822,
    0x00c24400e4880248a00e82200c24400a4880268000682280c24400a488024800,
    0x0682200c24400a4880a48200ea22c2c66606acca0e68840ea6282c66426acca2]
private def candidate21GroupedFastMask162MultipleR (r : Fin 1932) :=
  BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask162Multiple.cost r) r.val
    (candidate21GroupedFastMask162MultipleStart r)
    candidate21GroupedFastMask162MultipleEdges candidate21GroupedFastMask162MultipleValues
private def candidate21GroupedFastMask162MultipleActiveTest (i : ℕ) : Bool :=
  if h : i < 1932 then candidate21GroupedFastMask162MultipleR ⟨i, h⟩ else true
private theorem candidate21GroupedFastMask162MultipleActivePart0Valid :
    candidate21GroupedFastMask162MultipleActivePart0.all
        candidate21GroupedFastMask162MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask162MultipleActivePart1Valid :
    candidate21GroupedFastMask162MultipleActivePart1.all
        candidate21GroupedFastMask162MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask162MultipleActivePart2Valid :
    candidate21GroupedFastMask162MultipleActivePart2.all
        candidate21GroupedFastMask162MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask162MultipleActivePart3Valid :
    candidate21GroupedFastMask162MultipleActivePart3.all
        candidate21GroupedFastMask162MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask162MultipleActivePart4Valid :
    candidate21GroupedFastMask162MultipleActivePart4.all
        candidate21GroupedFastMask162MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask162MultipleActiveValid :
    candidate21GroupedFastMask162MultipleActive.all
        candidate21GroupedFastMask162MultipleActiveTest =
      true :=
  by
  simp only [candidate21GroupedFastMask162MultipleActive, List.all_append,
    candidate21GroupedFastMask162MultipleActivePart0Valid,
    candidate21GroupedFastMask162MultipleActivePart1Valid,
    candidate21GroupedFastMask162MultipleActivePart2Valid,
    candidate21GroupedFastMask162MultipleActivePart3Valid,
    candidate21GroupedFastMask162MultipleActivePart4Valid, Bool.true_and]
private theorem candidate21GroupedFastMask162MultipleRanges (r : Fin 1932)
    (hg : candidate21GroupedFastMask162Multiple.guard r = true) :
    BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask162Multiple.cost r) r.val
        (candidate21GroupedFastMask162MultipleStart r)
        candidate21GroupedFastMask162MultipleEdges
        candidate21GroupedFastMask162MultipleValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask162MultipleShiftCost
      candidate21GroupedFastMask162MultipleMasks
      candidate21GroupedFastMask162MultipleCover
      candidate21GroupedFastMask162MultipleActive
      candidate21GroupedFastMask162MultipleActiveMask (by decide +kernel)
      (by decide +kernel) candidate21GroupedFastMask162MultipleR _
      candidate21GroupedFastMask162MultipleActiveValid r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask162Multiple.cost v = 0 ∨
      candidate21GroupedFastMask162Multiple.cost v < v.val at hv
  simp only [candidate21GroupedFastMask162MultipleR, BitPlane.rangeCheck, ite_eq_left hv]

theorem candidate21GroupedFastMask162_universal :
    Universal candidate21GroupedFastMask162Matrix.toQuadraticForm' := by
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
    have hRep := candidate21GroupedFastMask162Multiple.represents_of_bitplane_initials
        candidate21GroupedFastMask162Coeffs (by decide +kernel)
        candidate21GroupedFastMask162MultiplePoints candidate21GroupedFastMask162MultipleValues
        candidate21GroupedFastMask162MultipleEdges candidate21GroupedFastMask162MultipleStep
        candidate21GroupedFastMask162MultipleStart candidate21GroupedFastMask162MultipleNumbers
        candidate21GroupedFastMask162MultipleSteps (by decide +kernel)
        candidate21GroupedFastMask162MultipleRanges (n := k) hk (by trivial) (by
          apply decide_eq_true
          change (k % 1932) % 4 ≠ 0 ∧ (k % 1932) % 23 ≠ 0
          simpa only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 1932),
            Nat.mod_mod_of_dvd k (by decide : 23 ∣ 1932)] using And.intro hk4 hk23)
    simpa only [heq] using hRep
  · have hRep := candidate21GroupedFastMask162Unit.represents_of_bitplane_initials
        candidate21GroupedFastMask162Coeffs (by decide +kernel)
        candidate21GroupedFastMask162UnitPoints candidate21GroupedFastMask162UnitValues
        candidate21GroupedFastMask162UnitEdges candidate21GroupedFastMask162UnitStep
        candidate21GroupedFastMask162UnitStart candidate21GroupedFastMask162UnitNumbers
        candidate21GroupedFastMask162UnitSteps (by decide +kernel)
        candidate21GroupedFastMask162UnitRanges (n := n) hn (p) (by
          apply decide_eq_true
          change (n % 84) % 4 ≠ 0
          simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 84)] using hn4)
    simpa only [one_mul] using hRep

theorem candidate21GroupedFastMask162_target_universal :
    Universal (candidate21FullUpgradeQuadTarget 162).toQuadraticForm' :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := candidate21FullUpgradeQuadTarget 162) (B :=
      candidate21GroupedFastMask162Matrix) (by decide +kernel)
  rw [he]
  exact candidate21GroupedFastMask162_universal

/-- The integral matrix for the candidate 21 grouped fast mask 159 computation. -/
def candidate21GroupedFastMask159Matrix : ShiftQuaternary :=
  ![![1, 0, -2, -8], ![0, 2, -3, -1], ![0, 0, 5, 10], ![0, 0, 0, 23]]

/-- The packed integer data used for candidate 21 grouped fast mask 159 embedding. -/
def candidate21GroupedFastMask159Embedding : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 87], ![0, 1, 1, 2], ![0, 0, 1, -5], ![0, 0, 0, 23]]

theorem candidate21GroupedFastMask159Embedding_checked :
    matrixSubformCheck candidate21GroupedFastMask159Matrix
        (scaledTernaryPlusMatrix oneTwoThreeCrossTwentyThreeMatrix 1 3565)
        candidate21GroupedFastMask159Embedding =
      true :=
  by decide +kernel

/-- The packed integer data used for candidate 21 grouped fast mask 159 local. -/
abbrev candidate21GroupedFastMask159Local :=
  detFortySixShiftWord7

/-- The packed integer data used for candidate 21 grouped fast mask 159 unit guard. -/
def candidate21GroupedFastMask159UnitGuard (r : Fin 84) : Bool :=
  decide (r.val % 4 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 159 unit masks. -/
def candidate21GroupedFastMask159UnitMasks : List ShiftMaskRow :=
  [⟨0, 0xeea6eeeeaeeeeee6ee6ea⟩, ⟨1, 0x4800004000000800804⟩]
private def candidate21GroupedFastMask159UnitShiftCost (w : ℕ) :=
  3565 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 159 unit. -/
def candidate21GroupedFastMask159UnitRows (r : Fin 84) :=
  ShiftMaskRow.select candidate21GroupedFastMask159UnitMasks r.val
private theorem candidate21GroupedFastMask159UnitCover :
    detFortySixShiftWord7FastUnitRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask159UnitMasks =
      detFortySixShiftWord7FastUnitRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask159UnitGood (r : Fin 84)
    (hr : candidate21GroupedFastMask159UnitGuard r = true) :
    candidate21GroupedFastMask159Local.localGood
        ((r.val : ℤ) - (3565 : ℤ) * (candidate21GroupedFastMask159UnitRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 84) (by decide) detFortySixShiftWord7.localGood
      (detFortySixShiftWord7.localGood_mod (P := 84) (by decide) (by decide))
      detFortySixShiftWord7FastUnitValues candidate21GroupedFastMask159UnitShiftCost
      candidate21GroupedFastMask159UnitMasks candidate21GroupedFastMask159UnitCover
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask159UnitShiftCost,
    candidate21GroupedFastMask159UnitRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 159 unit. -/
def candidate21GroupedFastMask159Unit :
    NaturalShiftCase candidate21GroupedFastMask159Matrix oneTwoThreeCrossTwentyThreeMatrix
      1 3565 84
    where
  period_pos := by decide
  change := candidate21GroupedFastMask159Embedding
  change_checked := candidate21GroupedFastMask159Embedding_checked
  rows := candidate21GroupedFastMask159UnitRows
  guard := candidate21GroupedFastMask159UnitGuard
  allowed := fun k ↦ k % 23 ≠ 0
  good := candidate21GroupedFastMask159Local.localGood
  good_mod :=
    candidate21GroupedFastMask159Local.localGood_mod (P := 84) (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [one_mul, oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask159Local.represents_unit_of_multiple_shift (c := 3565)
        (w := w) (by decide) h hg
  rows_checked := candidate21GroupedFastMask159UnitGood

/-- The packed integer data used for candidate 21 grouped fast mask 159 multiple guard. -/
def candidate21GroupedFastMask159MultipleGuard (r : Fin 1932) : Bool :=
  decide (r.val % 4 ≠ 0 ∧ r.val % 23 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 159 multiple masks. -/
def candidate21GroupedFastMask159MultipleMasks : List ShiftMaskRow :=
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
      freelyPackedNat%[0x600800e00000c0240280480600800e00200,
        0xe0240280480600800e00220c0042280480600800c00200c02402804c0600800e,
        0x00200e0240280484600800e00220c0240280480402800c00200c02402c048060,
        0x0800e00200c0244280484600800e00200c0042080480402800e00200c02402c0,
        0x480600800e00200e0264280480600800e04220c0240080480600800c00000c02,
        0x40280480600800e00200c0260280484600800e04200c0240280480402800e000,
        0x00c02402c04c0600800e00200c0244280480600800e00200c024008048060080,
        0x0e00200c02402804c0600800e00200c0260280480600800e04200c0042280480]⟩,
    ⟨2,
      freelyPackedNat%[0x400a2680044000288200400400a2080,
        0x044000288200400440a0080044000288200000400a2480004000088000402400,
        0xa2080040000288200400440a2080044000288220400400a20800440002880004,
        0x00400a2080040000288200400400a0080044000288200000000a248004400028,
        0x820040040082080044000288200400440a2080044000288200400000a2080044,
        0x00028800040040082080040000288200400400a2080044000288200400400a22,
        0x80004000088200402400a2080044000288200400400a20800440002882204000,
        0x00a208000400008820040240082080044000288200400400a008004400028822]⟩,
    ⟨3,
      freelyPackedNat%[0x4000000000000000000000000000040000,
        0x0000000000000000000000000200000000040000200000000000200200000000,
        0x4000000000000000020000000000000000000000000002000000000000002000,
        0x0000000000000000000000000200000000020020000004004000000000000000,
        0x0000000000400400000000000000000000000000000200000000040200000000,
        0x0000002000000000004000000000000000020000000000000000000000000000,
        0x0000000020000000000000000000000000000000000000000000020000000004,
        0x0000000000000200000000000000400000000000002000000000000200000000]⟩,
    ⟨4,
      freelyPackedNat%[0x80800000000202000400200808000000002,
        0x0200000400080800000000202000404000808400000002020004000008080000,
        0x000020000000400080802000000002000404000a084000000020200040420080,
        0x80000000020200040400080800000000202000404000a0800000000202000400,
        0x0008080000000020200000400080800000000202000404000808400000002020,
        0x0040400080800000000202000404000808000000002020004040008080000000,
        0x0202000404000808000000002000004040008080000000000200040400080800,
        0x0000002020004042008080000000020000040400080800000000002000404000]⟩,
    ⟨5,
      freelyPackedNat%[0x4000000000000000,
        0x0000000000000400000000000000000000000000000000040000040000000000,
        0x0000002000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000200000000000000000000004,
        0x0000000000000000000000000000000000000000000002000000000000000000,
        0x0000000000000000000000000000000004000000000000000000002000000000,
        0x0004000000000000000000000000000000000040000000000000000200000000,
        0x0000000040000000000000000000000200000000000000000000000000000000]⟩,
    ⟨6,
      freelyPackedNat%[0x40000000000000000000000000000000000000000000000000000000000,
        0x0000000000400000000000000002000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000200000000040000000000000000000000000000000000000200000,
        0x0000000000000002000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000200000000020000000000000000,
        0x0000000000000000000000000200000000000000000000000000200000000000]⟩,
    ⟨7,
      freelyPackedNat%[0x200000000000000000000000000000000000000000000,
        0x0000000400000000000000000000000000000000000000000000000000000000,
        0x0000000000004000000000000000020000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000400000000000000000000000000000000000000000,
        0x0000000000000000000000000020000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000]⟩,
    ⟨8, 0x200000000000000⟩]
private def candidate21GroupedFastMask159MultipleShiftCost (w : ℕ) :=
  155 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 159 multiple. -/
def candidate21GroupedFastMask159MultipleRows (r : Fin 1932) :=
  ShiftMaskRow.select candidate21GroupedFastMask159MultipleMasks r.val
private theorem candidate21GroupedFastMask159MultipleCover :
    detFortySixShiftWord7FastMultipleRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask159MultipleMasks =
      detFortySixShiftWord7FastMultipleRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask159MultipleGood (r : Fin 1932)
    (hr : candidate21GroupedFastMask159MultipleGuard r = true) :
    candidate21GroupedFastMask159Local.quotientGood
        ((r.val : ℤ) -
          (155 : ℤ) * (candidate21GroupedFastMask159MultipleRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 1932) (by decide) detFortySixShiftWord7.quotientGood
      (detFortySixShiftWord7.quotientGood_mod (P := 1932) (by decide) (by decide)
        (by decide))
      detFortySixShiftWord7FastMultipleValues
      candidate21GroupedFastMask159MultipleShiftCost
      candidate21GroupedFastMask159MultipleMasks
      candidate21GroupedFastMask159MultipleCover (by decide +kernel) r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask159MultipleShiftCost,
    candidate21GroupedFastMask159MultipleRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 159 multiple. -/
def candidate21GroupedFastMask159Multiple :
    NaturalShiftCase candidate21GroupedFastMask159Matrix oneTwoThreeCrossTwentyThreeMatrix
      23 155 1932
    where
  period_pos := by decide
  change := candidate21GroupedFastMask159Embedding
  change_checked := candidate21GroupedFastMask159Embedding_checked
  rows := candidate21GroupedFastMask159MultipleRows
  guard := candidate21GroupedFastMask159MultipleGuard
  allowed := fun _ ↦ True
  good := candidate21GroupedFastMask159Local.quotientGood
  good_mod :=
    candidate21GroupedFastMask159Local.quotientGood_mod (P := 1932) (by decide)
      (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask159Local.represents_quotient hg
  rows_checked := candidate21GroupedFastMask159MultipleGood

private def candidate21GroupedFastMask159Coeffs : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 23, 0, -2, -8, -3, -1, 10⟩

private def candidate21GroupedFastMask159UnitPoints : BitPlane.Vector :=
  ⟨⟨[33556223935181642495887657534909602169408246945103182751511623547982449214604,
        41501828010134360368027853867602808797928355793841323052483540156087139854958,
        38206997601194381939534263222375465631675793120770331406488179034936264211982,
        24024951470031502462088610269611078194159757581154321071403936648014986665356,
        53582408767952282167960918356758679662664061033524927747065405582097483320672,
        46647015236121369207954852503795286136947140589680719052914825027910537641984],
      []⟩,
    ⟨[16622504201971797388529059026390648549942663910910949982652634842149117362176,
        17583685019436004210994163442083779501195172287911092092202457787581831447564,
        14869786784594953913833111856139091206555474381842561191981756421567637095432,
        14474018595823720261470864664861759040401684521486839464285811871055604482048,
        904646402405586010280766300365243150406609033483397171554940988868486627328,
        339234636440744064487537933300947488025130693459777889539419492718194196480],
      [7717316481497549693353243867460594922852739741150489283734897695690138450803,
        39856839794949669291223030095777785302388591829889117189324285541643368561632,
        3648515078600620633427306292672786019244262160109941095552022717473334880690,
        492454498951874560581817563800993376589775554113411816223951378169124110480,
        29442687940898153520731081729884976835957822032990003125106001299593661297152,
        10869643142518066639836279520063276292506711796439008425473866038031283126272]⟩,
    ⟨[48376990149705091820997878532072909125174482993578089631965979347140192640140,
        3625597783910892234344506632264193907924793482745955619685773456435879352452,
        30877450911234518447667778825407034680275216101006928725622025648580612898816,
        3533694129556768659166641769538231620548350311665884837299841392426614784,
        431359146674410236714672241392314091427231418077502613263969805139968],
      [23384026197294446691258957323460528314494920687616]⟩,
    ⟨[], [1606938044282374301739256539032421637216915986440754728796224]⟩⟩
private def candidate21GroupedFastMask159UnitValues : BitPlane.Words :=
  [13164036458566655181886500451847056735201410904193589624384258048,
    57896044618658097711785492504343953926634992332820282019728792003956564819967,
    38597363079101010462370806117835340451166234114249079851826713205186698586794,
    46316835694931743784011821264178988391954342091642862889963536211176435010764,
    37462146517956788406032796228962970583769505758886936191412381658167375452762,
    45505840517388752566956235079468394313261473123299570791840379371619076576108,
    20677095691654338140073989824840091575847059561803285554931675188789948823258,
    33083517169481751054694489521221444447661649972968422549925504735758490458988,
    51463150772140531299364881851939095444742179460172756798129547184970173717616,
    890708378735827129459929478312470683589729094057716867212424892234602127232,
    56991639723467727297372223869564347773157339877560040352490274709164533997568,
    57895823762788164399986053350544089977422748255503299271127522570133961703424]
private def candidate21GroupedFastMask159UnitEdges : ℕ :=
  28948022309322466837663459931425680459402396156895964215838447274886558646271
private def candidate21GroupedFastMask159UnitStep : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate21GroupedFastMask159UnitStartPacked : Array ℕ :=
  #[2108713864231463069101085509372133292081702870079802179584,
    2876796130610450385258107657171638634271473664, 257501211899764594698092544]
private def candidate21GroupedFastMask159UnitStart (r : Fin 84) : ℕ :=
  ((candidate21GroupedFastMask159UnitStartPacked.getD (r.val / 32) 0) >>>
      (8 * (r.val % 32))) %
    256

private theorem candidate21GroupedFastMask159UnitNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask159Coeffs
            candidate21GroupedFastMask159UnitPoints).check
        ⟨candidate21GroupedFastMask159UnitValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask159UnitSteps :
    BitPlane.stepCheck candidate21GroupedFastMask159UnitValues
        candidate21GroupedFastMask159UnitEdges candidate21GroupedFastMask159UnitStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask159UnitActive : List ℕ :=
  [2, 11, 23, 50, 71, 74]
private def candidate21GroupedFastMask159UnitActiveMask : ℕ :=
  0x4800004000000800804
private def candidate21GroupedFastMask159UnitR (r : Fin 84) :=
  BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask159Unit.cost r) r.val
    (candidate21GroupedFastMask159UnitStart r) candidate21GroupedFastMask159UnitEdges
    candidate21GroupedFastMask159UnitValues
private theorem candidate21GroupedFastMask159UnitRanges (r : Fin 84)
    (hg : candidate21GroupedFastMask159Unit.guard r = true) :
    BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask159Unit.cost r) r.val
        (candidate21GroupedFastMask159UnitStart r) candidate21GroupedFastMask159UnitEdges
        candidate21GroupedFastMask159UnitValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask159UnitShiftCost
      candidate21GroupedFastMask159UnitMasks candidate21GroupedFastMask159UnitCover
      candidate21GroupedFastMask159UnitActive candidate21GroupedFastMask159UnitActiveMask
      (by decide +kernel) (by decide +kernel) candidate21GroupedFastMask159UnitR _
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask159Unit.cost v = 0 ∨
      candidate21GroupedFastMask159Unit.cost v < v.val at hv
  simp only [candidate21GroupedFastMask159UnitR, BitPlane.rangeCheck, ite_eq_left hv]

private def candidate21GroupedFastMask159MultiplePoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x40748e5ea3724ad208f55169fcf7c1,
          0x6fcf050a09e027bf630886f12bacc92c0503055e650efbf6b87fe01e21e22692],
        freelyPackedNat%[0x24c45bdacd05eee24402807f4fc576,
          0x48f58f90af08b5d400cee292ac9ee668332b4e865b9aa574f95e905d2ee92dd0],
        freelyPackedNat%[0x59475fd99e7e173ad4d593e8d8eb95,
          0xa49a0a91cf02f7342ab5e3f6284e5dc167af5548874b6e5bd744937f5294c680],
        freelyPackedNat%[0x13913a595184d5a78de493a222c7d5,
          0xd3f118aa424696b1f744e2e51789cf6457f2f9fdee86c00f897aa85cd3feb5bc],
        freelyPackedNat%[0x4a529dddd02ed72364d88cd9bf47c,
          0x24fe5f1e90b9ad4cd154a3edc7fc78fcd9424950fedc7af2a40986f70beb7800],
        freelyPackedNat%[0x26b1475f2e9ffacfcb2f482624a618,
          0x2cfb5e99907551d31aa91c2ac802605c12044972add5de2c6b36790021001000],
        freelyPackedNat%[0x5bcab6220995e30200250c2824a248,
          0x28fe5fb5f6fffe9f6d3fb5d537fd9f938dfbe6881008408400410401d1840040],
        freelyPackedNat%[0x5b7ba0fd2e2e1dfdd9def9d3d99bab,
          0xd002a081050001200a04480800880811214200a9104860801041040181041040],
        freelyPackedNat%[0x40c008051020000100400000410,
          0x0004010600000000000000018001000000000000000000000000000160000000]],
      [1725436586697640946858688965569256363112777243042596674819428074913792,
        1725436586697640946858688965569256363112777243042596638790631055949824,
        36028797018963968]⟩,
    ⟨[freelyPackedNat%[0x7401c242d2522010002417881000d,
          0x022120280140020525c000c30022850004021404050108802004000c00227032],
        freelyPackedNat%[0x21c45402080360000d126838800009,
          0x8000020201100a0c200100c300200c0000500810054000100868090a82206016],
        freelyPackedNat%[0x6c009062406210026002380800005,
          0x0000023a01100a0005d000800000050100501880000000002820080818001100],
        freelyPackedNat%[0x7805c2708220201a4004a18810020,
          0x82210a3801180004a0000002003205018c12089004000800082c090694004120],
        freelyPackedNat%[0x22c4080209200301261003b8810008,
          0x0221021200080a0824000003003289000000189400400000200808080c000000],
        freelyPackedNat%[0x28404060104610526000b5000000c,
          0x0220008200480a0c0550000380028c0000001084010100900040000000000000],
        freelyPackedNat%[0x28008022924610026102828000004,
          0x0001002a00000000808000010000080100400000004000000000000000001000],
        freelyPackedNat%[0x240059000000000000000a00000000,
          0x0200000000000000204000000000800000000000000000000000000010000000],
        2147483648],
      [freelyPackedNat%[0x4013a240424808e200e81005441f52,
          0x694e0145c6a1b5920a0297302344402c70008148c8067066c012b01021d80e00],
        freelyPackedNat%[0x138018905094f8002584066ceb82,
          0x3d0e0444d8a194e00a22fb003ac9700473246043da2cd14a520266e001180cc8],
        freelyPackedNat%[0x58200218d28814e2100014015a9c90,
          0x405240050e2204f20222be340449600a73292268222e2507d281906040810648],
        freelyPackedNat%[0x4011a2980288080810249405124412,
          0x55184040368281024208161c3585307c238481035036a622801002d100010200],
        freelyPackedNat%[0x100202c002188422502d94027c9540,
          0x251001459c82200200062a200049202860290349aa92d40ad201c6a141108040],
        freelyPackedNat%[0x48090200028094a810441007424882,
          0x20c854010286e5004a060b38788042667204002b502061411480000161040040],
        freelyPackedNat%[0x30008000c8001200a90406266650,
          0x0d0000406c000140120008080000000020000021000060001000000041000000],
        freelyPackedNat%[0x22005018800000080000000000,
          0x0000000400000020000040004800201800004000020000040000000000800000]]⟩,
    ⟨[freelyPackedNat%[0x80300a0000044114001002002482,
          0x53a0102004848020480404001401ce20606501009302032120000802010802c0],
        freelyPackedNat%[0x1180000240006441240010220000e0,
          0x4020003000000000000000000000011009020200030621000000000001804100],
        freelyPackedNat%[0x8000020000008104000002000000,
          0x0020000005000010000008000001880000040000030220002000000200002000],
        freelyPackedNat%[0x30000000040000000000000800,
          0x0300000000000000000002000001840000640000000200000000000000000000],
        freelyPackedNat%[0x2000000,
          0x0000000001000000000000000001c00000000000000000000000080200000000],
        freelyPackedNat%[0x40000000003000800,
          0x0000000006000000000000000000080000000000010000000000000000000000]],
      [freelyPackedNat%[0x3080401001800000008c00100100,
          0x201a0444282000c2002800202208000a008000292018800e808100a080410408],
        freelyPackedNat%[0x80883048910000000420018000008,
          0x0000040100004100b0100042080010000018a000004004000004541020000002],
        freelyPackedNat%[0x400000040000000000000,
          0x0000400000000000000080000000004000000000000000000000000000000000]]⟩,
    ⟨[freelyPackedNat%[0xc000019020000180000000010,
          0x0004000200000000000000010000000000000000000000000000000140000000],
        freelyPackedNat%[0x8000000020000000400000400,
          0x0004000000000000000000000000000000000000000000000000000080000000],
        freelyPackedNat%[0x800000000,
          0x0000010400000000000000000000000000000000000000000000000000000000]],
      [freelyPackedNat%[0x7f7fc3fdffe6f9fefbe7e3fcfff36f,
          0xfcdbfed9f8fffffffffffdfefffe33ffff9bfffffcfdfeffdffff7fc3fffdfff]]⟩⟩
private def candidate21GroupedFastMask159MultipleValues : BitPlane.Words :=
  [freelyPackedNat%[0x78f8cfcd23e01fcee7e07febd63761,
      0xebcfcfd819fa6fb7f319eefde33df1fd8e7f6fcc67eefee6a797af5dffe6a797],
    freelyPackedNat%[0x1f9f3ff3fcffe7f5fe7f9fff6fcffe,
      0x7f3ff9ffe76fd5cbbff6936ffed3cedffdec96ffdb937ddffd6a78b7fddffd6b],
    freelyPackedNat%[0x629bd503774a82fe8475f522277288,
      0x7dda015d7b314966952aa5395aab69969aa933ab555ad44a6ca6e2f2aab5b359],
    freelyPackedNat%[0x54cd66555a92d753aad95993c25c32,
      0xd184a5a9ac12547e563c3aef9d2c4c58e8da310c5a9f925cabc8b52cc8e93890],
    freelyPackedNat%[0x51dce2cc392849351854d48d8e3a69,
      0xb04a6b636260f8adbe136b875a452b17e429695711b43203fac273165ba2ead3],
    freelyPackedNat%[0x4a40fb0c534d5a3f1bd9b6b6774bee,
      0x662bd19d833b210d67cc23ba61844f7b0b2d3a9822b7d8acce0ebaae910cee1e],
    freelyPackedNat%[0x740983a47e8f886848e1470755a432,
      0xd89b53f1d28231bf78f1d20261c473fc7436a01c3bb9ebc173152234e43e8cfa],
    freelyPackedNat%[0x2924a9afe524a52dddaab2426da277,
      0xa5590894d62bbb1e655ad7d8ca9f285559756276ae95d38a73a738b856b4df5c],
    freelyPackedNat%[0x54522706ed63ab7ef1595e9a8886b2,
      0xa768525c78ccc2c85020a315c4912a714178733e3d1ebc8f93f93f3fc9bb1fa0],
    freelyPackedNat%[0x5830a36792ace4f61f264e0f634db,
      0x458d9d6164f0fd2faa3b4be887e983985fc23c96d257200bfc403bc0913bf040],
    freelyPackedNat%[0x67e7d638f66671707e7782fd0742f4,
      0x780be0fc84ff012fd5804bf7b088abf681427f40125f9f7010413ffe4f401040],
    freelyPackedNat%[0x7807f1c0ff80037f806ff10007f910,
      0x7ff001fbfb00012fffffb4018089abeffebd8000125fffffefbec001c1001040],
    freelyPackedNat%[0x203d5ff8854827fff940a02077de7,
      0x8202017afbfffff02a444808c80103f6debdbf56ffe820841041040091840000],
    freelyPackedNat%[0x7df80c00884d817ffff3f9fdf80410,
      0x020600f9fffffedfd5bbb7f7b7775410000000001248608410410401b0841040],
    freelyPackedNat%[0x20426000009027ffffbfdfdff79e7,
      0xfffbfe85040001202a444808c889a819214240a9000040000000000121000000],
    freelyPackedNat%[0x7dfbddff77bb7e8000080400000410,
      0x02060183040001202a4448084888a809214240a9124820841041040090841040],
    freelyPackedNat%[0x2042600884d8300000c0602008618,
      0x0004010200000000000000008001001000000000000040000000000121000000],
    freelyPackedNat%[0x8000010000000100800000000,
      0x00000004000000000000000100000000000000000000000000000001c0000000]]
private def candidate21GroupedFastMask159MultipleEdges : ℕ :=
  freelyPackedNat%[0x1021700442ec180000e070100430c,
    0x010300c38200009015222404e444d40c90a120548924304208208200f8c20820]
private def candidate21GroupedFastMask159MultipleStep : List Bool :=
  [false, false, true, false, true, false, false, true, true, false, true, true, false,
    true, false, true]

private def candidate21GroupedFastMask159MultipleStartPacked : Array ℕ :=
  #[freelyPackedNat%[0x38000,
      0x0000001a000002c14000480010000381400000200c0000010000200000000000],
    freelyPackedNat%[0x11800440,
      0x00008436000000034000c8000000000002c000a85000000004c2200000401e00],
    665606844079699725275820771355279377103483841410190953677203610906687457280,
    freelyPackedNat%[0x1007e0,
      0x0000f87a00000000000000ec74001c80070001b8d400001a0cc0000190006200],
    1116651442851832362041721579950883709752805421655785546939014133494699557376,
    freelyPackedNat%[0xae0,
      0x00000000002a800000000150000029000000000000a200001400000000000000],
    freelyPackedNat%[0x190c40,
      0x00018400000000000000000000000017c000000000bc002e96c00002d000b000],
    22008706625769125886230895513920786512515531764567151016771846144,
    freelyPackedNat%[0x3a000000,
      0x000000e60000000e400380000000001bc0000368000000000000000001b00000],
    3568148941448005725218337640446619925564622840104654785194866164931291648,
    freelyPackedNat%[0x224000,
      0x0000000000000000000440010e00000010c00000000000428000000000010400],
    freelyPackedNat%[0x4c258000,
      0x04a8000000000012800000000000490000000002451c00462280000000000000],
    freelyPackedNat%[0x1440,
      0x0000000000002853a00002700000000000000000000000002680000000013200],
    freelyPackedNat%[0x1520,
      0x0002a00000000000000000000000538014c00000014a00000000000520000000],
    freelyPackedNat%[0x1680,
      0x059ac40000580000000000015e00000000000568000000002b00000550000000],
    freelyPackedNat%[0x5f000000,
      0x0000017800000000000002e97000002dc0000000000000000000000002d40000],
    freelyPackedNat%[0x62000000,
      0x00000000000030c0000000000000000000000610018200000018000000017e00],
    freelyPackedNat%[0x33c000,
      0x0000019c0066b300000658000000000019400000000000648018e00003180000],
    2996572621864139988531830832083694966911909071199893264852006911927866359808,
    3101506773320743554797430591856333710818378024382646467350695248739717720576,
    6128750755950020643243355173149399119956276824679424455173697384629665792,
    91997203033829796574568825457354609856856723395446164881932288,
    freelyPackedNat%[0x75000000,
      0x000000000074800000000000000000000000000000000000000000000001cc00],
    95211079122345173825881330630862219568784866491737277256957952,
    188313052061600422915113393382604066844773672943727467823104,
    3491289800002087435257332177684907415654817516483962443081188162088017716736,
    1476059563796503708990789434241695743971831993860096, 614134316364231620750866944,
    52656145834278593348970120658291515590894992247461128541577412608,
    freelyPackedNat%[0x20a0,
      0x0000000000000000000000000000004080000000000000004040000000000000],
    107470258811555361357632550714738782288318759628899338852237312,
    805158790025242388473598283741823493664489667345514496,
    14720130880264249327888190237512718347806217574397838198117343828639744,
    freelyPackedNat%[0x44c000,
      0x0000000000000000000000000000000000000000000000000000000000022400],
    freelyPackedNat%[0x46a300,
      0x00000000000000000000000000008b8022c000045400008a0000000000000000],
    freelyPackedNat%[0x23e0,
      0x0000000000000023c00000023a00000000000000000000004723600000000000],
    15744608853615973640085536810819464313404093039104966426990913016299520,
    8144060689212865269173011917486890033892494931799289684813798638780153856,
    16283807786958986435982313925029158844014303264741095727476799111692288,
    freelyPackedNat%[0x97800000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0x4d0000,
      0x0000000000004cc0000000026400000026200000000000980000000000000000],
    243237692246233879598688181580634265999557183020684665683968,
    4424185050205199702444029143101760236675222288460298554829817285224540667904,
    8751414367730434882469117771436854534996615634340603533682925856790574080,
    3642336111785609616461514670856386492203882512384,
    freelyPackedNat%[0xa2000000,
      0x0000000000a18000000000000000000028400000000000000000000000000000],
    130965450607107707456697558468117078355715943180151447244242944,
    55661422323493352177858637045231255552,
    4763419686642524152557575762201601558234194251213236101497600116233835905024,
    1987642226770027968757429796227423365264984162435072, 831740963894864872287676928,
    71373760173807312078486858718891273103385347659926659563492737024,
    freelyPackedNat%[0x2bc0,
      0x0000000000000000000000000000005740000000000000005700000000000000],
    4019129502659983025060133289969790653768417673216,
    1074542771818074414356958957091753035765916369399316480,
    19572921280351364490928252953176251869061013747118637643560459719147520, 186368,
    freelyPackedNat%[0x5c0000,
      0x000002de00000000000000000000b70000000000000000b68000000000000000],
    freelyPackedNat%[0x2e80,
      0x000000000000002e600000000000000000000000000000005c80000000000000],
    0, 237050662242678898079933562617856]
private def candidate21GroupedFastMask159MultipleStart (r : Fin 1932) : ℕ :=
  ((candidate21GroupedFastMask159MultipleStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask159MultipleNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask159Coeffs
            candidate21GroupedFastMask159MultiplePoints).check
        ⟨candidate21GroupedFastMask159MultipleValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask159MultipleSteps :
    BitPlane.stepCheck candidate21GroupedFastMask159MultipleValues
        candidate21GroupedFastMask159MultipleEdges
        candidate21GroupedFastMask159MultipleStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask159MultipleActivePart0 : List ℕ :=
  [1, 5, 7, 10, 11, 14, 15, 17, 19, 21, 22, 25, 30, 33, 34, 37, 38, 42, 43, 45, 51, 53,
    57, 58, 61, 63, 65, 66, 67, 74, 79, 83, 85, 86, 89, 90, 91, 97, 99, 102, 103, 106,
    107, 109, 111, 113, 114, 121, 122, 125, 126, 129, 130, 134, 135, 137, 142, 143, 145,
    149, 153, 155, 166, 169]
private def candidate21GroupedFastMask159MultipleActivePart1 : List ℕ :=
  [175, 178, 183, 189, 193, 195, 198, 199, 201, 206, 218, 221, 222, 229, 235, 241, 245,
    247, 258, 267, 270, 275, 277, 281, 287, 289, 290, 291, 293, 297, 298, 310, 313, 314,
    321, 327, 333, 337, 339, 350, 358, 359, 361, 362, 367, 373, 379, 382, 383, 385, 390,
    402, 405, 406, 413, 419, 425, 429, 431, 442, 445, 451, 454, 459]
private def candidate21GroupedFastMask159MultipleActivePart2 : List ℕ :=
  [465, 471, 474, 475, 477, 482, 494, 497, 498, 505, 511, 513, 517, 521, 523, 534, 543,
    546, 549, 551, 557, 563, 566, 567, 569, 574, 586, 589, 590, 597, 603, 609, 613, 615,
    625, 634, 635, 643, 658, 666, 678, 681, 689, 694, 705, 727, 735, 741, 750, 758, 773,
    781, 789, 801, 810, 814, 819, 827, 841, 842, 849, 850, 865, 873]
private def candidate21GroupedFastMask159MultipleActivePart3 : List ℕ :=
  [911, 919, 934, 942, 957, 965, 970, 981, 982, 1003, 1011, 1026, 1034, 1049, 1057, 1086,
    1095, 1098, 1101, 1103, 1117, 1118, 1125, 1126, 1137, 1141, 1149, 1161, 1177, 1187,
    1195, 1210, 1218, 1230, 1233, 1241, 1279, 1287, 1293, 1297, 1302, 1310, 1325, 1333,
    1353, 1366, 1371, 1377, 1379, 1394, 1402, 1417, 1425, 1453, 1463, 1471, 1486, 1494,
    1506, 1509, 1517, 1555, 1563, 1578]
private def candidate21GroupedFastMask159MultipleActivePart4 : List ℕ :=
  [1586, 1601, 1602, 1609, 1642, 1647, 1655, 1670, 1678, 1693, 1701, 1713, 1738, 1739,
    1747, 1762, 1770, 1785, 1793, 1831, 1839, 1849, 1854, 1862, 1877, 1885, 1923, 1931]
private def candidate21GroupedFastMask159MultipleActive : List ℕ :=
  candidate21GroupedFastMask159MultipleActivePart0 ++
          candidate21GroupedFastMask159MultipleActivePart1 ++
        candidate21GroupedFastMask159MultipleActivePart2 ++
      candidate21GroupedFastMask159MultipleActivePart3 ++
    candidate21GroupedFastMask159MultipleActivePart4
private def candidate21GroupedFastMask159MultipleActiveMask : ℕ :=
  freelyPackedNat%[0x80800000000202000404200808000000002,
    0x0200040400080c00000200202000404000808400000002060004040008080000,
    0x000020240040400080802000000202000404000a084002000020200040422080,
    0x80000000020240040400080802000200202200606000a4804000000202000404,
    0x0008080000600420200040400080800000000202000606000808440200202020,
    0x004040208080000200420240040400080c0200a20820640042c820a480400a22,
    0x820640042c8208482400a20820640042c82086c0400a20820640062e82284804,
    0x00a20820640042ca208482400a22c2c66606acca0e68840ea6282c66426acca2]
private def candidate21GroupedFastMask159MultipleR (r : Fin 1932) :=
  BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask159Multiple.cost r) r.val
    (candidate21GroupedFastMask159MultipleStart r)
    candidate21GroupedFastMask159MultipleEdges candidate21GroupedFastMask159MultipleValues
private def candidate21GroupedFastMask159MultipleActiveTest (i : ℕ) : Bool :=
  if h : i < 1932 then candidate21GroupedFastMask159MultipleR ⟨i, h⟩ else true
private theorem candidate21GroupedFastMask159MultipleActivePart0Valid :
    candidate21GroupedFastMask159MultipleActivePart0.all
        candidate21GroupedFastMask159MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask159MultipleActivePart1Valid :
    candidate21GroupedFastMask159MultipleActivePart1.all
        candidate21GroupedFastMask159MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask159MultipleActivePart2Valid :
    candidate21GroupedFastMask159MultipleActivePart2.all
        candidate21GroupedFastMask159MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask159MultipleActivePart3Valid :
    candidate21GroupedFastMask159MultipleActivePart3.all
        candidate21GroupedFastMask159MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask159MultipleActivePart4Valid :
    candidate21GroupedFastMask159MultipleActivePart4.all
        candidate21GroupedFastMask159MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask159MultipleActiveValid :
    candidate21GroupedFastMask159MultipleActive.all
        candidate21GroupedFastMask159MultipleActiveTest =
      true :=
  by
  simp only [candidate21GroupedFastMask159MultipleActive, List.all_append,
    candidate21GroupedFastMask159MultipleActivePart0Valid,
    candidate21GroupedFastMask159MultipleActivePart1Valid,
    candidate21GroupedFastMask159MultipleActivePart2Valid,
    candidate21GroupedFastMask159MultipleActivePart3Valid,
    candidate21GroupedFastMask159MultipleActivePart4Valid, Bool.true_and]
private theorem candidate21GroupedFastMask159MultipleRanges (r : Fin 1932)
    (hg : candidate21GroupedFastMask159Multiple.guard r = true) :
    BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask159Multiple.cost r) r.val
        (candidate21GroupedFastMask159MultipleStart r)
        candidate21GroupedFastMask159MultipleEdges
        candidate21GroupedFastMask159MultipleValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask159MultipleShiftCost
      candidate21GroupedFastMask159MultipleMasks
      candidate21GroupedFastMask159MultipleCover
      candidate21GroupedFastMask159MultipleActive
      candidate21GroupedFastMask159MultipleActiveMask (by decide +kernel)
      (by decide +kernel) candidate21GroupedFastMask159MultipleR _
      candidate21GroupedFastMask159MultipleActiveValid r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask159Multiple.cost v = 0 ∨
      candidate21GroupedFastMask159Multiple.cost v < v.val at hv
  simp only [candidate21GroupedFastMask159MultipleR, BitPlane.rangeCheck, ite_eq_left hv]

theorem candidate21GroupedFastMask159_universal :
    Universal candidate21GroupedFastMask159Matrix.toQuadraticForm' := by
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
    have hRep := candidate21GroupedFastMask159Multiple.represents_of_bitplane_initials
        candidate21GroupedFastMask159Coeffs (by decide +kernel)
        candidate21GroupedFastMask159MultiplePoints candidate21GroupedFastMask159MultipleValues
        candidate21GroupedFastMask159MultipleEdges candidate21GroupedFastMask159MultipleStep
        candidate21GroupedFastMask159MultipleStart candidate21GroupedFastMask159MultipleNumbers
        candidate21GroupedFastMask159MultipleSteps (by decide +kernel)
        candidate21GroupedFastMask159MultipleRanges (n := k) hk (by trivial) (by
          apply decide_eq_true
          change (k % 1932) % 4 ≠ 0 ∧ (k % 1932) % 23 ≠ 0
          simpa only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 1932),
            Nat.mod_mod_of_dvd k (by decide : 23 ∣ 1932)] using And.intro hk4 hk23)
    simpa only [heq] using hRep
  · have hRep := candidate21GroupedFastMask159Unit.represents_of_bitplane_initials
        candidate21GroupedFastMask159Coeffs (by decide +kernel)
        candidate21GroupedFastMask159UnitPoints candidate21GroupedFastMask159UnitValues
        candidate21GroupedFastMask159UnitEdges candidate21GroupedFastMask159UnitStep
        candidate21GroupedFastMask159UnitStart candidate21GroupedFastMask159UnitNumbers
        candidate21GroupedFastMask159UnitSteps (by decide +kernel)
        candidate21GroupedFastMask159UnitRanges (n := n) hn (p) (by
          apply decide_eq_true
          change (n % 84) % 4 ≠ 0
          simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 84)] using hn4)
    simpa only [one_mul] using hRep

theorem candidate21GroupedFastMask159_target_universal :
    Universal (candidate21FullUpgradeQuadTarget 159).toQuadraticForm' :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := candidate21FullUpgradeQuadTarget 159) (B :=
      candidate21GroupedFastMask159Matrix) (by decide +kernel)
  rw [he]
  exact candidate21GroupedFastMask159_universal

/-- The integral matrix for the candidate 21 grouped fast mask 154 computation. -/
def candidate21GroupedFastMask154Matrix : ShiftQuaternary :=
  ![![1, 0, -2, -8], ![0, 2, -3, -1], ![0, 0, 5, 7], ![0, 0, 0, 23]]

/-- The packed integer data used for candidate 21 grouped fast mask 154 embedding. -/
def candidate21GroupedFastMask154Embedding : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 99], ![0, 1, 1, 11], ![0, 0, 1, 7], ![0, 0, 0, 23]]

theorem candidate21GroupedFastMask154Embedding_checked :
    matrixSubformCheck candidate21GroupedFastMask154Matrix
        (scaledTernaryPlusMatrix oneTwoThreeCrossTwentyThreeMatrix 1 3496)
        candidate21GroupedFastMask154Embedding =
      true :=
  by decide +kernel

/-- The packed integer data used for candidate 21 grouped fast mask 154 local. -/
abbrev candidate21GroupedFastMask154Local :=
  detFortySixShiftWord7

/-- The packed integer data used for candidate 21 grouped fast mask 154 unit guard. -/
def candidate21GroupedFastMask154UnitGuard (r : Fin 84) : Bool :=
  decide (r.val % 4 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 154 unit masks. -/
def candidate21GroupedFastMask154UnitMasks : List ShiftMaskRow :=
  [⟨0, 0xeea6eeeeaeeeeee6ee6ea⟩, ⟨1, 0x4800004000000800804⟩]
private def candidate21GroupedFastMask154UnitShiftCost (w : ℕ) :=
  3496 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 154 unit. -/
def candidate21GroupedFastMask154UnitRows (r : Fin 84) :=
  ShiftMaskRow.select candidate21GroupedFastMask154UnitMasks r.val
private theorem candidate21GroupedFastMask154UnitCover :
    detFortySixShiftWord7FastUnitRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask154UnitMasks =
      detFortySixShiftWord7FastUnitRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask154UnitGood (r : Fin 84)
    (hr : candidate21GroupedFastMask154UnitGuard r = true) :
    candidate21GroupedFastMask154Local.localGood
        ((r.val : ℤ) - (3496 : ℤ) * (candidate21GroupedFastMask154UnitRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 84) (by decide) detFortySixShiftWord7.localGood
      (detFortySixShiftWord7.localGood_mod (P := 84) (by decide) (by decide))
      detFortySixShiftWord7FastUnitValues candidate21GroupedFastMask154UnitShiftCost
      candidate21GroupedFastMask154UnitMasks candidate21GroupedFastMask154UnitCover
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask154UnitShiftCost,
    candidate21GroupedFastMask154UnitRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 154 unit. -/
def candidate21GroupedFastMask154Unit :
    NaturalShiftCase candidate21GroupedFastMask154Matrix oneTwoThreeCrossTwentyThreeMatrix
      1 3496 84
    where
  period_pos := by decide
  change := candidate21GroupedFastMask154Embedding
  change_checked := candidate21GroupedFastMask154Embedding_checked
  rows := candidate21GroupedFastMask154UnitRows
  guard := candidate21GroupedFastMask154UnitGuard
  allowed := fun k ↦ k % 23 ≠ 0
  good := candidate21GroupedFastMask154Local.localGood
  good_mod :=
    candidate21GroupedFastMask154Local.localGood_mod (P := 84) (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [one_mul, oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask154Local.represents_unit_of_multiple_shift (c := 3496)
        (w := w) (by decide) h hg
  rows_checked := candidate21GroupedFastMask154UnitGood

/-- The packed integer data used for candidate 21 grouped fast mask 154 multiple guard. -/
def candidate21GroupedFastMask154MultipleGuard (r : Fin 1932) : Bool :=
  decide (r.val % 4 ≠ 0 ∧ r.val % 23 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 154 multiple masks. -/
def candidate21GroupedFastMask154MultipleMasks : List ShiftMaskRow :=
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
      freelyPackedNat%[0xa400004a020280040408280a400004e0202,
        0xa4040028080a400000a022084000428080a404004a000280040408080a400004,
        0xc0202a4040428080a600204a022284040428080a004004a020284040468280a4,
        0x00004a020284044028080a400204a0202840004280808000004a020280040448,
        0x080a400004e0242a4044428080a400004a0222840404280808404004a0202840,
        0x40428080a400004a024284040428080a400200a020084040428080a000004a00,
        0x0284040468080a4000048020284044428080a600000a02008404042808084000,
        0x04a000284040428280a4000048024284040028080a600004a020284000428080]⟩,
    ⟨2,
      freelyPackedNat%[0x800000208042400084820008040202080,
        0x4040048482000c04020208042400084820008000202080424000808000080402,
        0x02080420000848200080402020800240008482000a0402020804240008082000,
        0x8040202080404000848200080402020804240008682000a00020208042400084,
        0x8200080402020804240008482000804020408042400086820008040002080424,
        0x000808200080402020804240008482000c0402040824240008482000a0400020,
        0x80424000848000080402020804200008482000c0402020820240008682000804,
        0x0202080424000848000080402020804000048482000804020408002400084820]⟩,
    ⟨3,
      freelyPackedNat%[0x20000004000020000000000000000,
        0x0200000000000000040000000000000000000000000000040000240400000000,
        0x2000000000000000000004000000400000000020400000000000000000400000,
        0x0000000000020000000000000000000000000000000024000000000004000020,
        0x0000000000000000000000000000000400000000000000000200000200000000,
        0x0000400000000000000000020000000000000400000000000000000400002000,
        0x0000000000000000000020000000000000000000004000004000000000020000,
        0x0000000000000000400000000200000202000000000000000000040000000002]⟩,
    ⟨4,
      freelyPackedNat%[0x40080080000000200200400400800800000,
        0x0020020040040080080000000242000400400800800000002002004004008008,
        0x0000000200200004000800800000002002004004008008000000020020040040,
        0x0800800000002002004040008008000000020200040040080080000000200200,
        0x4004008008000000022020040040080080000000000200400400800800000002,
        0x0020040040080080000000200200404000800800000000002004004008008002,
        0x0000200200440400800800000002002000004008008000000020020040040080,
        0x0800200002002004004008008000000020020000040080080000000042000400]⟩,
    ⟨5,
      freelyPackedNat%[0x40000000000000000000000000,
        0x0000000000000000000000000000200000000000000400000000000000002000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000004000000000000000020000000000000040000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000400000000000000000000000000000000,
        0x0000000000000000200000000000000000000000000000000000000000000000,
        0x0000000000000000000002000000000000000000000000000000000000000000]⟩,
    ⟨6,
      freelyPackedNat%[0x400000200000000000000000000200000000000000000000,
        0x0000000400000400000000000000000000000000000000000000000000000000,
        0x0000000000000004000000000000000000004000000000000000000000000000,
        0x0000000000000000000000000000000000200000200000000000000000000000,
        0x0000000000000000000000000000000000000002000002000000000000000000,
        0x0000000000000000000000000004000004000000000000000000000000200000,
        0x0000000000000000000000000000000040000040000000000200000200000000]⟩,
    ⟨7,
      freelyPackedNat%[
        0x4000000000000000000000000000000,
        0x0000000000000000000000000000000000000040000000000000000000000000,
        0x0000000000000000400000000000000000000000000000000000000000000000,
        3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000020000000000000000000000000000000000000000000000000000,
        0x0000000000000000200000000000000000000000000000000000000000200000
  ]⟩,
    ⟨8,
      freelyPackedNat%[
        0x200000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000004000000000000000,
        4 × 0x0000000000000000000000000000000000000000000000000000000000000000
  ]⟩]
private def candidate21GroupedFastMask154MultipleShiftCost (w : ℕ) :=
  152 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 154 multiple. -/
def candidate21GroupedFastMask154MultipleRows (r : Fin 1932) :=
  ShiftMaskRow.select candidate21GroupedFastMask154MultipleMasks r.val
private theorem candidate21GroupedFastMask154MultipleCover :
    detFortySixShiftWord7FastMultipleRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask154MultipleMasks =
      detFortySixShiftWord7FastMultipleRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask154MultipleGood (r : Fin 1932)
    (hr : candidate21GroupedFastMask154MultipleGuard r = true) :
    candidate21GroupedFastMask154Local.quotientGood
        ((r.val : ℤ) -
          (152 : ℤ) * (candidate21GroupedFastMask154MultipleRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 1932) (by decide) detFortySixShiftWord7.quotientGood
      (detFortySixShiftWord7.quotientGood_mod (P := 1932) (by decide) (by decide)
        (by decide))
      detFortySixShiftWord7FastMultipleValues
      candidate21GroupedFastMask154MultipleShiftCost
      candidate21GroupedFastMask154MultipleMasks
      candidate21GroupedFastMask154MultipleCover (by decide +kernel) r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask154MultipleShiftCost,
    candidate21GroupedFastMask154MultipleRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 154 multiple. -/
def candidate21GroupedFastMask154Multiple :
    NaturalShiftCase candidate21GroupedFastMask154Matrix oneTwoThreeCrossTwentyThreeMatrix
      23 152 1932
    where
  period_pos := by decide
  change := candidate21GroupedFastMask154Embedding
  change_checked := candidate21GroupedFastMask154Embedding_checked
  rows := candidate21GroupedFastMask154MultipleRows
  guard := candidate21GroupedFastMask154MultipleGuard
  allowed := fun _ ↦ True
  good := candidate21GroupedFastMask154Local.quotientGood
  good_mod :=
    candidate21GroupedFastMask154Local.quotientGood_mod (P := 1932) (by decide)
      (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask154Local.represents_quotient hg
  rows_checked := candidate21GroupedFastMask154MultipleGood

private def candidate21GroupedFastMask154Coeffs : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 23, 0, -2, -8, -3, -1, 7⟩

private def candidate21GroupedFastMask154UnitPoints : BitPlane.Vector :=
  ⟨⟨[288012601615976349451026836296937462400460927184544869776013296645974787276,
        784612856300183030607538317388791818398165288993641751839066520222849067630,
        578685955741408075062015809746438539173574903794731786770754172796065660494,
        1501559466877137383458441006992678029905993642358538339733690521398937050572,
        1539649153663687006501665109177375931263401215097828009207633387711189241120,
        1106187057924223673913232019099178711631788983190993189602939989234744360960],
      []⟩,
    ⟨[1038906512623238143440458389394087953172136723401327805033786575294403313664,
        1098980313714956158796601346296457502304313169064611331706952624427582227468,
        929361674037185624347045143600103017689023476102199713263281134903509910536,
        904626162239188211130103656384095595354915670969463437629788906256524509184,
        56540400150349929507720123505157824352074393567412203448379851575619092480,
        21202164777752396105942671653703413814541406952864294976243223321632571392],
      [482332280093785296128530511565915368394597436278530702342511163461474581299,
        681801092851056238286122230465381426254737340156457651077345117759393004448,
        228032192412725259551892910686888981020965975052527496003070346077339249074,
        30778406184503699721660857970977589411152157835174504934841684998208110800,
        30916601972664183725600491866387035806707388916354166789111307896978715136,
        679352696407469555254757053895260641921882377307684883064655785266205687808]⟩,
    ⟨[1214310490023365566609086142863960144808089852045075374061081667470363597964,
        226599861494447041383058565873779369549769727387637521022177479974604773508,
        120589287619091849682110937682314735627188821607775594948159618876948398080,
        220855883097298041197918033599414138090108301848783234897279398891749376,
        26959946667150639794667015087019630835896421251753935872681620537344],
      [200867255532373784442745261542645325315275378726448731783232,
        2923003274661805836407369665432566039311865085952]⟩,
    ⟨[], [200867255535296787717407067379052714323521058599827929038912]⟩⟩
private def candidate21GroupedFastMask154UnitValues : BitPlane.Words :=
  [822752278660228876658327965202206839408808430207405472838844416,
    1809251394333065553493296640760748560207343510400633813116524750123642650623,
    603083798111021851164432338301722572277806659604578571810749321417075632810,
    1085550836599839332095977909627565304765162575865677666748301046945569098956,
    532132763038991735919441104454680955869084032638895398912638289339928435290,
    1034863638003606628482838638417461097631409864871605833576101327734802518892,
    1292318480728638551724640271466928821128276484538707298627099763182355723994,
    258468428759191279417774053944715556545090285197699413393025711516406963052,
    1407195528925626235797157273487965653941668318692340215980811629321051905136,
    55669273671001853318609420355635172271981041134945737341193900338500345728,
    1752726088383654550225898083237646030763057791410494634949964746743055638528,
    1809237590841194718367281013026412636015438903182919955250809278746215841792]
private def candidate21GroupedFastMask154UnitEdges : ℕ :=
  904625697166121400607317831797625959409923591637285655568148718975226740735
private def candidate21GroupedFastMask154UnitStep : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate21GroupedFastMask154UnitStartPacked : Array ℕ :=
  #[2059674006923754625633618404503013913196081873101202128896,
    2809893895014858515833500502353693549753532416, 252665508405133295885484032]
private def candidate21GroupedFastMask154UnitStart (r : Fin 84) : ℕ :=
  ((candidate21GroupedFastMask154UnitStartPacked.getD (r.val / 32) 0) >>>
      (8 * (r.val % 32))) %
    256

private theorem candidate21GroupedFastMask154UnitNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask154Coeffs
            candidate21GroupedFastMask154UnitPoints).check
        ⟨candidate21GroupedFastMask154UnitValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask154UnitSteps :
    BitPlane.stepCheck candidate21GroupedFastMask154UnitValues
        candidate21GroupedFastMask154UnitEdges candidate21GroupedFastMask154UnitStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask154UnitActive : List ℕ :=
  [2, 11, 23, 50, 71, 74]
private def candidate21GroupedFastMask154UnitActiveMask : ℕ :=
  0x4800004000000800804
private def candidate21GroupedFastMask154UnitR (r : Fin 84) :=
  BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask154Unit.cost r) r.val
    (candidate21GroupedFastMask154UnitStart r) candidate21GroupedFastMask154UnitEdges
    candidate21GroupedFastMask154UnitValues
private theorem candidate21GroupedFastMask154UnitRanges (r : Fin 84)
    (hg : candidate21GroupedFastMask154Unit.guard r = true) :
    BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask154Unit.cost r) r.val
        (candidate21GroupedFastMask154UnitStart r) candidate21GroupedFastMask154UnitEdges
        candidate21GroupedFastMask154UnitValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask154UnitShiftCost
      candidate21GroupedFastMask154UnitMasks candidate21GroupedFastMask154UnitCover
      candidate21GroupedFastMask154UnitActive candidate21GroupedFastMask154UnitActiveMask
      (by decide +kernel) (by decide +kernel) candidate21GroupedFastMask154UnitR _
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask154Unit.cost v = 0 ∨
      candidate21GroupedFastMask154Unit.cost v < v.val at hv
  simp only [candidate21GroupedFastMask154UnitR, BitPlane.rangeCheck, ite_eq_left hv]

private def candidate21GroupedFastMask154MultiplePoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x1861fd6dfd37f9b0071e1e00c6fcc73c6,
          0xc801d27c947fc18e6743a50b5d05ad84e93804c9577489adc34bed868149cb30],
        freelyPackedNat%[0x8a4fde9da5a201ca58fa03378ee1e0e,
          0xff7457900e087517b771f77bee3ca1ea8813c68ae75b4f2882f34565d500fab4],
        freelyPackedNat%[0x604c5606ce358d0c8d1812cafbeff5eb0,
          0x00f16cc6c061260d5551a845e676004be65c78213f5eb02f7cb6aae7f75f5b14],
        freelyPackedNat%[0xf03fc55a99c21ae7cb9c1009904280c4c,
          0xb07ca860989ea8e188538f5482a5a9d779e02f8fdcf8a127471210645ab6c960],
        freelyPackedNat%[0x3037c6ea77f1c33cb2381abf1dc53e283,
          0x72bd73a1e001a2cf89731f9c54da7a8099621b6d7365566ac0168467fcdcb000],
        freelyPackedNat%[0x6c32e51d739fb7877f52fce540f0000d6,
          0x0abdd99e3cee5d7858c420e251400c009d423ab91387f7419fc87b1980352000],
        freelyPackedNat%[0xb3c91c80c606402b8014084320a1002c3,
          0x3abdd98dedfeffb6e9fc9f3faf3dd3ff42bdc102c00000142021048100002010],
        freelyPackedNat%[0xc7f2df1f75f99fc47debee99ef5e7fd2a,
          0x45000608080000005702404a091200800224414244a400142021048180311010],
        freelyPackedNat%[0x20000021801c203300001002002000004,
          0x8000001010000000040000001000000010000000200000200040000000002000]],
      [freelyPackedNat%[0x100000000000,
          0x0000000000000000000000000000000000000000000000000000000000000008],
        freelyPackedNat%[0x100000000000,
          0x0000000000000000000000000000000000000000000000000000000000000002],
        0, 3533694129556768659166595001485837031654967793751237916243212402585239552]⟩,
    ⟨[freelyPackedNat%[0x800008a010124084c0100222488000200,
          0xc00c8004140280840e002031002100002a000cc09004000082300c84800c8960],
        freelyPackedNat%[0x2808b450412400026006e4a810800,
          0x9200a000180284200088200005210000400000000004400023041c8218008020],
        freelyPackedNat%[0x80a0008834004180421040202c1800200,
          0xf2008206000204840e080021053104000840088090000000a110108088040800],
        freelyPackedNat%[0xc0008a90428120c0100024080800800,
          0x8204a086180080000488200005310220a2400800000040010104908604040048],
        freelyPackedNat%[0x9e000a810124020c2010a02ac1800a00,
          0x000c2004100000200808202000030420a040044090040000a034b00000000800],
        freelyPackedNat%[0x12020a0a01a40a082020224a00000200,
          0x02008000040080840000200100320400280004c0000000002020008000000000],
        freelyPackedNat%[0x20828050400002110824209000200,
          0x3000200210000000020000000002000002000040000400000000000080000000],
        freelyPackedNat%[0x80120000002000080000000003800000,
          0xc000020000000020020800200000002088000000100000000000000000040800]],
      [freelyPackedNat%[0x6208454001053e0b348080d103030111e,
          0x05035d5820d1204b9137044a00c038890034120241fa9214008a422802030284],
        freelyPackedNat%[0x321095450925124b252401d90345e05a7,
          0x0c425d29e3b12849a17504ca0ac428d6140753126a2bae7e1841407862a20000],
        freelyPackedNat%[0x608814148a13c512084014103054e062,
          0x04f34958c0e05351b12514405280d1d3012612244c52bb46584a407901223284],
        freelyPackedNat%[0x3612d7010aa5340204cc90480002491a8,
          0x00d35901807952428053c4883280b81814103037083a00a24441424000634292],
        freelyPackedNat%[0x461447000b043e5a1800851913040e0a5,
          0x0563086942f55150b1030ac85acce18e00a9132a6613a122588b000123013400],
        freelyPackedNat%[0x21291004a041008044c11511243c1186,
          0x00800019c011224a312390c8e0c02800150220160cc808ac0041000100203010],
        freelyPackedNat%[0x5400061440200c4800a41100100080055,
          0x084200700300000110020000080000000004400064a000100000000100110000],
        freelyPackedNat%[0x100c00400a00060200000040000100000,
          0x0000000000000008004040400000000000000000400000000000000000201000],
        freelyPackedNat%[0x4000000,
          0x0000000000000000000000000000000000000000000000000000000000000000]]⟩,
    ⟨[freelyPackedNat%[0x30000c00200000000080000184200,
          0x000024000001000010020000002000021c000000443008008000100200010000],
        freelyPackedNat%[0x100001c00200000210a80000184000,
          0x0040048000000000000200200000000020000002041008020000200000010000],
        freelyPackedNat%[0x10400c00200400000000400180010,
          0x000020000001000018020000000000001c000000803000008000000200009000],
        freelyPackedNat%[0x20010000c00300000000000000180200,
          0x000000000000000008030000002000021c000000803000000000000000010000],
        freelyPackedNat%[0x400000000000080000000000,
          0x0000040000010000080000000000000000000000802000000000100200010000],
        freelyPackedNat%[0x20000000000000000000000000210,
          0x0000000000000000000000000000000000000000002000000000000000000000]],
      [freelyPackedNat%[0x400a801442a80040398c841010122a0a9,
          0x89100001c32c7b10a05448801a40911d010c31392a8312204481020901d04496],
        freelyPackedNat%[0x8c6041220041821022507024298011562,
          0x128103420dd2066b40b0c759e09a24c0807152540008e5c5323cc990ec2e0308],
        freelyPackedNat%[0x908600002000008040000000040040000,
          0x200a180400000000030020000006001000009800010000080000002100000000],
        28948022309329048855892746252171976963317496166410141009864396001978282409984]⟩,
    ⟨[freelyPackedNat%[0x18010042100001002006000004,
          0x0000001010000000040000000000000000000000000000000000000000002000],
        freelyPackedNat%[0x8008000100001000001000004,
          0x8000000000000000040000000000000000000000400000000000000000002000],
        freelyPackedNat%[0x200000000004000200000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000]],
      [freelyPackedNat%[0xddffcfbe73e3cbd8ffffef7dbf8e7fdeb,
          0x7fffdbefeffeffffe3fcffffffdffffde3ffffff3fcff7ff7fffeffdfffe5fff]]⟩⟩
private def candidate21GroupedFastMask154MultipleValues : BitPlane.Words :=
  [freelyPackedNat%[0x459e4f7213df78c03cf1e21c728239f2f,
      0xf3f1f0df5f53bebe879f7e8fa25b7afb3cf7f5f479f7f646be8e5eddfcb9bfa7],
    freelyPackedNat%[0xbbe7b7fdefffb7ffcf3e7fe7ff7dfe7d7,
      0xfe7e7f3dfebd5dfd7fe39dff5fa4eff6ff89efebfe39edfff575f137ebfffd5b],
    freelyPackedNat%[0xad52ad6b4555adaea565562d69a8d2cb2,
      0x56e53176b56484a54abab756b50a0a96a9ebdad55454a4d5d32ecd73566cab29],
    freelyPackedNat%[0x720289be76a67137057fa552423112dfc,
      0x6b00155ac7bff33a6b4f4c183830a315314b7cf91f5f95a6ee3366ac4d70f0b0],
    freelyPackedNat%[0x2cc993a6ce8de4916cdc934918174e462,
      0x276370d492e16d25b949a13955158f826b6157d0cbc5906bea64ea96d4abeab3],
    freelyPackedNat%[0xcaf365b968e936dd8a68a48de35a2a87c,
      0x45cbb1877a28dac4326dd6a105bef0126e7c80f16d98c2b3783f7d2e810ace3e],
    freelyPackedNat%[0xcd03ce818ff1cf260f88e771c263fd268,
      0x784bea18c3aaea78db8111c1c5df39e38c416ce90eee5c3d8cc84835278d4cfa],
    freelyPackedNat%[0x1803eb1f5a0b22128fff50c0a356b7d95,
      0xc043d9f574c342a94edbdb2b8e89ed5b45d2c64c5dac98d5af2d75b8b61b672c],
    freelyPackedNat%[0xbca951cb25b85189a5528eabd44da56a3,
      0x296e9371930c732659aba2681e1c31c3e078b7cfc554e0ca2f917abe47c15fc0],
    freelyPackedNat%[0x2eca5dd3bad25dd139a368b527e8c60c5,
      0x4e4c9e661bf07c07f541bc41e90dc15c8a5b46f2115f00ebf0207bc087eba810],
    freelyPackedNat%[0xe0f385fc8ae983cf4e3c6704d859f8703,
      0x3070e26ff4007fd0534bffd4191ffe009a7fb84235fbff2020617f7e78211810],
    freelyPackedNat%[0xdf03fa018ae7f8030fc07ff80039ff807,
      0xff80fd8010007fffa8b40040191fffff6580004275ffffdfdf9e800000213810],
    freelyPackedNat%[0x1003dbdf3f0a22118fff88412050ffffa,
      0x4000fdf7e7ff8028554a406a100dff5f75dbbeffdea400142021048080341000],
    freelyPackedNat%[0xcffc00008a0626308fffe7bcdfb600006,
      0xc000ffefefffffd7acb5bfd5f6e000001000004234a400342061048180150810],
    freelyPackedNat%[0x10002420c01404210ffff7bedfa6ffffb,
      0x7fff020808000028514a406a191200a09a244100200000200040000100201000],
    freelyPackedNat%[0xcfffdbdfb5edddef70001002001000006,
      0xc000021818000028534a402a091200a08a24414214a400142021048080150810],
    freelyPackedNat%[0x10002420ca16263180001843205900004,
      0x8000001010000000020000401000000010000000200000200040000100201000],
    freelyPackedNat%[0x200000010018000200000000006000000,
      0x0000000000000000040000000000000000000000400000000000000000002000]]
private def candidate21GroupedFastMask154MultipleEdges : ℕ :=
  freelyPackedNat%[0x18001210e50f1319c0000c21903c80003,
    0x6000010c0c0000142ba520350c8900504d1220a13a52001a10308240c01a9c08]
private def candidate21GroupedFastMask154MultipleStep : List Bool :=
  [false, false, true, false, true, false, false, true, true, false, true, true, false,
    true, false, true]

private def candidate21GroupedFastMask154MultipleStartPacked : Array ℕ :=
  #[freelyPackedNat%[0x44000,
      0x0000001e000003814000480010000381800000280c0000010000200000000000],
    freelyPackedNat%[0x11800440,
      0x0000843c00000003a000e00000000000036000d0640000000602e00000582600],
    693904058021434773624737627706255887402287426836423385444541440928624429056,
    freelyPackedNat%[0x10c820,
      0x0001007e00000000000000f878001d80074001c8e000001b8d00000198006400],
    freelyPackedNat%[0x28800a00,
      0x0000009e00000009c00000009a002612c00000000094002492000000011c8c00],
    freelyPackedNat%[0x17cb60,
      0x00000000000016400000000000002c00000002b000a8000014c0000000000000],
    freelyPackedNat%[0xd40,
      0x0001a4ce0000000000000000000000000ca003200000000018c0000311800000],
    1597235785587712875686614947350373781846319511771370019194021506303423938560,
    freelyPackedNat%[0x401f8000,
      0x000000fa0000000f400001e0ee000000000003b00000003a0000000001cc0000],
    freelyPackedNat%[0x228000,
      0x0000011200002210c00000000000000000000000010800418000000002090200],
    freelyPackedNat%[0x248000,
      0x00000000004823d1c00000000000000011a00000000000460000000000011600],
    freelyPackedNat%[0x278000,
      0x04ea6800000000132000000000000025c00000000000004b2540000498000000],
    4637973545043389899655842731198204995389702158123814189951340029776232448,
    freelyPackedNat%[0x59001600,
      0x0002bc0000000000000568015800000015600000015400000000000548000000],
    freelyPackedNat%[0x60800000,
      0x00030000005faf40000002ed6e00000000000002d400000000000005a0000000],
    freelyPackedNat%[0x64800000,
      0x0000000000003200000000018e00003198800000000000000000000000018400],
    freelyPackedNat%[0x68801a00,
      0x0678000000003380000000000000668019800000000000000019600000019400],
    freelyPackedNat%[0x1b20,
      0x06c00000000035c00006b354000000001a8000000000000034c0000003480000],
    3180324716601091969008785395823775215093863979034787814221798805407168200704,
    47513944092649824467224735146343641894683793362902873626959266816,
    12725094826895101983082831121093257267013337302167627684636771699654656,
    8373880557263360,
    freelyPackedNat%[0x3c4000,
      0x0000000000000000000780000000000000000000000000778000000000000000],
    191451602929293763317663731198580418836028910484158559551488, 125440,
    6915172400230804806052500035801163151982118540676993123796427904959769600,
    freelyPackedNat%[0x1fa0,
      0x000000000000000000000001f800000000000000000000003ec0000000000000],
    freelyPackedNat%[0x81800000,
      0x0000000000000020000000000000000000000000000000000000000000000000],
    105254441898963863047998517048511578868534080029668250548699136,
    14342691627132069365747535826596547907542575685048780909677981116137472,
    3773985330366628927989923461586873949807505603726322094547750845961035841536,
    freelyPackedNat%[0x438000,
      0x0000000000000000000004340000000000000000000000860000000000000000],
    7564313996082672117125212495536685792200482395772848803217562120338014208,
    freelyPackedNat%[0x458000,
      0x00000000008a80000000000000000000000000044c0000000000000000000000],
    7923204806115567227975099729894049596956855648564340525857133812170883072,
    3356886597999959833748062994081101869453848608768,
    freelyPackedNat%[0x94000000,
      0x0000000000000000000938000000000000000000000000000000000000000000],
    120520353319424270665672593032514903007500779543556632361304064,
    3493902351794866606169983970866821738038231194112,
    4353511167613938988093245041830564594734810847099385369580211318748652503040,
    freelyPackedNat%[0x2700,
      0x0000000000004dc0000004d80000000000000000000000004d40000000000000],
    756787563078757863366066176,
    64791741944522487909851911563195875154839460541338242101754724352,
    17146526080307806909408221595371452486011708225965276535620863832096768,
    11223814696337408,
    freelyPackedNat%[0x508000,
      0x0000000000000000000a08000000000000000000000000a00000000000000000],
    258930446584700581508226313707721046057068481434033522737152, 87201280,
    9358768046248004495761528949262368545673747070912790269776207444109688832,
    freelyPackedNat%[0x2b60,
      0x000000000000000000000002b40000000000000000000000564000000002a800],
    freelyPackedNat%[0xb0000000,
      0x00000000000000000000057ab800000000000000000000000000000000000000],
    143820954961179629661005607264760328557877913250809794128773120,
    19626841319515293287025087798101487285443702435881264861264555208867840,
    freelyPackedNat%[0x5c0000,
      0x0b7800000000000000000000000000000000000000000000002da00000000000],
    freelyPackedNat%[0x5d0000,
      0x0000000000000000000005cc0000000000000000000000b90000000000000000],
    293454506129327325709323155534959306811446549542057944285184,
    77133026124431533226014180432375804921065743701574056094466048000,
    10435440476347332446601350863762894555719159064371805894462487121004331008,
    4338832985826118038417189347126478549480571404288,
    freelyPackedNat%[0xc1000000,
      0x0005fc0000000000000bf0000000000000000000000000005f40000000000000],
    479082795203442166385961074688]
private def candidate21GroupedFastMask154MultipleStart (r : Fin 1932) : ℕ :=
  ((candidate21GroupedFastMask154MultipleStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask154MultipleNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask154Coeffs
            candidate21GroupedFastMask154MultiplePoints).check
        ⟨candidate21GroupedFastMask154MultipleValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask154MultipleSteps :
    BitPlane.stepCheck candidate21GroupedFastMask154MultipleValues
        candidate21GroupedFastMask154MultipleEdges
        candidate21GroupedFastMask154MultipleStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask154MultipleActivePart0 : List ℕ :=
  [1, 5, 7, 10, 11, 14, 15, 17, 19, 21, 22, 25, 30, 33, 34, 37, 38, 42, 43, 45, 51, 53,
    57, 58, 61, 63, 65, 66, 67, 74, 79, 83, 85, 86, 89, 90, 91, 97, 99, 102, 103, 106,
    107, 109, 111, 113, 114, 121, 122, 125, 126, 129, 130, 134, 135, 137, 142, 143, 145,
    149, 153, 157, 159, 166]
private def candidate21GroupedFastMask154MultipleActivePart1 : List ℕ :=
  [169, 171, 175, 182, 189, 190, 194, 195, 198, 203, 205, 217, 218, 221, 226, 235, 237,
    241, 249, 251, 258, 263, 267, 273, 274, 277, 281, 286, 287, 289, 290, 295, 297, 309,
    310, 313, 318, 321, 327, 333, 341, 342, 343, 350, 355, 358, 359, 366, 373, 378, 379,
    382, 387, 389, 401, 402, 405, 410, 419, 425, 429, 433, 435, 442]
private def candidate21GroupedFastMask154MultipleActivePart2 : List ℕ :=
  [445, 447, 451, 458, 465, 466, 470, 471, 474, 479, 481, 493, 494, 497, 502, 511, 513,
    517, 525, 527, 534, 539, 541, 543, 546, 550, 557, 562, 563, 566, 571, 573, 585, 586,
    589, 594, 597, 603, 609, 618, 619, 631, 642, 646, 654, 665, 673, 677, 711, 723, 734,
    746, 750, 757, 769, 801, 803, 815, 825, 826, 838, 849, 861, 885]
private def candidate21GroupedFastMask154MultipleActivePart3 : List ℕ :=
  [895, 898, 907, 918, 930, 941, 949, 953, 987, 999, 1010, 1022, 1029, 1033, 1045, 1050,
    1066, 1079, 1086, 1091, 1098, 1101, 1102, 1114, 1125, 1129, 1134, 1137, 1171, 1183,
    1194, 1198, 1206, 1217, 1218, 1229, 1233, 1263, 1275, 1286, 1298, 1302, 1309, 1321,
    1355, 1367, 1378, 1390, 1401, 1413, 1447, 1459, 1470, 1474, 1482, 1493, 1505, 1506,
    1539, 1549, 1551, 1562, 1569, 1574]
private def candidate21GroupedFastMask154MultipleActivePart4 : List ℕ :=
  [1585, 1597, 1617, 1618, 1631, 1638, 1643, 1654, 1666, 1677, 1681, 1686, 1689, 1701,
    1723, 1726, 1735, 1746, 1758, 1769, 1781, 1815, 1827, 1838, 1850, 1861, 1873, 1894,
    1907, 1914, 1919, 1930]
private def candidate21GroupedFastMask154MultipleActive : List ℕ :=
  candidate21GroupedFastMask154MultipleActivePart0 ++
          candidate21GroupedFastMask154MultipleActivePart1 ++
        candidate21GroupedFastMask154MultipleActivePart2 ++
      candidate21GroupedFastMask154MultipleActivePart3 ++
    candidate21GroupedFastMask154MultipleActivePart4
private def candidate21GroupedFastMask154MultipleActiveMask : ℕ :=
  freelyPackedNat%[0x40084080040000200200400400800800000,
    0x002002004004008048000020024220040040084080060000200200420400a008,
    0x0000000600200404400800800000002002004004008008000000020020440040,
    0x0800800000022006004044008008000000024220040064084080040004200220,
    0x4004008008000000022020040040080480200000200200400600800a00000002,
    0x0020440040080080000000220200404400800c0208242600284c2044a840a022,
    0x8042600284c60408a40a2208042600284c2040c840e0208242600286c2260884,
    0x0a0228042600284c60408a40a222c2c66606acca0e68840ea6282c66426acca2]
private def candidate21GroupedFastMask154MultipleR (r : Fin 1932) :=
  BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask154Multiple.cost r) r.val
    (candidate21GroupedFastMask154MultipleStart r)
    candidate21GroupedFastMask154MultipleEdges candidate21GroupedFastMask154MultipleValues
private def candidate21GroupedFastMask154MultipleActiveTest (i : ℕ) : Bool :=
  if h : i < 1932 then candidate21GroupedFastMask154MultipleR ⟨i, h⟩ else true
private theorem candidate21GroupedFastMask154MultipleActivePart0Valid :
    candidate21GroupedFastMask154MultipleActivePart0.all
        candidate21GroupedFastMask154MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask154MultipleActivePart1Valid :
    candidate21GroupedFastMask154MultipleActivePart1.all
        candidate21GroupedFastMask154MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask154MultipleActivePart2Valid :
    candidate21GroupedFastMask154MultipleActivePart2.all
        candidate21GroupedFastMask154MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask154MultipleActivePart3Valid :
    candidate21GroupedFastMask154MultipleActivePart3.all
        candidate21GroupedFastMask154MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask154MultipleActivePart4Valid :
    candidate21GroupedFastMask154MultipleActivePart4.all
        candidate21GroupedFastMask154MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask154MultipleActiveValid :
    candidate21GroupedFastMask154MultipleActive.all
        candidate21GroupedFastMask154MultipleActiveTest =
      true :=
  by
  simp only [candidate21GroupedFastMask154MultipleActive, List.all_append,
    candidate21GroupedFastMask154MultipleActivePart0Valid,
    candidate21GroupedFastMask154MultipleActivePart1Valid,
    candidate21GroupedFastMask154MultipleActivePart2Valid,
    candidate21GroupedFastMask154MultipleActivePart3Valid,
    candidate21GroupedFastMask154MultipleActivePart4Valid, Bool.true_and]
private theorem candidate21GroupedFastMask154MultipleRanges (r : Fin 1932)
    (hg : candidate21GroupedFastMask154Multiple.guard r = true) :
    BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask154Multiple.cost r) r.val
        (candidate21GroupedFastMask154MultipleStart r)
        candidate21GroupedFastMask154MultipleEdges
        candidate21GroupedFastMask154MultipleValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask154MultipleShiftCost
      candidate21GroupedFastMask154MultipleMasks
      candidate21GroupedFastMask154MultipleCover
      candidate21GroupedFastMask154MultipleActive
      candidate21GroupedFastMask154MultipleActiveMask (by decide +kernel)
      (by decide +kernel) candidate21GroupedFastMask154MultipleR _
      candidate21GroupedFastMask154MultipleActiveValid r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask154Multiple.cost v = 0 ∨
      candidate21GroupedFastMask154Multiple.cost v < v.val at hv
  simp only [candidate21GroupedFastMask154MultipleR, BitPlane.rangeCheck, ite_eq_left hv]

theorem candidate21GroupedFastMask154_universal :
    Universal candidate21GroupedFastMask154Matrix.toQuadraticForm' := by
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
    have hRep := candidate21GroupedFastMask154Multiple.represents_of_bitplane_initials
        candidate21GroupedFastMask154Coeffs (by decide +kernel)
        candidate21GroupedFastMask154MultiplePoints candidate21GroupedFastMask154MultipleValues
        candidate21GroupedFastMask154MultipleEdges candidate21GroupedFastMask154MultipleStep
        candidate21GroupedFastMask154MultipleStart candidate21GroupedFastMask154MultipleNumbers
        candidate21GroupedFastMask154MultipleSteps (by decide +kernel)
        candidate21GroupedFastMask154MultipleRanges (n := k) hk (by trivial) (by
          apply decide_eq_true
          change (k % 1932) % 4 ≠ 0 ∧ (k % 1932) % 23 ≠ 0
          simpa only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 1932),
            Nat.mod_mod_of_dvd k (by decide : 23 ∣ 1932)] using And.intro hk4 hk23)
    simpa only [heq] using hRep
  · have hRep := candidate21GroupedFastMask154Unit.represents_of_bitplane_initials
        candidate21GroupedFastMask154Coeffs (by decide +kernel)
        candidate21GroupedFastMask154UnitPoints candidate21GroupedFastMask154UnitValues
        candidate21GroupedFastMask154UnitEdges candidate21GroupedFastMask154UnitStep
        candidate21GroupedFastMask154UnitStart candidate21GroupedFastMask154UnitNumbers
        candidate21GroupedFastMask154UnitSteps (by decide +kernel)
        candidate21GroupedFastMask154UnitRanges (n := n) hn (p) (by
          apply decide_eq_true
          change (n % 84) % 4 ≠ 0
          simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 84)] using hn4)
    simpa only [one_mul] using hRep

theorem candidate21GroupedFastMask154_target_universal :
    Universal (candidate21FullUpgradeQuadTarget 154).toQuadraticForm' :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := candidate21FullUpgradeQuadTarget 154) (B :=
      candidate21GroupedFastMask154Matrix) (by decide +kernel)
  rw [he]
  exact candidate21GroupedFastMask154_universal

end Freely290
