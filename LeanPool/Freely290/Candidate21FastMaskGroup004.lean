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

/-! # Candidate 21 fast mask group 004

Finite checks and representation data for escalation candidate 21.
-/


@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 21 grouped fast mask 137 computation. -/
def candidate21GroupedFastMask137Matrix : ShiftQuaternary :=
  ![![1, 0, -2, -8], ![0, 2, -3, -3], ![0, 0, 5, 11], ![0, 0, 0, 23]]

/-- The packed integer data used for candidate 21 grouped fast mask 137 embedding. -/
def candidate21GroupedFastMask137Embedding : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 89], ![0, 1, 1, 15], ![0, 0, 1, -3], ![0, 0, 0, 23]]

theorem candidate21GroupedFastMask137Embedding_checked :
    matrixSubformCheck candidate21GroupedFastMask137Matrix
        (scaledTernaryPlusMatrix oneTwoThreeCrossTwentyThreeMatrix 1 3082)
        candidate21GroupedFastMask137Embedding =
      true :=
  by decide +kernel

/-- The packed integer data used for candidate 21 grouped fast mask 137 local. -/
abbrev candidate21GroupedFastMask137Local :=
  detFortySixShiftWord7

/-- The packed integer data used for candidate 21 grouped fast mask 137 unit guard. -/
def candidate21GroupedFastMask137UnitGuard (r : Fin 84) : Bool :=
  decide (r.val % 4 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 137 unit masks. -/
def candidate21GroupedFastMask137UnitMasks : List ShiftMaskRow :=
  [⟨0, 0xeea6eeeeaeeeeee6ee6ea⟩, ⟨1, 0x4800004000000800804⟩]
private def candidate21GroupedFastMask137UnitShiftCost (w : ℕ) :=
  3082 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 137 unit. -/
def candidate21GroupedFastMask137UnitRows (r : Fin 84) :=
  ShiftMaskRow.select candidate21GroupedFastMask137UnitMasks r.val
private theorem candidate21GroupedFastMask137UnitCover :
    detFortySixShiftWord7FastUnitRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask137UnitMasks =
      detFortySixShiftWord7FastUnitRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask137UnitGood (r : Fin 84)
    (hr : candidate21GroupedFastMask137UnitGuard r = true) :
    candidate21GroupedFastMask137Local.localGood
        ((r.val : ℤ) - (3082 : ℤ) * (candidate21GroupedFastMask137UnitRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 84) (by decide) detFortySixShiftWord7.localGood
      (detFortySixShiftWord7.localGood_mod (P := 84) (by decide) (by decide))
      detFortySixShiftWord7FastUnitValues candidate21GroupedFastMask137UnitShiftCost
      candidate21GroupedFastMask137UnitMasks candidate21GroupedFastMask137UnitCover
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask137UnitShiftCost,
    candidate21GroupedFastMask137UnitRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 137 unit. -/
def candidate21GroupedFastMask137Unit :
    NaturalShiftCase candidate21GroupedFastMask137Matrix oneTwoThreeCrossTwentyThreeMatrix
      1 3082 84
    where
  period_pos := by decide
  change := candidate21GroupedFastMask137Embedding
  change_checked := candidate21GroupedFastMask137Embedding_checked
  rows := candidate21GroupedFastMask137UnitRows
  guard := candidate21GroupedFastMask137UnitGuard
  allowed := fun k ↦ k % 23 ≠ 0
  good := candidate21GroupedFastMask137Local.localGood
  good_mod :=
    candidate21GroupedFastMask137Local.localGood_mod (P := 84) (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [one_mul, oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask137Local.represents_unit_of_multiple_shift (c := 3082)
        (w := w) (by decide) h hg
  rows_checked := candidate21GroupedFastMask137UnitGood

/-- The packed integer data used for candidate 21 grouped fast mask 137 multiple guard. -/
def candidate21GroupedFastMask137MultipleGuard (r : Fin 1932) : Bool :=
  decide (r.val % 4 ≠ 0 ∧ r.val % 23 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 137 multiple masks. -/
def candidate21GroupedFastMask137MultipleMasks : List ShiftMaskRow :=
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
      freelyPackedNat%[0xe00040c0048282000604220608040400082,
        0x82000604020e08040c0008282002604020e00440c0048282000604020608240c,
        0x0008202000604024e08060c0000282000604020e0a440c0008282000604220e0,
        0x804040008282000604024e08060c0008282002604020e02040c0048282000604,
        0x020608040c000c282000604020e08040c0408282000604020e08440c00082820,
        0x00604020e08040c000c282000604024e08060c0408282000604020e0a040c000,
        0x8282000604020e08240c0008202000604020e08040c0000282000604020e0804,
        0x0c0008282000604220e082404000c202000604020e08040c0400282002604020]⟩,
    ⟨2,
      freelyPackedNat%[0x80002200044600088c00000800262000,
        0x4460008880000480022000044600088c0000080002200040600088c000008002,
        0x62000c420008880002080022200004400088c0000080022200044600088c0000,
        0x080022200044200088c000008002200000460008ac0000080002200044600088,
        0xc00000800242000446000888000008002220004460008ac00000800222000446,
        0x00088c0000080020200044200088c0000480022200004600088c000008002220,
        0x0040600088c00000800222000c4600088c000248002220004440008ac0000080,
        0x022200040600088c00000800202000c4600088c0002080022000044400088c00]⟩,
    ⟨3,
      freelyPackedNat%[0x800020000000000000000800000000000,
        0x2000000000000000000202000000000000008000200000000000000008000000,
        0x00000204000000000000000000a0400000000000000000000000000004000000,
        0x0000000000004040000000000000020004000000000000800020000000000040,
        0x0008000000000002000400000000000000002000000000000000000000000000,
        0x0000000000000000000000400000000000000000000400000000000000000000,
        0x0000000040000000000000000000040000000000000000800000000000000000,
        0x0000000000000000000000000000000000000000000000000208000000000000]⟩,
    ⟨4,
      freelyPackedNat%[0x4000008000000040020080040000880200,
        0x0004002008004000008020000000020080040000080200000400000c00400000,
        0x8020000040020080040000080200000000200800400000800000004000008004,
        0x0000880200000400200800400000802000004002008000000008020000040020,
        0x0800400000802000006002008004000008020000000020080000000080200000,
        0x4000008004000008020000060020080040000080200000400200800400000802,
        0x00000400200c0040000080200000400200800400000802000004002008000000,
        0x0080000000400200c00400008802000006002008004000008020000040020080]⟩,
    ⟨5,
      freelyPackedNat%[0x40000000400000000000000000000000000000000000200000000000,
        0x0000000000000400000004000000002000000020000000000000000002000000,
        0x0000000000000000000000000000000000000000000004000000000000000000,
        0x0000000000000000000000040000000400000000000000000040000000000000,
        0x0002000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000020000000204000,
        0x0000000000000000000000000000000000000000000000000000000200000002]⟩,
    ⟨6,
      freelyPackedNat%[
        0x20000000000000000000000000,
        0x0000000000000000000000000040000000000000000000000000000000000000,
        0x0000000000000000000000000000000400000000000000002000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000040000000000000000000000,
        2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000200000000000000000000000000000000000000000000000000000000000
  ]⟩,
    ⟨7,
      freelyPackedNat%[
        0x40000000000000000,
        2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000200000000000000000000000000000000000000000000000000000,
        0x0000000000000002000000000000000000000000000000000000000000000000,
        0x0004000000000000000000000000000000000000000000000000000000000000,
        0x0000000040000000000000000200000000000000000000000000000000000000
  ]⟩]
private def candidate21GroupedFastMask137MultipleShiftCost (w : ℕ) :=
  134 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 137 multiple. -/
def candidate21GroupedFastMask137MultipleRows (r : Fin 1932) :=
  ShiftMaskRow.select candidate21GroupedFastMask137MultipleMasks r.val
private theorem candidate21GroupedFastMask137MultipleCover :
    detFortySixShiftWord7FastMultipleRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask137MultipleMasks =
      detFortySixShiftWord7FastMultipleRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask137MultipleGood (r : Fin 1932)
    (hr : candidate21GroupedFastMask137MultipleGuard r = true) :
    candidate21GroupedFastMask137Local.quotientGood
        ((r.val : ℤ) -
          (134 : ℤ) * (candidate21GroupedFastMask137MultipleRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 1932) (by decide) detFortySixShiftWord7.quotientGood
      (detFortySixShiftWord7.quotientGood_mod (P := 1932) (by decide) (by decide)
        (by decide))
      detFortySixShiftWord7FastMultipleValues
      candidate21GroupedFastMask137MultipleShiftCost
      candidate21GroupedFastMask137MultipleMasks
      candidate21GroupedFastMask137MultipleCover (by decide +kernel) r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask137MultipleShiftCost,
    candidate21GroupedFastMask137MultipleRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 137 multiple. -/
def candidate21GroupedFastMask137Multiple :
    NaturalShiftCase candidate21GroupedFastMask137Matrix oneTwoThreeCrossTwentyThreeMatrix
      23 134 1932
    where
  period_pos := by decide
  change := candidate21GroupedFastMask137Embedding
  change_checked := candidate21GroupedFastMask137Embedding_checked
  rows := candidate21GroupedFastMask137MultipleRows
  guard := candidate21GroupedFastMask137MultipleGuard
  allowed := fun _ ↦ True
  good := candidate21GroupedFastMask137Local.quotientGood
  good_mod :=
    candidate21GroupedFastMask137Local.quotientGood_mod (P := 1932) (by decide)
      (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask137Local.represents_quotient hg
  rows_checked := candidate21GroupedFastMask137MultipleGood

private def candidate21GroupedFastMask137Coeffs : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 23, 0, -2, -8, -3, -3, 11⟩

private def candidate21GroupedFastMask137UnitPoints : BitPlane.Vector :=
  ⟨⟨[158461071600009077782345654080199919582949820169715439260991489164,
        1478328625923510412784950251156315816971274369319852373017331526190,
        396218747262830255986637445059822529949943304882326737047886872078,
        940045982041107876674394478311412083798124977442299242893881564556,
        390210440611341898261807405928059255788946238011625847189938654496,
        952006654128900835380011572103079243848893038676538075410061656064],
      [0, 64]⟩,
    ⟨[631886819331013630592949309405030242330972558829603586535110082624,
        737228939810394577333031386520036427168986933141509176249757336652,
        737189557275627285656126830745766741607452633354369904082361517128,
        13860232963406792724141372604586246879369722029100891967979584,
        38566514595466904093026745837096815837533107550966380704956416,
        631873750011732230383431145694965144230883555822677264502811000832],
      [894648775776734175652973402528447626432767908094767640422435126067,
        99295973078870283864481681326053807540381216003521600906443389856,
        55902246270616982893067404221672291279112529113861432082013743538,
        917267983710959719806645141813117337674626357062668534833277321360,
        921386539133439037285746950167476392840763819250857571470766289408,
        26328072917905544444977959789118448995642966867962066049561526272]⟩,
    ⟨[804342701793237325449938204704932457856040175370665170473539476620,
        13215458482511418533571109309835184986964373133560936979998709892,
        223847492732860587579215120079602159495917410935192680655615213568,
        6582018229284824168798282691817647005063229208715506345442279424,
        803469022129495137770981046170739757586130025566583505551360],
      []⟩,
    ⟨[], [191561942697439088088915870959950410509008052902953024]⟩⟩
private def candidate21GroupedFastMask137UnitValues : BitPlane.Words :=
  [24519928653497409810559658612569642859351717281567604736,
    1684996666696914987166688442938726917102321526408785780068975640575,
    1123331111123103348559840888047906760590079368626557244681858230954,
    336999333344286983164108532934490536218287737998941748379087850700,
    693822156865103847622700859840000104612281698248832464119855209050,
    511399766532215795391088418670799418768099184602178454779494962028,
    1444165322925935888978571576110019412044071218067330938540394919642,
    962972774145326027279481741718704832354167500255219873446356245356,
    1497774814841702210814675588424123264104718409495330910682919410800,
    1659073641055423987363948344100567307930694763726916200079595937664,
    411275705708520173029840477555997925697210448857180860909084672,
    1684585290582098627999654183365504289222151217849995132973516587008]
private def candidate21GroupedFastMask137UnitEdges : ℕ :=
  842498333336197529256238704640907139274611360837621691732878950399
private def candidate21GroupedFastMask137UnitStep : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate21GroupedFastMask137UnitStartPacked : Array ℕ :=
  #[1814474720385212408296282880157417018767976888208201875456,
    2475382717036899168710464728263968127163826176, 222442361473615685759270912]
private def candidate21GroupedFastMask137UnitStart (r : Fin 84) : ℕ :=
  ((candidate21GroupedFastMask137UnitStartPacked.getD (r.val / 32) 0) >>>
      (8 * (r.val % 32))) %
    256

private theorem candidate21GroupedFastMask137UnitNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask137Coeffs
            candidate21GroupedFastMask137UnitPoints).check
        ⟨candidate21GroupedFastMask137UnitValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask137UnitSteps :
    BitPlane.stepCheck candidate21GroupedFastMask137UnitValues
        candidate21GroupedFastMask137UnitEdges candidate21GroupedFastMask137UnitStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask137UnitActive : List ℕ :=
  [2, 11, 23, 50, 71, 74]
private def candidate21GroupedFastMask137UnitActiveMask : ℕ :=
  0x4800004000000800804
private def candidate21GroupedFastMask137UnitR (r : Fin 84) :=
  BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask137Unit.cost r) r.val
    (candidate21GroupedFastMask137UnitStart r) candidate21GroupedFastMask137UnitEdges
    candidate21GroupedFastMask137UnitValues
private theorem candidate21GroupedFastMask137UnitRanges (r : Fin 84)
    (hg : candidate21GroupedFastMask137Unit.guard r = true) :
    BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask137Unit.cost r) r.val
        (candidate21GroupedFastMask137UnitStart r) candidate21GroupedFastMask137UnitEdges
        candidate21GroupedFastMask137UnitValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask137UnitShiftCost
      candidate21GroupedFastMask137UnitMasks candidate21GroupedFastMask137UnitCover
      candidate21GroupedFastMask137UnitActive candidate21GroupedFastMask137UnitActiveMask
      (by decide +kernel) (by decide +kernel) candidate21GroupedFastMask137UnitR _
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask137Unit.cost v = 0 ∨
      candidate21GroupedFastMask137Unit.cost v < v.val at hv
  simp only [candidate21GroupedFastMask137UnitR, BitPlane.rangeCheck, ite_eq_left hv]

private def candidate21GroupedFastMask137MultiplePoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x5e8bdfbea5e0bc5,
          0x0517e3e453c886bcb299e646b4d573e45c97aacce259ac3a036052156b7adcc6],
        freelyPackedNat%[0x7db115643335e98,
          0x4613cbe0b962606a81b324e923f2577eeaea99aaeb278cf5fb90aa2b8dca47a8],
        freelyPackedNat%[0x7309faf67a55635,
          0x31746b15b51cd7f8b5786ebcd0fdadf1daeb6b7ef348f5247d9918353f4d851c],
        freelyPackedNat%[0x33253a358435dab,
          0x417b1c8ea62d0065de1b1b045ddeaa76f6ddb0493a7d92ec2d5f25c01a2347f0],
        freelyPackedNat%[0x2ac40797fd03483,
          0x959a365257c4c93c2eb088467d0fbfa90f01a20df45b4f928688424127cdd000],
        freelyPackedNat%[0x78161b52bffbfee,
          0x2a4483040fd7058cdbe776bd8a4008200c91c84c7f7b9663fb573f9ac0010002],
        freelyPackedNat%[0x156040004601512,
          0x0805430057c54d1dd8d77ffbdf2ff5dff36e319000244b900020820008040410],
        freelyPackedNat%[0x7cbfffe7f9fba7e,
          0xf3ba3c7baa0bb202800000800000000002002027040a48101420800008010410],
        freelyPackedNat%[0x180004000,
          0x0000000400200003000003000000000000000040000002000000000000000000]],
      [81129793157111592368323367534592, 81129638414606681695789005152256,
        81129793157111592368323367534592]⟩,
    ⟨[freelyPackedNat%[0x100004001200,
          0x010a207010a10a342a0000a898021010401190c2228688195224000048006024],
        freelyPackedNat%[0x400020101041062,
          0x804e001800229c202e0104aa000e2450600030eaa26a4019512c009c684061a4],
        freelyPackedNat%[0x402100004001a62,
          0x814e202810808c30280004a288020010511090a0a2860808d22400ca08002080],
        freelyPackedNat%[0x120000000242,
          0x804a242000a1861106010002900a1052301001a0a2c8c811102c008420402000],
        freelyPackedNat%[0x400120005040208,
          0x810c204010a214342400008118003c4260000028020ec813522800c408000000],
        freelyPackedNat%[0x40840,
          0x8840402810810c10000000000000081000118020888000080020000000000000],
        freelyPackedNat%[0x400120000001002,
          0x0844400010000020260000020000000000000022000a00001000000000000000],
        freelyPackedNat%[0x100000000,
          0x0000000000018800000000000000000000008002002000000000000000000000]],
      [freelyPackedNat%[0x1a841328a08e181,
          0x44911287ef58400290b8e15421f002a482240e15101125e028415901073b9c42],
        freelyPackedNat%[0x58a4dc98cbe080,
          0x06018b06464820801142531443a042a8064c4a04011135440440d021822c8a4a],
        freelyPackedNat%[0x954118b8b1a194,
          0x44900181880441089092884043f043ac884a0804550007a42841f92183981c4a],
        freelyPackedNat%[0x1408d52d8386585,
          0x300099850344618880f48044606143840c204c10440133c02c40dc2011840e00],
        freelyPackedNat%[0x321616a228ac505,
          0x34a08002e74020c8c10a60144141020480ae0601541010600402c02114320002],
        freelyPackedNat%[0x348cd90006a8081,
          0x14a188850544014050540b44046042200c804e05010022040080800000000012],
        freelyPackedNat%[0x189a84ed0600481,
          0x4401038440104082012882002090000000000005040001000400000000010002],
        freelyPackedNat%[0x34008000000110,
          0x0000800200000040000000000000000000000004000001800000020100040000]]⟩,
    ⟨[freelyPackedNat%[0x14440000022080,
          0x2000010011220000147a0052420020300008c0000109000006020080a0280002],
        freelyPackedNat%[0x2000000000802,
          0x10000100000a0200000000028400000040000022000000020000000000000210],
        freelyPackedNat%[0x40004000180,
          0x000000004032000004000000080000000000c000000c00000200000020004000],
        freelyPackedNat%[0x40004000080,
          0x000001005822000000000000080000100008c000000400000400000000000000],
        freelyPackedNat%[0x4000000,
          0x0000000008000000000000000800002000000000000400000000008020000000],
        freelyPackedNat%[0x20100,
          0x0000000010120000000000020000000000000000000000000400000000000002]],
      [freelyPackedNat%[0x888c0f290c014,
          0x060092038644200a40801800212041008aa00014400011c02080220014048000],
        freelyPackedNat%[0x208103080000200,
          0x0100402000000020000040000081008210120840088000000040004000800000],
        freelyPackedNat%[0x280020020010000,
          0x0000000000000010000000000000000800000400002000000000000000800000],
        56539106072908298546665520023773392506479484700019806659891398441363832832]⟩,
    ⟨[freelyPackedNat%[0x100000000,
          0x0000000400010003000002000000000000000004000002000000000000000000],
        freelyPackedNat%[0x100000000,
          0x0000000000000002000002000000000000000000000002000000000000000000],
        374144419156711147060143317175368453031918731001856],
      [freelyPackedNat%[0x7fffbfefbfdfe7f,
          0xfffffefba7ccfffcfbfffcfdf7ffdfcffff73ffbfff3fdfff9ffff7fdfffbffd]]⟩⟩
private def candidate21GroupedFastMask137MultipleValues : BitPlane.Words :=
  [freelyPackedNat%[0x3b7533619a9e7bb,
      0xbb733cefd48e3377e766f815d3f89eafe37dcff02fb0fffca6faf4ebdf965f5f],
    freelyPackedNat%[0x5e9edebf6f6fddf,
      0x4ebed797ff77edebfebdbffb2d77e975dfaaf5fff64f13fbffb52f967d7ff6a7],
    freelyPackedNat%[0x12b90af6c37cb11,
      0x5d2a4e624d5d582d6d156948992dbb6b4a99a4ad6ae9c5498bac7e5f3acb4a71],
    freelyPackedNat%[0x60191fc57008a1d,
      0xf2e08744addbae41b93fe655aeeb0630c485043e3a71f65333799725d1ac6542],
    freelyPackedNat%[0x2b6e6492244a2cb,
      0xbb5b8aaa684144cb65b65ec3789709821eaaa662f827d2d0ef68ad637a92ed55],
    freelyPackedNat%[0x312b25c6b5da96d,
      0x6e9ee4938e15a9619702d362b3aa25bea89bcac4bd7907652dc1f5d5e022f87e],
    freelyPackedNat%[0x2392272436a306e,
      0xa2fd30bcf8a22f91d7f873b35d1e752ba7adf478a141e7a04e72c6464cf331e4],
    freelyPackedNat%[0x33bf900c36def02,
      0x02df5f620912a7bcb80061439ddc59ccd54e68a5c5ab4d519a5c659686c6ba6a],
    freelyPackedNat%[0x515b5d3efb50561,
      0x70150646b3847e6c42d5870418106188e78f2893f5d7cce9e07f07e7f0f83f82],
    freelyPackedNat%[0x3a6c66572462856,
      0x44996474c1e6bb356366f987e1e07e0f05f08f22fe29fa91eba085f908fac410],
    freelyPackedNat%[0x538f8f8fc787e95,
      0x871e0782fc264b84fc78ff7801ff800ff800af9e042bb66e002087fef7000412],
    freelyPackedNat%[0x6c0ff01ff807fe8,
      0x07e007f90027f407ff80fcfffe00000fffff5006042bfdffffdf780000000412],
    freelyPackedNat%[0x100ff7e80002eed,
      0xf80087fdfdf888457fff02800000000ffdff5fdcfffe4a901420820108050000],
    freelyPackedNat%[0x6ff000180007fff,
      0xffff780400218844fffffe7ffffffff000000042042a49901420820108050412],
    freelyPackedNat%[0x100008100002eed,
      0xffff7ff9fdfefffa80000080000000000200a063000001000000000000000000],
    freelyPackedNat%[0x6ffff7f7fff8000,
      0x000000040021884180000180000000000200a021042a48901420820108050412],
    freelyPackedNat%[0x100008180005112,
      0x0000800602010001000001000000000000000042000001000000000000000000],
    12554204219062199841093872967018879842443407268878997258240]
private def candidate21GroupedFastMask137MultipleEdges : ℕ :=
  freelyPackedNat%[0x800040c0002889,
    0x000040030110c421c00001c00000000001005033821525c80a10410084028209]
private def candidate21GroupedFastMask137MultipleStep : List Bool :=
  [false, false, true, false, true, false, false, true, true, false, true, true, false,
    true, false, true]

private def candidate21GroupedFastMask137MultipleStartPacked : Array ℕ :=
  #[freelyPackedNat%[0x3c000,
      0x0000001c000003418000580012000401c0000030140000018000400000000000],
    freelyPackedNat%[0xf8003c0,
      0x00007438000000034000c80000000000030000b85800000005428000004c2200],
    623119531809175401619929540115335670684465378904511789649438559464826880512,
    freelyPackedNat%[0xf87a0,
      0x0000ec7200000000000000e06e001b0006800198c80000188c00000170005a00],
    freelyPackedNat%[0x26800980,
      0x0250008c00000008a00000008600000000000000000000211040000001007e00],
    freelyPackedNat%[0x2a148000,
      0x0000000000000000000001400000000000000278000000000000000000000000],
    freelyPackedNat%[0x17c000,
      0x000178ba000017000000000000000000000002d800b2002c00000002b9580000],
    5715530290764852799859913384447354356830091518483406109088337185472512,
    freelyPackedNat%[0x391c4000,
      0x038000000000000dc00000000000001b00000000000000358000000000000000],
    freelyPackedNat%[0x1f0000,
      0x0001ec0000001e8f000001dc00000000000000000000003b000ea003a000e600],
    102003289318535633775587348607664979264564900260567710695424,
    freelyPackedNat%[0x45000000,
      0x044a200000438000000000000000000000000002190a00002100000418000000],
    2081842768045963912345924990152444828738922892630824622476027373553444787712,
    freelyPackedNat%[0x4c800000,
      0x00000000000000000000000130004b8012c00000012a00000012800000000000],
    freelyPackedNat%[0x51285400,
      0x04f80000004f27400004e26c0000000000000000000000002680000000000000],
    68294866881977523797735172358996261422736901408406339451879424,
    29076972693815542909321423063259108864,
    9597741013505627766901457378688425824775605242650658909247025893605376,
    freelyPackedNat%[0x16a0,
      0x0000000000000000000002d00000000000000000000000002cc0000000000000],
    freelyPackedNat%[0x2dc000,
      0x00000000000000000000000000000000000000000000005b0000000000000000],
    145157977630816992663702630528301141093364074590927493005312,
    10190859840182941842384131702893420394634840591720339784564084505932800,
    5383362150496639754199109572576079852911864998292901513026768920601787392,
    freelyPackedNat%[0x31c000,
      0x0000000000000000000000018a00000000000000000000620000000000000000],
    freelyPackedNat%[0x64800000,
      0x0000000000000019000000000000000000000000000000000000000000000000],
    81150371235079008914869085663228711427371251186031038182719488,
    5687038989755424560846238830516269006881181185056867764613975907474866176,
    2982437845345912748336606183651822578497531499493846157164035056354780512256,
    freelyPackedNat%[0x6b800000,
      0x0000000000000000000003580000000000000000000000000000000003500000],
    88955947244312621879000760767333873056345651458418982235668480,
    46691367572837812273208637994220900776049311010498895420797860864,
    3250998599192227166433952833942865183340079467301696575362062509104403841024,
    1362119525992401519765834264091579961787373282394112,
    185175204585415097150112261054063014744994765265357064110080,
    49365136719636181264649075476720515444111807504867074061031702528,
    6708497449080428001386582698133289326865676637726655265781723167509832192,
    10714811169606510929908391258564799838027776,
    freelyPackedNat%[0x1f20,
      0x00000000000000000007c0000000000000000000000000003dc0000000000000],
    309485009821345068724781056000, 11019704170527395176426680191658966363796992,
    13803492693581127574869511735660867361201649391785320296897962936107008,
    freelyPackedNat%[0x2060,
      0x0000000000000000000000000000000000000000000000004080000000000000],
    freelyPackedNat%[0x418000,
      0x0000000000000000000000000000000000000000000000828000000000000000],
    208713632701607135397539998489618612865643723480232181628928,
    14612291093595646768709522177164639825111332277016990294222752916963328,
    7564313996082457911028492425055619895886415771456374389366941633252163584,
    freelyPackedNat%[0x458000,
      0x0000000000000000000000022a00000000000004500000898000000000000000],
    freelyPackedNat%[0x8c000000,
      0x0000000000000022e00000000000000000000000000000000000000000000000],
    112887397609194066856822836986966672827184760313241196679921664,
    7867990835341242717675621682995809062981858078638754160970428293140971520,
    4099085190285851644633250205023367622255941885758193144209359142315863048192,
    freelyPackedNat%[0x92000000,
      0x00000000000000000000048c0000000000000000000000000000000000000000],
    118109946253035785252334213787075451993812450337207969772470272,
    freelyPackedNat%[0x4a8000,
      0x0000000000948000000000000000000025000000000000000000000000000000],
    freelyPackedNat%[0x4b4000,
      0x0960000000000000000000000000004ac0000000000000000000000000000000],
    1771339984445054336862866017252135030448670612914176,
    62940549318449043495169946431645406510232572784208006014950178816,
    63351925456866432622966313528457994821882922887504569132952584192,
    26371883436372730918411532075962036546048,
    13633072748320478600196640283088701343399936, 5656521131977342976]
private def candidate21GroupedFastMask137MultipleStart (r : Fin 1932) : ℕ :=
  ((candidate21GroupedFastMask137MultipleStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask137MultipleNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask137Coeffs
            candidate21GroupedFastMask137MultiplePoints).check
        ⟨candidate21GroupedFastMask137MultipleValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask137MultipleSteps :
    BitPlane.stepCheck candidate21GroupedFastMask137MultipleValues
        candidate21GroupedFastMask137MultipleEdges
        candidate21GroupedFastMask137MultipleStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask137MultipleActivePart0 : List ℕ :=
  [1, 5, 7, 10, 11, 14, 15, 17, 19, 21, 22, 25, 30, 33, 34, 37, 38, 42, 43, 45, 51, 53,
    57, 58, 61, 63, 65, 66, 67, 74, 79, 83, 85, 86, 89, 90, 91, 97, 99, 102, 103, 106,
    107, 109, 111, 113, 114, 121, 122, 125, 126, 129, 130, 134, 135, 145, 149, 153, 155,
    157, 159, 171, 178, 190]
private def candidate21GroupedFastMask137MultipleActivePart1 : List ℕ :=
  [191, 194, 195, 199, 201, 203, 214, 217, 218, 222, 226, 237, 241, 245, 247, 249, 263,
    270, 277, 283, 286, 287, 289, 291, 293, 295, 306, 309, 310, 314, 318, 327, 329, 333,
    337, 339, 341, 355, 358, 361, 362, 375, 378, 379, 383, 385, 387, 394, 398, 401, 402,
    406, 410, 411, 421, 425, 429, 431, 433, 447, 454, 466, 467, 470]
private def candidate21GroupedFastMask137MultipleActivePart2 : List ℕ :=
  [471, 475, 477, 478, 479, 490, 493, 494, 498, 502, 513, 517, 521, 523, 525, 546, 559,
    569, 582, 594, 605, 615, 638, 651, 661, 673, 674, 678, 697, 705, 707, 730, 743, 753,
    766, 789, 799, 822, 835, 845, 858, 877, 881, 891, 898, 914, 927, 930, 937, 946, 949,
    950, 961, 973, 981, 983, 1006, 1011, 1019, 1029, 1030, 1042, 1065, 1075]
private def candidate21GroupedFastMask137MultipleActivePart3 : List ℕ :=
  [1077, 1095, 1098, 1111, 1121, 1134, 1146, 1157, 1161, 1167, 1190, 1203, 1213, 1226,
    1249, 1259, 1263, 1282, 1295, 1305, 1318, 1341, 1351, 1374, 1381, 1387, 1397, 1410,
    1413, 1433, 1443, 1450, 1466, 1479, 1482, 1489, 1502, 1525, 1535, 1558, 1570, 1571,
    1581, 1594, 1602, 1617, 1627, 1650, 1663, 1673, 1686, 1709, 1719, 1726, 1742, 1755,
    1758, 1765, 1778, 1801, 1811, 1815, 1834, 1847]
private def candidate21GroupedFastMask137MultipleActivePart4 : List ℕ :=
  [1857, 1870, 1893, 1903, 1926]
private def candidate21GroupedFastMask137MultipleActive : List ℕ :=
  candidate21GroupedFastMask137MultipleActivePart0 ++
          candidate21GroupedFastMask137MultipleActivePart1 ++
        candidate21GroupedFastMask137MultipleActivePart2 ++
      candidate21GroupedFastMask137MultipleActivePart3 ++
    candidate21GroupedFastMask137MultipleActivePart4
private def candidate21GroupedFastMask137MultipleActiveMask : ℕ :=
  freelyPackedNat%[0x4000008020000040020080040000880200,
    0x0004002048004000408020000040020080040000080200040400200c00400000,
    0x8020000040020480040004080200002400200820400000802000004002008004,
    0x0000880200000400200800400000822004004002008004800028020000040060,
    0x0808400000a02002006402048004000408022000040020080040000080200000,
    0x400200800400000a020000460020080040000080200400400200800400002a22,
    0x00446400e8cc00408002a2200c46440a8c800648002a2280446400aac8204080,
    0x02a2200446400a8cc0040800aa2200c66606acca0e68840ea6282c66426acca2]
private def candidate21GroupedFastMask137MultipleR (r : Fin 1932) :=
  BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask137Multiple.cost r) r.val
    (candidate21GroupedFastMask137MultipleStart r)
    candidate21GroupedFastMask137MultipleEdges candidate21GroupedFastMask137MultipleValues
private def candidate21GroupedFastMask137MultipleActiveTest (i : ℕ) : Bool :=
  if h : i < 1932 then candidate21GroupedFastMask137MultipleR ⟨i, h⟩ else true
private theorem candidate21GroupedFastMask137MultipleActivePart0Valid :
    candidate21GroupedFastMask137MultipleActivePart0.all
        candidate21GroupedFastMask137MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask137MultipleActivePart1Valid :
    candidate21GroupedFastMask137MultipleActivePart1.all
        candidate21GroupedFastMask137MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask137MultipleActivePart2Valid :
    candidate21GroupedFastMask137MultipleActivePart2.all
        candidate21GroupedFastMask137MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask137MultipleActivePart3Valid :
    candidate21GroupedFastMask137MultipleActivePart3.all
        candidate21GroupedFastMask137MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask137MultipleActivePart4Valid :
    candidate21GroupedFastMask137MultipleActivePart4.all
        candidate21GroupedFastMask137MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask137MultipleActiveValid :
    candidate21GroupedFastMask137MultipleActive.all
        candidate21GroupedFastMask137MultipleActiveTest =
      true :=
  by
  simp only [candidate21GroupedFastMask137MultipleActive, List.all_append,
    candidate21GroupedFastMask137MultipleActivePart0Valid,
    candidate21GroupedFastMask137MultipleActivePart1Valid,
    candidate21GroupedFastMask137MultipleActivePart2Valid,
    candidate21GroupedFastMask137MultipleActivePart3Valid,
    candidate21GroupedFastMask137MultipleActivePart4Valid, Bool.true_and]
private theorem candidate21GroupedFastMask137MultipleRanges (r : Fin 1932)
    (hg : candidate21GroupedFastMask137Multiple.guard r = true) :
    BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask137Multiple.cost r) r.val
        (candidate21GroupedFastMask137MultipleStart r)
        candidate21GroupedFastMask137MultipleEdges
        candidate21GroupedFastMask137MultipleValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask137MultipleShiftCost
      candidate21GroupedFastMask137MultipleMasks
      candidate21GroupedFastMask137MultipleCover
      candidate21GroupedFastMask137MultipleActive
      candidate21GroupedFastMask137MultipleActiveMask (by decide +kernel)
      (by decide +kernel) candidate21GroupedFastMask137MultipleR _
      candidate21GroupedFastMask137MultipleActiveValid r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask137Multiple.cost v = 0 ∨
      candidate21GroupedFastMask137Multiple.cost v < v.val at hv
  simp only [candidate21GroupedFastMask137MultipleR, BitPlane.rangeCheck, ite_eq_left hv]

theorem candidate21GroupedFastMask137_universal :
    Universal candidate21GroupedFastMask137Matrix.toQuadraticForm' := by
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
    have hRep := candidate21GroupedFastMask137Multiple.represents_of_bitplane_initials
        candidate21GroupedFastMask137Coeffs (by decide +kernel)
        candidate21GroupedFastMask137MultiplePoints candidate21GroupedFastMask137MultipleValues
        candidate21GroupedFastMask137MultipleEdges candidate21GroupedFastMask137MultipleStep
        candidate21GroupedFastMask137MultipleStart candidate21GroupedFastMask137MultipleNumbers
        candidate21GroupedFastMask137MultipleSteps (by decide +kernel)
        candidate21GroupedFastMask137MultipleRanges (n := k) hk (by trivial) (by
          apply decide_eq_true
          change (k % 1932) % 4 ≠ 0 ∧ (k % 1932) % 23 ≠ 0
          simpa only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 1932),
            Nat.mod_mod_of_dvd k (by decide : 23 ∣ 1932)] using And.intro hk4 hk23)
    simpa only [heq] using hRep
  · have hRep := candidate21GroupedFastMask137Unit.represents_of_bitplane_initials
        candidate21GroupedFastMask137Coeffs (by decide +kernel)
        candidate21GroupedFastMask137UnitPoints candidate21GroupedFastMask137UnitValues
        candidate21GroupedFastMask137UnitEdges candidate21GroupedFastMask137UnitStep
        candidate21GroupedFastMask137UnitStart candidate21GroupedFastMask137UnitNumbers
        candidate21GroupedFastMask137UnitSteps (by decide +kernel)
        candidate21GroupedFastMask137UnitRanges (n := n) hn (p) (by
          apply decide_eq_true
          change (n % 84) % 4 ≠ 0
          simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 84)] using hn4)
    simpa only [one_mul] using hRep

theorem candidate21GroupedFastMask137_target_universal :
    Universal (candidate21FullUpgradeQuadTarget 137).toQuadraticForm' :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := candidate21FullUpgradeQuadTarget 137) (B :=
      candidate21GroupedFastMask137Matrix) (by decide +kernel)
  rw [he]
  exact candidate21GroupedFastMask137_universal

/-- The integral matrix for the candidate 21 grouped fast mask 140 computation. -/
def candidate21GroupedFastMask140Matrix : ShiftQuaternary :=
  ![![1, 0, -2, -8], ![0, 2, -3, -2], ![0, 0, 5, 7], ![0, 0, 0, 23]]

/-- The packed integer data used for candidate 21 grouped fast mask 140 embedding. -/
def candidate21GroupedFastMask140Embedding : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 102], ![0, 1, 1, 19], ![0, 0, 1, 10], ![0, 0, 0, 23]]

theorem candidate21GroupedFastMask140Embedding_checked :
    matrixSubformCheck candidate21GroupedFastMask140Matrix
        (scaledTernaryPlusMatrix oneTwoThreeCrossTwentyThreeMatrix 1 3151)
        candidate21GroupedFastMask140Embedding =
      true :=
  by decide +kernel

/-- The packed integer data used for candidate 21 grouped fast mask 140 local. -/
abbrev candidate21GroupedFastMask140Local :=
  detFortySixShiftWord7

/-- The packed integer data used for candidate 21 grouped fast mask 140 unit guard. -/
def candidate21GroupedFastMask140UnitGuard (r : Fin 84) : Bool :=
  decide (r.val % 4 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 140 unit masks. -/
def candidate21GroupedFastMask140UnitMasks : List ShiftMaskRow :=
  [⟨0, 0xeea6eeeeaeeeeee6ee6ea⟩, ⟨1, 0x4800004000000800804⟩]
private def candidate21GroupedFastMask140UnitShiftCost (w : ℕ) :=
  3151 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 140 unit. -/
def candidate21GroupedFastMask140UnitRows (r : Fin 84) :=
  ShiftMaskRow.select candidate21GroupedFastMask140UnitMasks r.val
private theorem candidate21GroupedFastMask140UnitCover :
    detFortySixShiftWord7FastUnitRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask140UnitMasks =
      detFortySixShiftWord7FastUnitRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask140UnitGood (r : Fin 84)
    (hr : candidate21GroupedFastMask140UnitGuard r = true) :
    candidate21GroupedFastMask140Local.localGood
        ((r.val : ℤ) - (3151 : ℤ) * (candidate21GroupedFastMask140UnitRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 84) (by decide) detFortySixShiftWord7.localGood
      (detFortySixShiftWord7.localGood_mod (P := 84) (by decide) (by decide))
      detFortySixShiftWord7FastUnitValues candidate21GroupedFastMask140UnitShiftCost
      candidate21GroupedFastMask140UnitMasks candidate21GroupedFastMask140UnitCover
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask140UnitShiftCost,
    candidate21GroupedFastMask140UnitRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 140 unit. -/
def candidate21GroupedFastMask140Unit :
    NaturalShiftCase candidate21GroupedFastMask140Matrix oneTwoThreeCrossTwentyThreeMatrix
      1 3151 84
    where
  period_pos := by decide
  change := candidate21GroupedFastMask140Embedding
  change_checked := candidate21GroupedFastMask140Embedding_checked
  rows := candidate21GroupedFastMask140UnitRows
  guard := candidate21GroupedFastMask140UnitGuard
  allowed := fun k ↦ k % 23 ≠ 0
  good := candidate21GroupedFastMask140Local.localGood
  good_mod :=
    candidate21GroupedFastMask140Local.localGood_mod (P := 84) (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [one_mul, oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask140Local.represents_unit_of_multiple_shift (c := 3151)
        (w := w) (by decide) h hg
  rows_checked := candidate21GroupedFastMask140UnitGood

/-- The packed integer data used for candidate 21 grouped fast mask 140 multiple guard. -/
def candidate21GroupedFastMask140MultipleGuard (r : Fin 1932) : Bool :=
  decide (r.val % 4 ≠ 0 ∧ r.val % 23 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 140 multiple masks. -/
def candidate21GroupedFastMask140MultipleMasks : List ShiftMaskRow :=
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
      freelyPackedNat%[0x400a2680044400288a00400400a2280,
        0x044400288200400440a2220044020208a00000400a2680004400288a00402400,
        0xa2280040400288a40400440222a0044400288a20420400a2280044400288a004,
        0x00400a228004044028824040040022280044420208a00020000a268004440028,
        0x0a00400400a2280044440288a00400440a62a0044400288a00400000a2280044,
        0x400280a00400400a2280040400288a4040040026200044000288a00420400a22,
        0x80004400288a00402400a2280044440288a00400400a2200044000288a204000,
        0x00a2280004400280a00402400a2280044400288200400400a6280044420208a2]⟩,
    ⟨2,
      freelyPackedNat%[0xc08000c0000282000600200e08000c00002,
        0x82000204000a08000c0008282000404000e08400c0000282000600000e08000c,
        0x0000280000204000e0802080000082000604000e08400c0000282000604200e0,
        0x8000c0000282000604000a08020c0000282000604000e08040c0000282000600,
        0x000e08000c0004282000204000e08000c0000282000604000c08440c00002820,
        0x00604000e08000c0004282000604000e08020c0008282000404000c08000c000,
        0x0282000604000e08000c0000280000604000e0800080008082000404000e0800,
        0x0c0000282000604200e08000c0004280000604000a0800080000082000604000]⟩,
    ⟨3,
      freelyPackedNat%[0x24000000000000000000000000000040000,
        0x2000040008000000000000000040008000040000000000040000000000000000,
        0x4000020000400000020000480002000000000000000000000000000004000000,
        0x0000000000000000000800000000800000000000800004000000000000000040,
        0x0000000000000002000040000000000000000000000000000200000000000000,
        0x0000000000000000000000000000000000000080000000400000002000000000,
        0x0004000000000000000000000000000000000200004000020004000000000000,
        0x0000000040000000000000000000000000000008002000040000200000008000]⟩,
    ⟨4,
      freelyPackedNat%[0x80020000040200080400000800200000,
        0x4020008040000480020000040000080400000800000000402000804000008002,
        0x0000040600080000000800200000402000804000008000000004020008040000,
        0x0800200000402000800000008002000000000008240000080020000040200080,
        0xc000008002400004020008040000080020000000200082400000800000000402,
        0x00080c0000080020000040600080000004800200000402000804000008002000,
        0x0040200080400000800200000402000804000048002000000020008240000080,
        0x020000040200080c000008002000004020008040000080020000040000080400]⟩,
    ⟨5,
      freelyPackedNat%[0x200000000000000000000000000000400000000,
        0x0000002000000400000000000000000000000000000000000000000000000000,
        0x0000000000004000004000000000000000020000000000000000000000000000,
        0x0000000000000000002000000000000000000000000000000000000000000000,
        0x0000000000000000000000020000000000000000000000000000000000000000,
        0x0000000000040000000000000020000000000000000000000000000000000000,
        0x0000000000000000400000000000000202000000000000000000000200000000]⟩,
    ⟨6,
      freelyPackedNat%[0x4000000000000000,
        0x0000000000000000000000000000000000000000200000000000040000000000,
        0x0000000000000000000000000000000000000000000002000000000000000000,
        0x0000000000000000000000000000000004000000000000000000000000000004,
        0x0000000000000000000000000000000000000040000000000000000200000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000040000000000000000000000000000000000000004000000000000004,
        0x0000000000000000000000000000000000000000000000000000000000000000]⟩,
    ⟨7,
      freelyPackedNat%[
        0x40000000000000000200000000000000000000000000000000000,
        3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000400000000000000000002000000000000000,
        0x0000000000000000000000000000000000000000000000000000020000000000,
        0x0000000000000000000000000000000000000000040000000000000000000000
  ]⟩,
    ⟨8,
      freelyPackedNat%[
        0x4000000000000000000000000000000000000000000,
        4 × 0x0000000000000000000000000000000000000000000000000000000000000000
  ]⟩]
private def candidate21GroupedFastMask140MultipleShiftCost (w : ℕ) :=
  137 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 140 multiple. -/
def candidate21GroupedFastMask140MultipleRows (r : Fin 1932) :=
  ShiftMaskRow.select candidate21GroupedFastMask140MultipleMasks r.val
private theorem candidate21GroupedFastMask140MultipleCover :
    detFortySixShiftWord7FastMultipleRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask140MultipleMasks =
      detFortySixShiftWord7FastMultipleRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask140MultipleGood (r : Fin 1932)
    (hr : candidate21GroupedFastMask140MultipleGuard r = true) :
    candidate21GroupedFastMask140Local.quotientGood
        ((r.val : ℤ) -
          (137 : ℤ) * (candidate21GroupedFastMask140MultipleRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 1932) (by decide) detFortySixShiftWord7.quotientGood
      (detFortySixShiftWord7.quotientGood_mod (P := 1932) (by decide) (by decide)
        (by decide))
      detFortySixShiftWord7FastMultipleValues
      candidate21GroupedFastMask140MultipleShiftCost
      candidate21GroupedFastMask140MultipleMasks
      candidate21GroupedFastMask140MultipleCover (by decide +kernel) r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask140MultipleShiftCost,
    candidate21GroupedFastMask140MultipleRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 140 multiple. -/
def candidate21GroupedFastMask140Multiple :
    NaturalShiftCase candidate21GroupedFastMask140Matrix oneTwoThreeCrossTwentyThreeMatrix
      23 137 1932
    where
  period_pos := by decide
  change := candidate21GroupedFastMask140Embedding
  change_checked := candidate21GroupedFastMask140Embedding_checked
  rows := candidate21GroupedFastMask140MultipleRows
  guard := candidate21GroupedFastMask140MultipleGuard
  allowed := fun _ ↦ True
  good := candidate21GroupedFastMask140Local.quotientGood
  good_mod :=
    candidate21GroupedFastMask140Local.quotientGood_mod (P := 1932) (by decide)
      (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask140Local.represents_quotient hg
  rows_checked := candidate21GroupedFastMask140MultipleGood

private def candidate21GroupedFastMask140Coeffs : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 23, 0, -2, -8, -3, -2, 7⟩

private def candidate21GroupedFastMask140UnitPoints : BitPlane.Vector :=
  ⟨⟨[29495323812610870232665771022733154724805587834217116409481012970700,
        50613204681840923033957668959712564545335437914311166093459813067310,
        6339499956133042955375724889301405255265402643517145876093041491470,
        15040735712833163695461918117452078191879575260809723344476736773516,
        33203313717053652761982712292894488324400548757863485772205637520736,
        42192053133027139863505031695569131181878483456889811813211000340480],
      [75557863725914323419136]⟩,
    ⟨[10110189109283909474491089011036597343151911887288217908719582052352,
        38755609704113786225948856691686232257846225412477957174607167226892,
        11795032916394705569586420336376057223201359849161181479985650074632,
        221763727311992363432284436749961224087698066744299301844680704,
        26960563731371901256031949733861703970789367459011320420661356527616,
        10109980000184602804567514494375912284677147694550114911235260547072],
      [14314380412300140618920707528715947346116844485621801269467521612595,
        1588735569279317175610410624436049471995047102658949778460735732640,
        894435940230797908398840257761068682992933114605456753627461970418,
        14676287739202338884189844217308258545753613141561298280632600772752,
        14742184626035563040562603632834533816649544150223567035278115779072,
        421249166876518158186493507550152941290710391938487396668576628736]⟩,
    ⟨[39829429895973108181734641210063854553862451726291629669732322253964,
        211447335864138265707859418327862392124663988853237716814737709188,
        3581559883725766407929399558211216660299560952539255081657734316032,
        105312291668557186699345275376376392199953381369998606390693724160,
        12855504354071922204335696738729934645477738064963091034013696],
      [1532495541579512704711326967679527726207494080211976256,
        713623846352979940529142984724747568191373312]⟩,
    ⟨[], [1532495541579512704711326967679527726207494080211976256]⟩⟩
private def candidate21GroupedFastMask140UnitValues : BitPlane.Words :=
  [392318858458813052354345688375796718378012346716675637248,
    53919893334301279589334030174039261347274288845081144962207220498431,
    17973297778100426529778010058013080192695618260442831522045409012394,
    32351936000580767753600418104423552654527086509409729643292998290636,
    38061101177153844415998644861131272107005624600919409173669992880730,
    8182396264458971022900030921904898673045983625384824760769081807724,
    23106645166646839280380736714073285075839525591727559408816031643354,
    15407564386213123623681232134828241219533380942103500865587509648236,
    23964397037292871435942003613739596364168538074410938841953848466544,
    26545178256693642205966527079834629818768561199875853909429098913664,
    26966527078638087667871259752094025989005351284224286909411882950656,
    53913311316464265733144279932958234045233501605309016425721600409600]
private def candidate21GroupedFastMask140UnitEdges : ℕ :=
  26959946666954480365434754065457045909687129453633735454240467320831
private def candidate21GroupedFastMask140UnitStep : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate21GroupedFastMask140UnitStartPacked : Array ℕ :=
  #[1863514577692920851763749985026536397653597885186801926144,
    2542284952632491038135071883081913211681767424, 227278064968246984571879424]
private def candidate21GroupedFastMask140UnitStart (r : Fin 84) : ℕ :=
  ((candidate21GroupedFastMask140UnitStartPacked.getD (r.val / 32) 0) >>>
      (8 * (r.val % 32))) %
    256

private theorem candidate21GroupedFastMask140UnitNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask140Coeffs
            candidate21GroupedFastMask140UnitPoints).check
        ⟨candidate21GroupedFastMask140UnitValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask140UnitSteps :
    BitPlane.stepCheck candidate21GroupedFastMask140UnitValues
        candidate21GroupedFastMask140UnitEdges candidate21GroupedFastMask140UnitStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask140UnitActive : List ℕ :=
  [2, 11, 23, 50, 71, 74]
private def candidate21GroupedFastMask140UnitActiveMask : ℕ :=
  0x4800004000000800804
private def candidate21GroupedFastMask140UnitR (r : Fin 84) :=
  BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask140Unit.cost r) r.val
    (candidate21GroupedFastMask140UnitStart r) candidate21GroupedFastMask140UnitEdges
    candidate21GroupedFastMask140UnitValues
private theorem candidate21GroupedFastMask140UnitRanges (r : Fin 84)
    (hg : candidate21GroupedFastMask140Unit.guard r = true) :
    BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask140Unit.cost r) r.val
        (candidate21GroupedFastMask140UnitStart r) candidate21GroupedFastMask140UnitEdges
        candidate21GroupedFastMask140UnitValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask140UnitShiftCost
      candidate21GroupedFastMask140UnitMasks candidate21GroupedFastMask140UnitCover
      candidate21GroupedFastMask140UnitActive candidate21GroupedFastMask140UnitActiveMask
      (by decide +kernel) (by decide +kernel) candidate21GroupedFastMask140UnitR _
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask140Unit.cost v = 0 ∨
      candidate21GroupedFastMask140Unit.cost v < v.val at hv
  simp only [candidate21GroupedFastMask140UnitR, BitPlane.rangeCheck, ite_eq_left hv]

private def candidate21GroupedFastMask140MultiplePoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0xff86a605c8780dc6974,
          0x0d1823ef08193021eb80acb183ed8611a6b0bf48a238289415620e2f8f13b044],
        freelyPackedNat%[0x2f61b44ec0cd14dd6a62,
          0x8c7b154896c44dab96c1eb04d9e8e599287ac41d44553adea7d5fa3c3070a36c],
        freelyPackedNat%[0x35e21e45eaba176e981a,
          0xc1ffb8edf1183ade8b822345d0b07f91395cb8bc2db85c5a7830ba0279aa0fde],
        freelyPackedNat%[0x3e91715a180693ac810c,
          0xd71765abcded66ba8fdd95cbed7b17d47d6e4d37e7cd99148a2de94231d4abb0],
        freelyPackedNat%[0x262380caa7d96125c030,
          0x7c7326f6811f5b8480f297a3e7cbfca7140342beaee9f77a0d03ac325dcc7000],
        freelyPackedNat%[0x27a32ffce0deefd3b960,
          0x831e048e855ff9a7368c48ce082514a4154373b667b9cd36b67c534d00010000],
        freelyPackedNat%[0x19cc9061130301089ac2,
          0x031e265e87fdfd5b9f5fff33e7cae35a60bc8048994422024082041080200410],
        freelyPackedNat%[0x3f7fab5ccefecff6e89e,
          0x7ce6d98030400480040000440000000082000888884822104880041080200410],
        freelyPackedNat%[0x4002000000000100,
          0x0000000000800040180000000000000101001000000000000000180000000000]],
      [115792089237316195423570985008687907853269984665640566457327669981794944417793,
        18446744623465365504,
        freelyPackedNat%[0x400,
          0x0000000000000000000000000000000000000000000000000000008000000000]]⟩,
    ⟨[freelyPackedNat%[0x60118288214a4902000,
          0x00400142040000104104c04a0081412062842042805500088609100807092014],
        freelyPackedNat%[0x24805020190002806000,
          0x1000010201400320401000201000014b20900048a0980000000010502e412420],
        freelyPackedNat%[0x27834818931406904100,
          0x300001620440a134600072221080414220906410c04400008608084022090410],
        freelyPackedNat%[0x50a1018103424101000,
          0x004000020441421460144020000041484210609a008900000209004818010440],
        freelyPackedNat%[0x238200381b2024105000,
          0x10000140050183100100200200010069428044c3200c00008401084026000000],
        freelyPackedNat%[0x278300309104a0004000,
          0x200000620440a0300110b2000001012002002401401000080000180000000400],
        freelyPackedNat%[0x1804820092020001100,
          0x0000006000000204600000281000000102000080000800000000000000000000],
        freelyPackedNat%[0x1000100000000100,
          0x0000000000000020000000400000000002800000000000000000100000010000]],
      [freelyPackedNat%[0x1030804040c841258496,
          0xcb177e84ca0800cb1e030805073a1e101961820410022c01016000228020c80b],
        freelyPackedNat%[0x642486204a0805841e,
          0x031fee14f88204810482048184003e00186b0a041c023f9408d622a340a0490a],
        freelyPackedNat%[0x8042100440301680e09,
          0x0d1e4c94428a10cb904b010543501c94906803001e027cd040c26706c0321188],
        freelyPackedNat%[0x3006c04040402c8a96,
          0x898d1001b81404889a4209908502ba840d611924092204217886802380204a00],
        freelyPackedNat%[0x106080c2444108478c6f,
          0xc292a694aaae1c420821011544008a10080898200a20e80478d0a420c0128000],
        freelyPackedNat%[0x34008040030829867f,
          0x8895dc85401000899043049422201c841d431b00000212c14180008080200000],
        freelyPackedNat%[0x10a3c4040301090ea3,
          0x030922994a22048010a000040814000000000800000000100800000000000000],
        freelyPackedNat%[0x84812000100000c0,
          0x8004000180000080000000800020000080000000010000020002000000000000]]⟩,
    ⟨[freelyPackedNat%[0x63002800600004002,
          0x000800410c000604020001e42000050000080000205800908c00004188000200],
        14134776518227074636666520310100531893300018728768237602439812081482989568,
        freelyPackedNat%[0x20000000000,
          0x0000028000000200000000060000000000000000001c00000400000008002000],
        freelyPackedNat%[0x1000020000000000,
          0x00080ac008000400000000c20000010000080000000400000800000000000000],
        freelyPackedNat%[0x20000000000,
          0x0000008000000000000000820000040000000000000400000000004008000000],
        3618559728073498607106830771152171157353821405351622026971921717724054552576],
      [freelyPackedNat%[0x2fb949797df1b69fbddd,
          0x37f7e536d15bf971e1b4fa19d7adf27feeb7feffc283bc6d53ed7dba777dd47d],
        freelyPackedNat%[0xc14a341800cd411228,
          0x2000140c0244803244a94c0088520281101049180d20602500128284400a409a],
        freelyPackedNat%[0x80000000000240000,
          0x0010400041000001010000000084000880020004000000000000000000010000]]⟩,
    ⟨[freelyPackedNat%[0x80000000000080,
          0x0004000100800040100000000000000002000000000000000000000000000000],
        freelyPackedNat%[0x8000000000000100,
          0x0004000000000080000000000000000000000000000000000000100000000000],
        196159429230833773869868419475239575503198607639501078528],
      [freelyPackedNat%[0x3fff6f7ffdfffffffe7f,
          0xf7f3f53ef77ff937e7ffff19fffffafffdf7ffffffe3ff7ff3ffefbff7ffdfff]]⟩⟩
private def candidate21GroupedFastMask140MultipleValues : BitPlane.Words :=
  [freelyPackedNat%[0x36360df761acdbb6321c,
      0xf9b0b3d63beecf075f7b9b017bbb2ede33eae2f1dd92fb636df4e17af7c5afa7],
    freelyPackedNat%[0x1dddf7ebdefb75ebedeb,
      0xceef5febeef97efafec77efec77edd35ffdd9deff27d87dfff2b5fc5debff95b],
    freelyPackedNat%[0x1f60b75e0add80fc8aa9,
      0x6705179c8abf82aad5913653eee94484ad5bd75444b81255579aeb374d52a329],
    freelyPackedNat%[0x2000277ff71200ff3cd6,
      0x98099d1effc214c2e7bb6d8b55842d232a51464557215b5e66f32d99b4eb34b0],
    freelyPackedNat%[0x8c965d571aeda498645,
      0x8c445b97b3aecbac92c9e2bf0d62e065690f51e3cd177511be525ba85d64f2b3],
    freelyPackedNat%[0x3171597a640f1d713881,
      0xe2719c26c130f2ce1a92b22d96b275bb8a4e659a542a66263b43edf5b808fa3e],
    freelyPackedNat%[0x241b6893dd1476522cf5,
      0x28a6f6d524349afba3fd0c2606f3fecc1f8859df5a33b8c0dc649121d27c9cfa],
    freelyPackedNat%[0x9b2fae08267eac4847,
      0xb2fae1a88874f95c4820307226e378f7556feaab2a88629554fad5d56351db2c],
    freelyPackedNat%[0x1a01098e5f3de9d31828,
      0x8026e14dadff61c3874fc707c92440891b0c648bcbf45217a0fd0de9fc7e1fc0],
    freelyPackedNat%[0x12d24d3771bab36560b1,
      0xc344c688cea745930b8e07bc0e0780f19e7077c37d485f05b78209ee805ee410],
    freelyPackedNat%[0x23e3317a6e3d3d79f783,
      0x7c7d077070787a43f80ff8840fd800ff61006f7409487de8008205ff7f800410],
    freelyPackedNat%[0x3c03fe027fc03e81fe7c,
      0x007bf801ff007f3c180fff7bf00000fefcff800009487fffff7de20000000410],
    freelyPackedNat%[0x103bfbf90023efe8942,
      0x807dff7e80407b5ff3f00044002000ff7d7ff7777fffa2124882141080210000],
    freelyPackedNat%[0x3efc808210023fff773d,
      0x7f84000180c07f3ff7ffff3bffdfff01030010000948221248820c1080210410],
    freelyPackedNat%[0x100c0c000003eff77bd,
      0x7ff9ff7eff7f84a0040000440020000181801888800000000000080000000000],
    freelyPackedNat%[0x3effbfbdeffdc0000080,
      0x0004000180c004600c0000c40020000080800888894822124882041080210410],
    freelyPackedNat%[0x100c0c21002010088c2,
      0x8006008100800040080000800000000101001000000000000000080000000000],
    freelyPackedNat%[0x100,
      0x0000000000000080100000000000000002000000000000000000100000000000]]
private def candidate21GroupedFastMask140MultipleEdges : ℕ :=
  freelyPackedNat%[0x8060610801008044e1,
    0x40030040c06002700e00006200100000c1c00c4444a4110924410e0840108208]
private def candidate21GroupedFastMask140MultipleStep : List Bool :=
  [false, false, true, false, true, false, false, true, true, false, true, true, false,
    true, false, true]

private def candidate21GroupedFastMask140MultipleStartPacked : Array ℕ :=
  #[freelyPackedNat%[0x38000,
      0x0000001a000003016000480010000381800000280c0000010000200000000000],
    freelyPackedNat%[0xe800380,
      0x00006c34000000032000c0000000000002e000b05000000004c2400000441e00],
    637198986516841080624585488580063132757483770558292825846042789778145950720,
    freelyPackedNat%[0xfc7a0,
      0x0000f07400000000000000e470001b0006a001a0cc0000190c00000178005c00],
    freelyPackedNat%[0x25928900,
      0x00000000000000000000000000000011c0000000008c002290c0000001088000],
    freelyPackedNat%[0x148000,
      0x0000000000289409e00000000000270000000260000000000000000000000000],
    freelyPackedNat%[0x184c00,
      0x000000bc0000000000000000000000174b8002d00000000016400002b954a800],
    1487028160723227810116060871133836547887963556685405003905886517934420393984,
    freelyPackedNat%[0x1c8000,
      0x0000000000000000000389c0de00000000000370000000368000000001a80000],
    freelyPackedNat%[0x409f8000,
      0x000000fa0000000f800001ec0000000000000001e8ec003a8000000001d0e600],
    27615735597280446512990107337931447541490555896032311057408132096,
    freelyPackedNat%[0x23c000,
      0x000238000000000000000000000046a31160000001140044a200000438000000],
    freelyPackedNat%[0x1300,
      0x04ba580000000012800000012600000000000000000000002492200480000000],
    freelyPackedNat%[0x4e000000,
      0x00000000000000000004da693200000000000000000000000000000000000000],
    freelyPackedNat%[0x54294000,
      0x00029000000028c00000028400000000000005027d3c000000000004e8000000],
    9489937292151021535384361462515306088444840552107586151244951410266624,
    freelyPackedNat%[0x5a800000,
      0x05a000000000000000000000000059ac96200000000000000000000000000000],
    freelyPackedNat%[0x1720,
      0x05c0000000000000000002dc0000000000000000000000000016c00000000000],
    1116587250920809829507615671587055085297537143275520,
    5383362190400125269238356094834082529927614744590893391899758518320758784,
    41137613933030151053874246237769741750553106346195260740357586944,
    17439471304698096252501630710601589297664,
    619583158123513659531597333242410158228105399189372928,
    628562624183274727061173499833871022425177052585918464,
    262443288328500618278614443520,
    11700616853543377670885484557174646592988627317217989603072494358604288,
    freelyPackedNat%[0x1ba0,
      0x00000000000000000000000000006e000000000001b600003680000000000000],
    freelyPackedNat%[0x1c20,
      0x0000000000000000000000000000000000000000000000003780000000000000],
    143244517825789922369127462207488,
    12509415253738363539617862072356868744135591316981064698306509102907392,
    12725094921302712083298509809163538603000035065618576095819983173046784,
    freelyPackedNat%[0x77bb8000,
      0x0000000000000000000000000000000000000000000000768000000000000000],
    freelyPackedNat%[0x3d8000,
      0x000000000000001ea000000000000000000000000000007a3cc0000003c00000],
    193805516080063768583429998441536700597160224347827065585664,
    freelyPackedNat%[0x7e001f60,
      0x0003e80000000000000000000000000000000003e400000000000007c0000000],
    7067388259113537318333192903138985641820413897939565753860541968868704256,
    freelyPackedNat%[0x82000000,
      0x0000000000000000000000020600810000000000000000000000000000000000],
    freelyPackedNat%[0x86000000,
      0x0000000000004280000848000000000000000004140000000000000000000000],
    109271787009611338736876436034257578585589807753743959081353216,
    3872928765994218450446588121628477386739204607307517010365403209165489307648,
    3901198319030672599719922489292165146940294468354682647443828113979901739008,
    1625189820711964045042498203725410784361959775010816,
    57798347575907362230693292537326936488193177887724455779605938176,
    58209723715237663741232058822873142039925955414697711605615951872,
    24245118643116865521765450771875158294528,
    859035586383808793650089056234645968171348136797667328,
    868015052443569861179532852373586125223570626872082432,
    363954371549912109841441244672, 12892618317900516503700337126374833995795968,
    freelyPackedNat%[0x25c0,
      0x0000000000000000000000000000968000000004ac0000004a80000004a40000],
    freelyPackedNat%[0x2600,
      0x0000000000000000000000000000000000000000000000004bc0000000000000],
    193950541834919098428995590422528,
    16823006720301999231872217414300300881976133504476055465586848497926144,
    16930846506970601791050885474648328063044126697355479518133067318558720,
    freelyPackedNat%[0x500000,
      0x0000000000000000000004f40000000000000004f000009d8000000000000000],
    freelyPackedNat%[0x50c000,
      0x0000000000000028400000000000000000000000000000a08000000000000000],
    254222620283160570935349471639910489852145395500793397772288,
    freelyPackedNat%[0x51c000,
      0x0005180000000000000000000000000000000000000000000000000a28000000],
    9137912163150706454563620529588690442779354273028551145702342166918987776,
    freelyPackedNat%[0xa6800000,
      0x0000000000000000000000029800000000000000000000000000000000000000],
    0]
private def candidate21GroupedFastMask140MultipleStart (r : Fin 1932) : ℕ :=
  ((candidate21GroupedFastMask140MultipleStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask140MultipleNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask140Coeffs
            candidate21GroupedFastMask140MultiplePoints).check
        ⟨candidate21GroupedFastMask140MultipleValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask140MultipleSteps :
    BitPlane.stepCheck candidate21GroupedFastMask140MultipleValues
        candidate21GroupedFastMask140MultipleEdges
        candidate21GroupedFastMask140MultipleStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask140MultipleActivePart0 : List ℕ :=
  [1, 5, 7, 10, 11, 14, 15, 17, 19, 21, 22, 25, 30, 33, 34, 37, 38, 42, 43, 45, 51, 53,
    57, 58, 61, 63, 65, 66, 67, 74, 79, 83, 85, 86, 89, 90, 91, 97, 99, 102, 103, 106,
    107, 109, 111, 113, 114, 121, 122, 125, 126, 129, 130, 134, 135, 137, 142, 157, 158,
    159, 171, 175, 181, 182]
private def candidate21GroupedFastMask140MultipleActivePart1 : List ℕ :=
  [183, 190, 193, 194, 195, 198, 203, 205, 206, 217, 221, 222, 226, 227, 229, 249, 250,
    251, 258, 263, 267, 273, 274, 275, 286, 289, 290, 295, 297, 298, 306, 309, 313, 318,
    319, 321, 327, 341, 342, 343, 355, 358, 359, 361, 365, 366, 367, 378, 382, 387, 389,
    390, 401, 405, 410, 411, 413, 433, 434, 435, 447, 451, 457, 458]
private def candidate21GroupedFastMask140MultipleActivePart2 : List ℕ :=
  [459, 466, 470, 474, 478, 479, 481, 482, 493, 497, 498, 502, 503, 505, 525, 526, 527,
    539, 543, 549, 562, 571, 573, 582, 585, 594, 615, 617, 631, 634, 654, 663, 673, 677,
    678, 686, 709, 723, 746, 747, 755, 769, 778, 801, 815, 825, 838, 841, 847, 861, 870,
    893, 907, 930, 939, 942, 949, 953, 961, 962, 982, 985, 999, 1022]
private def candidate21GroupedFastMask140MultipleActivePart3 : List ℕ :=
  [1023, 1026, 1030, 1031, 1045, 1054, 1077, 1091, 1098, 1114, 1117, 1119, 1123, 1137,
    1146, 1167, 1169, 1183, 1194, 1203, 1206, 1215, 1229, 1230, 1238, 1261, 1275, 1298,
    1307, 1321, 1330, 1353, 1367, 1390, 1399, 1413, 1422, 1445, 1459, 1482, 1491, 1505,
    1506, 1509, 1514, 1537, 1551, 1570, 1574, 1578, 1583, 1597, 1606, 1629, 1643, 1666,
    1675, 1677, 1689, 1698, 1721, 1735, 1738, 1746]
private def candidate21GroupedFastMask140MultipleActivePart4 : List ℕ :=
  [1758, 1767, 1781, 1790, 1813, 1827, 1850, 1854, 1859, 1873, 1882, 1905, 1919]
private def candidate21GroupedFastMask140MultipleActive : List ℕ :=
  candidate21GroupedFastMask140MultipleActivePart0 ++
          candidate21GroupedFastMask140MultipleActivePart1 ++
        candidate21GroupedFastMask140MultipleActivePart2 ++
      candidate21GroupedFastMask140MultipleActivePart3 ++
    candidate21GroupedFastMask140MultipleActivePart4
private def candidate21GroupedFastMask140MultipleActiveMask : ℕ :=
  freelyPackedNat%[0x80020000040200084400000800200000,
    0x4020008040040480020000040200280400000800200000402000844400008002,
    0x0000042600080400000800200000402000804000008002000004020008040000,
    0x0800200000406000804804008002800004020008a400040800200000402000c4,
    0xc000008002400006022048040000080020000040200082400200800200000402,
    0x00080c000008002000004062008040000480028000040240280400208800e000,
    0x02c62006c4440e08800e00002c2200684400e2c800e00082c2240686400e0884,
    0x0e00002c6200684e40e08800e00042c66606acca0e68840ea6282c66426acca2]
private def candidate21GroupedFastMask140MultipleR (r : Fin 1932) :=
  BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask140Multiple.cost r) r.val
    (candidate21GroupedFastMask140MultipleStart r)
    candidate21GroupedFastMask140MultipleEdges candidate21GroupedFastMask140MultipleValues
private def candidate21GroupedFastMask140MultipleActiveTest (i : ℕ) : Bool :=
  if h : i < 1932 then candidate21GroupedFastMask140MultipleR ⟨i, h⟩ else true
private theorem candidate21GroupedFastMask140MultipleActivePart0Valid :
    candidate21GroupedFastMask140MultipleActivePart0.all
        candidate21GroupedFastMask140MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask140MultipleActivePart1Valid :
    candidate21GroupedFastMask140MultipleActivePart1.all
        candidate21GroupedFastMask140MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask140MultipleActivePart2Valid :
    candidate21GroupedFastMask140MultipleActivePart2.all
        candidate21GroupedFastMask140MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask140MultipleActivePart3Valid :
    candidate21GroupedFastMask140MultipleActivePart3.all
        candidate21GroupedFastMask140MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask140MultipleActivePart4Valid :
    candidate21GroupedFastMask140MultipleActivePart4.all
        candidate21GroupedFastMask140MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask140MultipleActiveValid :
    candidate21GroupedFastMask140MultipleActive.all
        candidate21GroupedFastMask140MultipleActiveTest =
      true :=
  by
  simp only [candidate21GroupedFastMask140MultipleActive, List.all_append,
    candidate21GroupedFastMask140MultipleActivePart0Valid,
    candidate21GroupedFastMask140MultipleActivePart1Valid,
    candidate21GroupedFastMask140MultipleActivePart2Valid,
    candidate21GroupedFastMask140MultipleActivePart3Valid,
    candidate21GroupedFastMask140MultipleActivePart4Valid, Bool.true_and]
private theorem candidate21GroupedFastMask140MultipleRanges (r : Fin 1932)
    (hg : candidate21GroupedFastMask140Multiple.guard r = true) :
    BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask140Multiple.cost r) r.val
        (candidate21GroupedFastMask140MultipleStart r)
        candidate21GroupedFastMask140MultipleEdges
        candidate21GroupedFastMask140MultipleValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask140MultipleShiftCost
      candidate21GroupedFastMask140MultipleMasks
      candidate21GroupedFastMask140MultipleCover
      candidate21GroupedFastMask140MultipleActive
      candidate21GroupedFastMask140MultipleActiveMask (by decide +kernel)
      (by decide +kernel) candidate21GroupedFastMask140MultipleR _
      candidate21GroupedFastMask140MultipleActiveValid r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask140Multiple.cost v = 0 ∨
      candidate21GroupedFastMask140Multiple.cost v < v.val at hv
  simp only [candidate21GroupedFastMask140MultipleR, BitPlane.rangeCheck, ite_eq_left hv]

theorem candidate21GroupedFastMask140_universal :
    Universal candidate21GroupedFastMask140Matrix.toQuadraticForm' := by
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
    have hRep := candidate21GroupedFastMask140Multiple.represents_of_bitplane_initials
        candidate21GroupedFastMask140Coeffs (by decide +kernel)
        candidate21GroupedFastMask140MultiplePoints candidate21GroupedFastMask140MultipleValues
        candidate21GroupedFastMask140MultipleEdges candidate21GroupedFastMask140MultipleStep
        candidate21GroupedFastMask140MultipleStart candidate21GroupedFastMask140MultipleNumbers
        candidate21GroupedFastMask140MultipleSteps (by decide +kernel)
        candidate21GroupedFastMask140MultipleRanges (n := k) hk (by trivial) (by
          apply decide_eq_true
          change (k % 1932) % 4 ≠ 0 ∧ (k % 1932) % 23 ≠ 0
          simpa only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 1932),
            Nat.mod_mod_of_dvd k (by decide : 23 ∣ 1932)] using And.intro hk4 hk23)
    simpa only [heq] using hRep
  · have hRep := candidate21GroupedFastMask140Unit.represents_of_bitplane_initials
        candidate21GroupedFastMask140Coeffs (by decide +kernel)
        candidate21GroupedFastMask140UnitPoints candidate21GroupedFastMask140UnitValues
        candidate21GroupedFastMask140UnitEdges candidate21GroupedFastMask140UnitStep
        candidate21GroupedFastMask140UnitStart candidate21GroupedFastMask140UnitNumbers
        candidate21GroupedFastMask140UnitSteps (by decide +kernel)
        candidate21GroupedFastMask140UnitRanges (n := n) hn (p) (by
          apply decide_eq_true
          change (n % 84) % 4 ≠ 0
          simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 84)] using hn4)
    simpa only [one_mul] using hRep

theorem candidate21GroupedFastMask140_target_universal :
    Universal (candidate21FullUpgradeQuadTarget 140).toQuadraticForm' :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := candidate21FullUpgradeQuadTarget 140) (B :=
      candidate21GroupedFastMask140Matrix) (by decide +kernel)
  rw [he]
  exact candidate21GroupedFastMask140_universal

/-- The integral matrix for the candidate 21 grouped fast mask 145 computation. -/
def candidate21GroupedFastMask145Matrix : ShiftQuaternary :=
  ![![1, 0, -2, -8], ![0, 2, -3, -1], ![0, 0, 5, 6], ![0, 0, 0, 23]]

/-- The packed integer data used for candidate 21 grouped fast mask 145 embedding. -/
def candidate21GroupedFastMask145Embedding : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 103], ![0, 1, 1, 14], ![0, 0, 1, 11], ![0, 0, 0, 23]]

theorem candidate21GroupedFastMask145Embedding_checked :
    matrixSubformCheck candidate21GroupedFastMask145Matrix
        (scaledTernaryPlusMatrix oneTwoThreeCrossTwentyThreeMatrix 1 3289)
        candidate21GroupedFastMask145Embedding =
      true :=
  by decide +kernel

/-- The packed integer data used for candidate 21 grouped fast mask 145 local. -/
abbrev candidate21GroupedFastMask145Local :=
  detFortySixShiftWord7

/-- The packed integer data used for candidate 21 grouped fast mask 145 unit guard. -/
def candidate21GroupedFastMask145UnitGuard (r : Fin 84) : Bool :=
  decide (r.val % 4 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 145 unit masks. -/
def candidate21GroupedFastMask145UnitMasks : List ShiftMaskRow :=
  [⟨0, 0xeea6eeeeaeeeeee6ee6ea⟩, ⟨1, 0x4800004000000800804⟩]
private def candidate21GroupedFastMask145UnitShiftCost (w : ℕ) :=
  3289 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 145 unit. -/
def candidate21GroupedFastMask145UnitRows (r : Fin 84) :=
  ShiftMaskRow.select candidate21GroupedFastMask145UnitMasks r.val
private theorem candidate21GroupedFastMask145UnitCover :
    detFortySixShiftWord7FastUnitRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask145UnitMasks =
      detFortySixShiftWord7FastUnitRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask145UnitGood (r : Fin 84)
    (hr : candidate21GroupedFastMask145UnitGuard r = true) :
    candidate21GroupedFastMask145Local.localGood
        ((r.val : ℤ) - (3289 : ℤ) * (candidate21GroupedFastMask145UnitRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 84) (by decide) detFortySixShiftWord7.localGood
      (detFortySixShiftWord7.localGood_mod (P := 84) (by decide) (by decide))
      detFortySixShiftWord7FastUnitValues candidate21GroupedFastMask145UnitShiftCost
      candidate21GroupedFastMask145UnitMasks candidate21GroupedFastMask145UnitCover
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask145UnitShiftCost,
    candidate21GroupedFastMask145UnitRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 145 unit. -/
def candidate21GroupedFastMask145Unit :
    NaturalShiftCase candidate21GroupedFastMask145Matrix oneTwoThreeCrossTwentyThreeMatrix
      1 3289 84
    where
  period_pos := by decide
  change := candidate21GroupedFastMask145Embedding
  change_checked := candidate21GroupedFastMask145Embedding_checked
  rows := candidate21GroupedFastMask145UnitRows
  guard := candidate21GroupedFastMask145UnitGuard
  allowed := fun k ↦ k % 23 ≠ 0
  good := candidate21GroupedFastMask145Local.localGood
  good_mod :=
    candidate21GroupedFastMask145Local.localGood_mod (P := 84) (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [one_mul, oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask145Local.represents_unit_of_multiple_shift (c := 3289)
        (w := w) (by decide) h hg
  rows_checked := candidate21GroupedFastMask145UnitGood

/-- The packed integer data used for candidate 21 grouped fast mask 145 multiple guard. -/
def candidate21GroupedFastMask145MultipleGuard (r : Fin 1932) : Bool :=
  decide (r.val % 4 ≠ 0 ∧ r.val % 23 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 145 multiple masks. -/
def candidate21GroupedFastMask145MultipleMasks : List ShiftMaskRow :=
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
      freelyPackedNat%[0x44800088260002440224a80448000882200,
        0x2044022488044c00088020002440024880448400882400024402248c04482008,
        0x82200204402248804480008822000244022488044840088200002440264a8044,
        0x8000882200024402248804480008822000244002688044800088260002440244,
        0x8804480008822002046022488044800088220002440226880448400882000024,
        0x402048804480008822000246022488044c000880200024402248804480008822,
        0x00024402648c04482008822000244022488044c0008802000244022688044800,
        0x088220002440204ac04482008822000246022488044800088220002440024880]⟩,
    ⟨2,
      freelyPackedNat%[0x80084002008200200408420800840020082,
        0x042000084208008440200a004000608420800800020082002004084208008400,
        0x00082042004084208008440200a2040004084228008400200820420040842080,
        0x0840020082042040080208008400200820420060842080084002008200200408,
        0x400800840020082042044080208008440200a204000408420800840020082042,
        0x0040840080084002008204200408420800840020080042004084208008000200,
        0x8204200408420800840000082042044080208008400200800420040842280080,
        0x0020082042004084008008400000820420000842080084002008204200408422]⟩,
    ⟨3,
      freelyPackedNat%[0x4000000000000000000000,
        0x0000000000000000000200000000000000000040000200040000000000000000,
        0x2000000000000004000000000000000000000000020000002000000000000000,
        0x0000000000000000000040000000000000000200000000000000000004000020,
        0x0200000000000000000000000000000000400000000000000000000000200000,
        0x0002002000000000000000000000004000000006000000000000000020400000,
        0x0000000000000000000020000000000000000000000020000000000000000004,
        0x0000000000000200200000000200000000000000000000000400000002000000]⟩,
    ⟨4,
      freelyPackedNat%[0x200000400000c0000080000200000600000,
        0xc0000080000200000200000c0000080000000000600000c00000800002000006,
        0x00000c200008000020002060000080000080000200000600000c000008000020,
        0x0000600000c0000080000200020200000c0000080000202000600000c0000080,
        0x000200000600040c2000080000200000600000c0000080000200000400000c00,
        0x00080000200000600040c0000080000200020600000c00000800000000004000,
        0x00c0000080000200000600000c00000800002000006000008000008000000000,
        0x0600000c0000080000200000600040c000008000020000020000080000080000]⟩,
    ⟨5,
      freelyPackedNat%[0x20000000000000000000000040000,
        0x0000040000000000000000000000000000000000000000000000000000000000,
        0x4000000000000000020000000000400000000000000000000000000000000000,
        0x0000000000000004000000000000000000000000000000000000000000000000,
        0x0000000000400000000000000000000000000000000000000000000200000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000200000000004000000000000000,
        0x0000000000000000000000000000000000040000002000000000040000000000]⟩,
    ⟨6,
      freelyPackedNat%[0x200000000000000040000200002000000200000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000004000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000002000000000002000000000,
        0x0000000000000000000000000000000000000000000000020000000000020000,
        0x0000000000000000000000000000000000000000000000040000000000200000]⟩,
    ⟨7,
      freelyPackedNat%[0x2000000000000000000000000000000000,
        0x0000000000000000004000000000000000000000000000000000000000000000,
        0x0000000000000000000000040000000000000000200000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000002000,
        0x0000000000000000000000000000000004000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000]⟩,
    ⟨8,
      freelyPackedNat%[
        0x200000000000000000000000000000000000000,
        6 × 0x0000000000000000000000000000000000000000000000000000000000000000
  ]⟩]
private def candidate21GroupedFastMask145MultipleShiftCost (w : ℕ) :=
  143 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 145 multiple. -/
def candidate21GroupedFastMask145MultipleRows (r : Fin 1932) :=
  ShiftMaskRow.select candidate21GroupedFastMask145MultipleMasks r.val
private theorem candidate21GroupedFastMask145MultipleCover :
    detFortySixShiftWord7FastMultipleRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask145MultipleMasks =
      detFortySixShiftWord7FastMultipleRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask145MultipleGood (r : Fin 1932)
    (hr : candidate21GroupedFastMask145MultipleGuard r = true) :
    candidate21GroupedFastMask145Local.quotientGood
        ((r.val : ℤ) -
          (143 : ℤ) * (candidate21GroupedFastMask145MultipleRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 1932) (by decide) detFortySixShiftWord7.quotientGood
      (detFortySixShiftWord7.quotientGood_mod (P := 1932) (by decide) (by decide)
        (by decide))
      detFortySixShiftWord7FastMultipleValues
      candidate21GroupedFastMask145MultipleShiftCost
      candidate21GroupedFastMask145MultipleMasks
      candidate21GroupedFastMask145MultipleCover (by decide +kernel) r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask145MultipleShiftCost,
    candidate21GroupedFastMask145MultipleRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 145 multiple. -/
def candidate21GroupedFastMask145Multiple :
    NaturalShiftCase candidate21GroupedFastMask145Matrix oneTwoThreeCrossTwentyThreeMatrix
      23 143 1932
    where
  period_pos := by decide
  change := candidate21GroupedFastMask145Embedding
  change_checked := candidate21GroupedFastMask145Embedding_checked
  rows := candidate21GroupedFastMask145MultipleRows
  guard := candidate21GroupedFastMask145MultipleGuard
  allowed := fun _ ↦ True
  good := candidate21GroupedFastMask145Local.quotientGood
  good_mod :=
    candidate21GroupedFastMask145Local.quotientGood_mod (P := 1932) (by decide)
      (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask145Local.represents_quotient hg
  rows_checked := candidate21GroupedFastMask145MultipleGood

private def candidate21GroupedFastMask145Coeffs : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 23, 0, -2, -8, -3, -1, 6⟩

private def candidate21GroupedFastMask145UnitPoints : BitPlane.Vector :=
  ⟨⟨[70315576566477022057972963878993033013697682879189642747021145418499212,
        81127931571495694264942762672102775567211234828867569275982694759033454,
        30852809364724849358856801694242733324742729971333229080709906322537998,
        35307842072149986212701523871075120997201425088281437446341592598633868,
        44607082010239964092636568345897981572258983377709596011886456563060000,
        49209316591200760053712674502580801523252626655906085790448793109987328],
      [1208925819614629174706176]⟩,
    ⟨[32783402211110890292520392511539792356235489094411959220694296109121536,
        47449857555667297643903491310695778700955528999668134593649192383415308,
        6039056853188202147278052357512456653140946141905275327232060730901512,
        113543028344373823686265376044476366071549761819676755244704727040,
        13803808630457703295594179478371149169648761165465490000425813006483456,
        5176309760093321289416692027810942425800019921044621583215332444602368],
      [7328962771198144704415190529952785622541751179066568399696914617072435,
        56027403385751982650877934666279997153629425436992722545989419379227552,
        55671921975835284924157655436604016263863000122158012524701553154714034,
        7514259322405159121742146774867679842305425120273690274096557209960592,
        7547998528492015039259806680365232130701888158864316009042362011529792,
        55429650347838258904143332873260297963375661855896491922522950139379712]⟩,
    ⟨[75606638881062702607712642553152782731148983017342634727826292990680204,
        55322231810191577588432606388826410188829864062659404337618410283735172,
        29440744047629846401157067620644416339491923777300619349939764121092096,
        53919893334301279589379702100205852063468153996103528806571468390400,
        6582018229284824168619876730229412161135745288369531427020079104],
      [196159429230833773869868419475240784429019348168582627392,
        22835963083295358096932575511191922182123945984]⟩,
    ⟨[], [196159429253669736953163777572173359940211270351243444288]⟩⟩
private def candidate21GroupedFastMask145UnitValues : BitPlane.Words :=
  [200867255532008409033413200427092296565032755370365749821440,
    110427941548649020598956093796432407239217743554726184882600387580788735,
    36809313849549673532985364598810802413072581185311703567405005585164970,
    44171176619580128592901934864320476597758594801079489827802581163625676,
    19487283802714584061905727458532704066150584014399589227235890674948698,
    31796372274694209781023988032830135262069787295919017221854281998308204,
    94651558486795600156437012319722419492962746675867916196294910246500058,
    63102643740123019582457586355098024379188490513456910482195674088004460,
    12269771283026994423358546630829761926736522153166884597312465393884272,
    13591131267352978438181774729534505518846565274064079653836174462033792,
    96627818025824773170534626934226450432316187161222177483593781839126528,
    110424571555516487894532336104692802404575748060651750181920560100933632]
private def candidate21GroupedFastMask145UnitEdges : ℕ :=
  55213970774224076671711677318290164293665774707267934083051682833367039
private def candidate21GroupedFastMask145UnitStep : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate21GroupedFastMask145UnitStartPacked : Array ℕ :=
  #[1961594292308337738698684194764775155424839879144002027520,
    2653788678625144153842750474445155019211669504, 238158397849181805409730560]
private def candidate21GroupedFastMask145UnitStart (r : Fin 84) : ℕ :=
  ((candidate21GroupedFastMask145UnitStartPacked.getD (r.val / 32) 0) >>>
      (8 * (r.val % 32))) %
    256

private theorem candidate21GroupedFastMask145UnitNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask145Coeffs
            candidate21GroupedFastMask145UnitPoints).check
        ⟨candidate21GroupedFastMask145UnitValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask145UnitSteps :
    BitPlane.stepCheck candidate21GroupedFastMask145UnitValues
        candidate21GroupedFastMask145UnitEdges candidate21GroupedFastMask145UnitStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask145UnitActive : List ℕ :=
  [2, 11, 23, 50, 71, 74]
private def candidate21GroupedFastMask145UnitActiveMask : ℕ :=
  0x4800004000000800804
private def candidate21GroupedFastMask145UnitR (r : Fin 84) :=
  BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask145Unit.cost r) r.val
    (candidate21GroupedFastMask145UnitStart r) candidate21GroupedFastMask145UnitEdges
    candidate21GroupedFastMask145UnitValues
private theorem candidate21GroupedFastMask145UnitRanges (r : Fin 84)
    (hg : candidate21GroupedFastMask145Unit.guard r = true) :
    BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask145Unit.cost r) r.val
        (candidate21GroupedFastMask145UnitStart r) candidate21GroupedFastMask145UnitEdges
        candidate21GroupedFastMask145UnitValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask145UnitShiftCost
      candidate21GroupedFastMask145UnitMasks candidate21GroupedFastMask145UnitCover
      candidate21GroupedFastMask145UnitActive candidate21GroupedFastMask145UnitActiveMask
      (by decide +kernel) (by decide +kernel) candidate21GroupedFastMask145UnitR _
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask145Unit.cost v = 0 ∨
      candidate21GroupedFastMask145Unit.cost v < v.val at hv
  simp only [candidate21GroupedFastMask145UnitR, BitPlane.rangeCheck, ite_eq_left hv]

private def candidate21GroupedFastMask145MultiplePoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x12649757f6d7f8df5db830,
          0xebe412c3abdcd573214c5e65eb7c8beeef1f053ec06bc7640bfdda53f9e45b92],
        freelyPackedNat%[0x89cb3b9a1994dbbd25a86,
          0x54e34594379603e7e2414a9375abfeeab0ee5d65935039621944ee5aeea07e80],
        freelyPackedNat%[0x1e5e3e866ba16a72f2857,
          0xfb96bb557f6b72e8839b2763d3a48b4a1bf861ad828a35109022d0c278790302],
        freelyPackedNat%[0xb772523f30c8f2aa23bb3,
          0x4424dfb651338a1722656522787d00d257ae0dcf02f7851501ff134aab97499c],
        freelyPackedNat%[0x4f23e4cfb3c468033ee3,
          0x444b44ad498d6554c08ca950febd9d67a61d496da3a15ab2ee0200dfff0ac200],
        freelyPackedNat%[0x4e8b7a57d37313dde348,
          0xa02c01a4789d670ab372c01400a37244140be92d22fdd7b3397df50000001200],
        freelyPackedNat%[0x1986f50908240839092108,
          0x840c016c78afeb4ff7f7bfe7ff5ccdbbe3741c50dc0228940480020500a00800],
        freelyPackedNat%[0x19f85bff57d76786f6fdf3,
          0x3bd3b8309e4000a000602000000010020a840c50800228040400100500a00a00],
        freelyPackedNat%[0x100102008105000060c,
          0x00004080200000010000c0000000600010000000000000000000000800001000]],
      [freelyPackedNat%[0x400000000000000000000,
          0x0000000000000000080000080000000000000200000000000000000000000061],
        196159429230833773869868419475239575650772560229177491488,
        freelyPackedNat%[0x400000000000000000000,
          0x0000000000000000000000000000000000000200000000000000000000000040],
        11692013098647223345629478661730264157247460343808]⟩,
    ⟨[freelyPackedNat%[0x1a08800010282000800420,
          0x2081401208104a2600444001120010a00337008c001020010800006080004800],
        freelyPackedNat%[0x1888a000102c0040b02020,
          0x700041121882002604c40141100518040034102c011060110008012090004804],
        freelyPackedNat%[0x1880800800040040b00020,
          0x5088410018820a260480004112001800012250a8001020000808014000000800],
        freelyPackedNat%[0x1800200010042040100420,
          0x4081810004b008244484600100000c2003170020011000100008016010000000],
        freelyPackedNat%[0x280a00010242000102021,
          0x10008110081000024400200002050484000410ad011060110800012084000800],
        freelyPackedNat%[0x1008a00010282000002000,
          0x508041021080420844c461410001108400034080000020108000000000000000],
        freelyPackedNat%[0x8a00800280000200400,
          0x4008000200320804000040000000100000000000000000100000000000000000],
        freelyPackedNat%[0x200000800000000000000,
          0x0000000010000000004000000000008000000000010000000000000000000000]],
      [freelyPackedNat%[0x5405b77a450d81f45835a,
          0x09042624234891c131081e3641084152ec000710506b96a01125da196914118b],
        freelyPackedNat%[0x1264746c201dc964cd14c,
          0x07703ac5e10cb591380a0e884872c24824482110a8e583ee161352964a741272],
        freelyPackedNat%[0x4250275ce02542343029c,
          0x03423868a1482000a1111a0a8512e14370c08c024a89984a7551d01820ea8378],
        freelyPackedNat%[0x151be52883013a000110,
          0x88240684e304b040131a188e29d2e30a54c02f10ae838c802556808b03a890e0],
        freelyPackedNat%[0x44341906981058c05c910,
          0x8f520809a1413551a93b96a068a2020950c08f42a0208f841482349c40d52400],
        freelyPackedNat%[0x760a542c001e294a1290,
          0x0b3036e4600c004010091ea285e242500488ae02004e00cc42000a0800201000],
        freelyPackedNat%[0x360182084008a5090300,
          0x8424064921009410080080180000600000800810000000800000120000000200],
        freelyPackedNat%[0x4000c0580008008000000,
          0x000000c000400000800000000000000808000000200000000080000000000000]]⟩,
    ⟨[freelyPackedNat%[0x80801020c0c02000050,
          0x040050210000088402084000000420c020002000000000400800010010021000],
        freelyPackedNat%[0x100000400000050,
          0x0002101000000880000000000000100000100000000004482000000080001000],
        freelyPackedNat%[0x80000800000000,
          0x2402400100000024000800000000008000102000000000800800020010004000],
        freelyPackedNat%[0x1c00000000,
          0x0000600000000000000000000000008000002000000000000000000000000000],
        freelyPackedNat%[0x80001000c0800000040,
          0x04004001000000a400080000000000c000000000000000800000030010000000],
        freelyPackedNat%[0x1400000000,
          0x0000200000000000000000000000000000000000000000000000020000000000]],
      [freelyPackedNat%[0x4461230699282bd4f4884,
          0x88000400d140b44009430abca04a8302c8c08252ea42012245f2b40d09cca3d3],
        freelyPackedNat%[0x1aa1a0601460410090b823,
          0x52fc8d028c0f0502a4b0145710b0003813ab552d55bcf8158201687a66800d28],
        freelyPackedNat%[0x100000000,
          0x0000020000200008000000080200000000000000000200000000000000000000]]⟩,
    ⟨[freelyPackedNat%[0x1800000000000608,
          0x000000c020000001000080000000400000000000000000000000000000000000],
        freelyPackedNat%[0x1000000010000408,
          0x0000000030000001000000000000400000000000000000000000000000000000],
        6153927406289584946845237280900460315468999287518527488],
      [freelyPackedNat%[0x1ff7ffe67ff3e3effff9a7,
          0xdbff8f3ecffff75affb73ffffffbbf3fffffdfffffffff3ff7fffcffefffbfff]]⟩⟩
private def candidate21GroupedFastMask145MultipleValues : BitPlane.Words :=
  [freelyPackedNat%[0x16d5b3dff6d2fd9f6d8831,
      0xbd9e8b0abf7bd56bedfcff2de7c987e3ff177f1fc5ef8f38a9f5dbd1efc55fd7],
    freelyPackedNat%[0x1d7bdfbfbd7dbf7dd777ff,
      0x6f6ff6ff7df5faffd37bfaf35ebe7ddfdcf8eefd3e5b7ee7ff2abf2fbd3ffcab],
    freelyPackedNat%[0x1f88d76ae07b4849f8153b,
      0xf027dd5029af007eba24aa55dd6d286a96ad5aaa54d2aab59b99eaba9a534999],
    freelyPackedNat%[0x1a6c8a3345e22e905959b2,
      0xaa84e7934fc86c8d1b4e3efeead2b34c5b004cca94d8cf272af24c43696a7250],
    freelyPackedNat%[0x92b86976cd6f9d734c496,
      0x466da347272add42b65a63c298b06a161664d43b8d8e9794fe50bec8bae5e953],
    freelyPackedNat%[0xe35055a4ae872079e5974,
      0x7c5ab66a483d162ae666b546bd54ca777ba1f9b0ecbc5a193343cfa37089ed1e],
    freelyPackedNat%[0x1037b99c4f0c63e41f9188,
      0x7bacc78c8c3e680d3e77ce310c758b78fc182038fd3fe1e05c650883a4fd2e7a],
    freelyPackedNat%[0x3f36eb1004efafe00354,
      0x5bd34a51187ff75744aaac451f615f25555abb11ab2a6b559cf99d26c651a59c],
    freelyPackedNat%[0x1fc14006800cfbe3ffff73,
      0xa0045231046f7758f8939799d1863c307010c992ad32aa15e4fe1fcff8fe3fe0],
    freelyPackedNat%[0xcb8670aecb8acb534e264,
      0xcce61c59e933b99e8f23d81e1e07d0b59a9b0dbc0fc0fc81ff800df5005fca00],
    freelyPackedNat%[0x10c17107d0c8c0ee38de8c,
      0xf0f85fc1e67c3e1e7063bfe01ff830bff56005ef5102d76a04801ff2ff001a00],
    freelyPackedNat%[0x1f017ee000f700ffc0f9f3,
      0x00ffa0c1df803fe000637fffe00070bfeffff2000102fffffb7fe00000001a00],
    freelyPackedNat%[0x76eadf0810b7ff2504,
      0x00ffbf9e28403fff7fbca00000002035f57bfbaf5fff28940480120500a01000],
    freelyPackedNat%[0x1ffe8018000810efffdcf3,
      0xff00004018403ffeff9f9fffffffef4010000800010228940480120d00a00a00],
    freelyPackedNat%[0x1090d200000b7ffdefb,
      0xffffbf9fefffc000802020000000308a1a840c50a00000000000000800001000],
    freelyPackedNat%[0x1ffef6fadff7ef10000208,
      0x0000004018400001806060000000108a0a840450a10228940480120500a00a00],
    freelyPackedNat%[0x1090d2008105800230c,
      0x0000406010000001004040000000200010000800000000000000000800001000],
    freelyPackedNat%[0x1000000000000400,
      0x0000008020000000000080000000400000000000000000000000000000000000]]
private def candidate21GroupedFastMask145MultipleEdges : ℕ :=
  freelyPackedNat%[0x848e9004082c001386,
    0x000020701c200000c0307000000038450d4206285081144a0240090680500d00]
private def candidate21GroupedFastMask145MultipleStep : List Bool :=
  [false, false, true, false, true, false, false, true, true, false, true, true, false,
    true, false, true]

private def candidate21GroupedFastMask145MultipleStartPacked : Array ℕ :=
  #[freelyPackedNat%[0x3c000,
      0x0000001c00000341400040000e000301400000200c0000010000200000000000],
    freelyPackedNat%[0xf0003a0,
      0x00007036000000034000c80000000000030000b05000000004c2400000442000],
    651444352736298013958504207081976920886425372910746130566121229932153814528,
    freelyPackedNat%[0xf87a0,
      0x0000f07600000000000000e470001b0006a001a0cc0000190c40000180005e00],
    freelyPackedNat%[0x130940,
      0x0000009200000000000000000000241180000000008a00219040000001007e00],
    freelyPackedNat%[0xa60,
      0x000000000029000a000000000000000000000278000000001380000000000000],
    freelyPackedNat%[0x16c000,
      0x000000b4000000000000000000000016400002b800ac002a8000000001500000],
    2793643593543560491299243924186505158084123954320207524620463288133615616,
    freelyPackedNat%[0x1bc000,
      0x000000dc0000000da0036000d2000000000000000000003400000000019c0000],
    freelyPackedNat%[0x3c1d8000,
      0x0001d4000000000e800000000000000000000001cc0000388000000380000000],
    freelyPackedNat%[0x210000,
      0x000000000000209000000000fe0000000fc000000000003e800000000000f400],
    freelyPackedNat%[0x47800000,
      0x00022c0000000011400000000000448011000000010c00000000000428000000],
    freelyPackedNat%[0x12e0,
      0x04b2540000002500000000012600000000000002480000002440000480000000],
    freelyPackedNat%[0x4e800000,
      0x00027000000000000000026d34000000132000000000000000000004c0000000],
    freelyPackedNat%[0x51800000,
      0x05100000000028400000000140000000000004f8013c00000000000000000000],
    freelyPackedNat%[0x55000000,
      0x00000152005429c0000002980000000014a00000000000000000000002900000],
    freelyPackedNat%[0x1660,
      0x0590000000002c40000000000000002c15800000015600000000000000000000],
    2643203208946720938014332183102720758071106023596603847040009132664544034816,
    149081733020844664361193348227048640742176756848403366805504,
    2249342363704592772790966416621988574197623390720,
    41137613933030151053874229563933762624568396644424361887102241792,
    81552105746143756492570016254359564147099850358255981619576832,
    freelyPackedNat%[0x19c0,
      0x0000000000000000000000000000000000000000000000003359800000000000],
    625571843770181700601801707305069217436558224147873792,
    166343195987747040241648419849000265759040550993927918845952,
    11646696960209076391296150517592480451011246390537527311836759684131328,
    freelyPackedNat%[0x1b40,
      0x00000000000000000000000000006c8000000000000000000000000000000000],
    freelyPackedNat%[0x389c20,
      0x00000000000038000000000000000000000000000000006fb780000000000000],
    178112761741597066673840524883517534556904335736666979303424,
    freelyPackedNat%[0x1d20,
      0x0000000000000000000000000000000000000740000000000000000003900000],
    6638563347521050320881561634823401071786277344670835285333366163833880576,
    13048614186900909660621587035669038336691058275858735707477093296111616,
    freelyPackedNat%[0x7bbd8000,
      0x0003d400000000000000000000000000000000000000007a001e600000000000],
    100226483408919131756166049720356809665906309381757239067410432,
    41704528367751735512365742609318019072,
    3611380186436243245157960613471627230147757476342599503772846777644548620288,
    14019172266918332694732194531701037956041110477418869200419487848857600,
    freelyPackedNat%[0x85800000,
      0x00000000000041c0000000000000004180000000020a00000000000000000000],
    55849935197243336521598663500363276831960426150417856387387228160,
    23269465294210737271054046397267712147456,
    3887063542512445525083254501634420734820464573126361707867543283361715847168,
    830717530658885218706974458915935268372432057427558400,
    346057433716326830517992292352,
    57798347575907362230693292537326936487518597280379492700120035328,
    12524858149850712259312295029314943430164480,
    freelyPackedNat%[0x24a0,
      0x0000024600000000000000000000000024400000000000004864000000000000],
    879987673856584617885457081996466601531072855316365312,
    freelyPackedNat%[0x4a8000,
      0x000000000000000000000000000000000000094ca00000000024e00000000000],
    16283807786958986435978877112559856926876835231214505778586580669585408,
    13197511318661677366963520774633698313109504,
    freelyPackedNat%[0x4ce640,
      0x000000000000000000000000000000000000000000000098cc00000000000000],
    241668416812387209407677892793495157019940684611865328746496,
    16876926613636300511465102436733741230077411267037764274302169286443008,
    8906757580426556868964141774298675385649503402874728930593423575494164480,
    3699426019493848011703077232813091393504079249408,
    freelyPackedNat%[0xa5524000,
      0x0000028e00000000000000000000000000000005180000a28000000000000000],
    134038091908514515858393644912166583534758005701387215658024960,
    55495268824020237693733944766704386048,
    4772695633732610670286882373881808640878990876435265710625988751286652108800,
    1985655497981781272602578238424671209502223475146752, 822069557337947838800199680]
private def candidate21GroupedFastMask145MultipleStart (r : Fin 1932) : ℕ :=
  ((candidate21GroupedFastMask145MultipleStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask145MultipleNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask145Coeffs
            candidate21GroupedFastMask145MultiplePoints).check
        ⟨candidate21GroupedFastMask145MultipleValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask145MultipleSteps :
    BitPlane.stepCheck candidate21GroupedFastMask145MultipleValues
        candidate21GroupedFastMask145MultipleEdges
        candidate21GroupedFastMask145MultipleStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask145MultipleActivePart0 : List ℕ :=
  [1, 5, 7, 10, 11, 14, 15, 17, 19, 21, 22, 25, 30, 33, 34, 37, 38, 42, 43, 45, 51, 53,
    57, 58, 61, 63, 65, 66, 67, 74, 79, 83, 85, 86, 89, 90, 91, 97, 99, 102, 103, 106,
    107, 109, 111, 113, 114, 121, 122, 125, 126, 129, 130, 134, 135, 137, 142, 143, 153,
    157, 158, 166, 171, 181]
private def candidate21GroupedFastMask145MultipleActivePart1 : List ℕ :=
  [183, 189, 194, 199, 201, 203, 206, 217, 222, 226, 227, 229, 235, 245, 249, 250, 258,
    263, 273, 275, 277, 281, 286, 291, 295, 298, 309, 314, 318, 319, 321, 327, 333, 337,
    341, 342, 350, 355, 361, 365, 367, 373, 378, 383, 387, 390, 394, 401, 406, 410, 411,
    413, 419, 429, 433, 434, 442, 447, 457, 459, 465, 470, 475, 479]
private def candidate21GroupedFastMask145MultipleActivePart2 : List ℕ :=
  [482, 493, 498, 502, 503, 505, 511, 521, 525, 526, 534, 539, 541, 549, 551, 557, 562,
    567, 571, 594, 595, 597, 609, 610, 617, 618, 625, 641, 646, 663, 686, 687, 694, 709,
    710, 733, 741, 753, 755, 778, 779, 789, 801, 802, 825, 847, 861, 870, 871, 886, 893,
    894, 917, 930, 939, 957, 962, 963, 970, 982, 985, 986, 1009, 1017]
private def candidate21GroupedFastMask145MultipleActivePart3 : List ℕ :=
  [1029, 1031, 1050, 1054, 1055, 1077, 1078, 1093, 1101, 1123, 1129, 1146, 1147, 1169,
    1170, 1177, 1193, 1198, 1206, 1215, 1218, 1238, 1239, 1261, 1262, 1285, 1307, 1330,
    1331, 1353, 1354, 1377, 1399, 1413, 1422, 1423, 1445, 1446, 1453, 1465, 1469, 1491,
    1509, 1514, 1515, 1534, 1537, 1538, 1561, 1583, 1606, 1607, 1629, 1630, 1653, 1675,
    1681, 1689, 1698, 1699, 1701, 1721, 1722, 1745]
private def candidate21GroupedFastMask145MultipleActivePart4 : List ℕ :=
  [1767, 1770, 1785, 1790, 1791, 1810, 1813, 1814, 1837, 1859, 1882, 1883, 1905, 1906,
    1929]
private def candidate21GroupedFastMask145MultipleActive : List ℕ :=
  candidate21GroupedFastMask145MultipleActivePart0 ++
          candidate21GroupedFastMask145MultipleActivePart1 ++
        candidate21GroupedFastMask145MultipleActivePart2 ++
      candidate21GroupedFastMask145MultipleActivePart3 ++
    candidate21GroupedFastMask145MultipleActivePart4
private def candidate21GroupedFastMask145MultipleActiveMask : ℕ :=
  freelyPackedNat%[0x200000600000c0000080000200000640000,
    0xc2000480000200000600002c0202080000200000600000c00000800002000006,
    0x40000c2000080000220020600000c0200080000200000600000c000008000020,
    0x0000600000c0000480404200020600000c0002080000202000600000c40000a0,
    0x020200000640040c2000080400200000604000c0200080000200000600200c00,
    0x000a0020200000600040c0000080004200020606002c0000088420a028406200,
    0x82c4200488420a00840620082c4204488420a20840622082c4200488422a0084,
    0x0620082c42004a8420a008406200c2c66606acca0e68840ea6282c66426acca2]
private def candidate21GroupedFastMask145MultipleR (r : Fin 1932) :=
  BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask145Multiple.cost r) r.val
    (candidate21GroupedFastMask145MultipleStart r)
    candidate21GroupedFastMask145MultipleEdges candidate21GroupedFastMask145MultipleValues
private def candidate21GroupedFastMask145MultipleActiveTest (i : ℕ) : Bool :=
  if h : i < 1932 then candidate21GroupedFastMask145MultipleR ⟨i, h⟩ else true
private theorem candidate21GroupedFastMask145MultipleActivePart0Valid :
    candidate21GroupedFastMask145MultipleActivePart0.all
        candidate21GroupedFastMask145MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask145MultipleActivePart1Valid :
    candidate21GroupedFastMask145MultipleActivePart1.all
        candidate21GroupedFastMask145MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask145MultipleActivePart2Valid :
    candidate21GroupedFastMask145MultipleActivePart2.all
        candidate21GroupedFastMask145MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask145MultipleActivePart3Valid :
    candidate21GroupedFastMask145MultipleActivePart3.all
        candidate21GroupedFastMask145MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask145MultipleActivePart4Valid :
    candidate21GroupedFastMask145MultipleActivePart4.all
        candidate21GroupedFastMask145MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask145MultipleActiveValid :
    candidate21GroupedFastMask145MultipleActive.all
        candidate21GroupedFastMask145MultipleActiveTest =
      true :=
  by
  simp only [candidate21GroupedFastMask145MultipleActive, List.all_append,
    candidate21GroupedFastMask145MultipleActivePart0Valid,
    candidate21GroupedFastMask145MultipleActivePart1Valid,
    candidate21GroupedFastMask145MultipleActivePart2Valid,
    candidate21GroupedFastMask145MultipleActivePart3Valid,
    candidate21GroupedFastMask145MultipleActivePart4Valid, Bool.true_and]
private theorem candidate21GroupedFastMask145MultipleRanges (r : Fin 1932)
    (hg : candidate21GroupedFastMask145Multiple.guard r = true) :
    BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask145Multiple.cost r) r.val
        (candidate21GroupedFastMask145MultipleStart r)
        candidate21GroupedFastMask145MultipleEdges
        candidate21GroupedFastMask145MultipleValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask145MultipleShiftCost
      candidate21GroupedFastMask145MultipleMasks
      candidate21GroupedFastMask145MultipleCover
      candidate21GroupedFastMask145MultipleActive
      candidate21GroupedFastMask145MultipleActiveMask (by decide +kernel)
      (by decide +kernel) candidate21GroupedFastMask145MultipleR _
      candidate21GroupedFastMask145MultipleActiveValid r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask145Multiple.cost v = 0 ∨
      candidate21GroupedFastMask145Multiple.cost v < v.val at hv
  simp only [candidate21GroupedFastMask145MultipleR, BitPlane.rangeCheck, ite_eq_left hv]

theorem candidate21GroupedFastMask145_universal :
    Universal candidate21GroupedFastMask145Matrix.toQuadraticForm' := by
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
    have hRep := candidate21GroupedFastMask145Multiple.represents_of_bitplane_initials
        candidate21GroupedFastMask145Coeffs (by decide +kernel)
        candidate21GroupedFastMask145MultiplePoints candidate21GroupedFastMask145MultipleValues
        candidate21GroupedFastMask145MultipleEdges candidate21GroupedFastMask145MultipleStep
        candidate21GroupedFastMask145MultipleStart candidate21GroupedFastMask145MultipleNumbers
        candidate21GroupedFastMask145MultipleSteps (by decide +kernel)
        candidate21GroupedFastMask145MultipleRanges (n := k) hk (by trivial) (by
          apply decide_eq_true
          change (k % 1932) % 4 ≠ 0 ∧ (k % 1932) % 23 ≠ 0
          simpa only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 1932),
            Nat.mod_mod_of_dvd k (by decide : 23 ∣ 1932)] using And.intro hk4 hk23)
    simpa only [heq] using hRep
  · have hRep := candidate21GroupedFastMask145Unit.represents_of_bitplane_initials
        candidate21GroupedFastMask145Coeffs (by decide +kernel)
        candidate21GroupedFastMask145UnitPoints candidate21GroupedFastMask145UnitValues
        candidate21GroupedFastMask145UnitEdges candidate21GroupedFastMask145UnitStep
        candidate21GroupedFastMask145UnitStart candidate21GroupedFastMask145UnitNumbers
        candidate21GroupedFastMask145UnitSteps (by decide +kernel)
        candidate21GroupedFastMask145UnitRanges (n := n) hn (p) (by
          apply decide_eq_true
          change (n % 84) % 4 ≠ 0
          simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 84)] using hn4)
    simpa only [one_mul] using hRep

theorem candidate21GroupedFastMask145_target_universal :
    Universal (candidate21FullUpgradeQuadTarget 145).toQuadraticForm' :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := candidate21FullUpgradeQuadTarget 145) (B :=
      candidate21GroupedFastMask145Matrix) (by decide +kernel)
  rw [he]
  exact candidate21GroupedFastMask145_universal

/-- The integral matrix for the candidate 21 grouped fast mask 139 computation. -/
def candidate21GroupedFastMask139Matrix : ShiftQuaternary :=
  ![![1, 0, -2, -6], ![0, 2, -3, -8], ![0, 0, 5, 11], ![0, 0, 0, 23]]

/-- The packed integer data used for candidate 21 grouped fast mask 139 embedding. -/
def candidate21GroupedFastMask139Embedding : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 73], ![0, 1, 1, 49], ![0, 0, 1, 4], ![0, 0, 0, 23]]

theorem candidate21GroupedFastMask139Embedding_checked :
    matrixSubformCheck candidate21GroupedFastMask139Matrix
        (scaledTernaryPlusMatrix oneTwoThreeCrossTwentyThreeMatrix 1 3128)
        candidate21GroupedFastMask139Embedding =
      true :=
  by decide +kernel

/-- The packed integer data used for candidate 21 grouped fast mask 139 local. -/
abbrev candidate21GroupedFastMask139Local :=
  detFortySixShiftWord7

/-- The packed integer data used for candidate 21 grouped fast mask 139 unit guard. -/
def candidate21GroupedFastMask139UnitGuard (r : Fin 84) : Bool :=
  decide (r.val % 4 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 139 unit masks. -/
def candidate21GroupedFastMask139UnitMasks : List ShiftMaskRow :=
  [⟨0, 0xeea6eeeeaeeeeee6ee6ea⟩, ⟨1, 0x4800004000000800804⟩]
private def candidate21GroupedFastMask139UnitShiftCost (w : ℕ) :=
  3128 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 139 unit. -/
def candidate21GroupedFastMask139UnitRows (r : Fin 84) :=
  ShiftMaskRow.select candidate21GroupedFastMask139UnitMasks r.val
private theorem candidate21GroupedFastMask139UnitCover :
    detFortySixShiftWord7FastUnitRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask139UnitMasks =
      detFortySixShiftWord7FastUnitRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask139UnitGood (r : Fin 84)
    (hr : candidate21GroupedFastMask139UnitGuard r = true) :
    candidate21GroupedFastMask139Local.localGood
        ((r.val : ℤ) - (3128 : ℤ) * (candidate21GroupedFastMask139UnitRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 84) (by decide) detFortySixShiftWord7.localGood
      (detFortySixShiftWord7.localGood_mod (P := 84) (by decide) (by decide))
      detFortySixShiftWord7FastUnitValues candidate21GroupedFastMask139UnitShiftCost
      candidate21GroupedFastMask139UnitMasks candidate21GroupedFastMask139UnitCover
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask139UnitShiftCost,
    candidate21GroupedFastMask139UnitRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 139 unit. -/
def candidate21GroupedFastMask139Unit :
    NaturalShiftCase candidate21GroupedFastMask139Matrix oneTwoThreeCrossTwentyThreeMatrix
      1 3128 84
    where
  period_pos := by decide
  change := candidate21GroupedFastMask139Embedding
  change_checked := candidate21GroupedFastMask139Embedding_checked
  rows := candidate21GroupedFastMask139UnitRows
  guard := candidate21GroupedFastMask139UnitGuard
  allowed := fun k ↦ k % 23 ≠ 0
  good := candidate21GroupedFastMask139Local.localGood
  good_mod :=
    candidate21GroupedFastMask139Local.localGood_mod (P := 84) (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [one_mul, oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask139Local.represents_unit_of_multiple_shift (c := 3128)
        (w := w) (by decide) h hg
  rows_checked := candidate21GroupedFastMask139UnitGood

/-- The packed integer data used for candidate 21 grouped fast mask 139 multiple guard. -/
def candidate21GroupedFastMask139MultipleGuard (r : Fin 1932) : Bool :=
  decide (r.val % 4 ≠ 0 ∧ r.val % 23 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 139 multiple masks. -/
def candidate21GroupedFastMask139MultipleMasks : List ShiftMaskRow :=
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
      freelyPackedNat%[0x80880000220202240004c80808800042202,
        0x02600404c8080880400220202642400c8080880000220200640004cc08088000,
        0x4220002400404c8482882400200202640404c8280880000220202640404c8080,
        0x880000020202440404c8480882000220202642400c8080880000220202640004,
        0x88080880004024202620404c8080880400220202640404c80808800002202022,
        0x4040488080880000224202460404c8480882000220202640404c808088000022,
        0x0200240404cc080880000020002640404c8082880000200202640404c8280880,
        0x0002202006404048c080880000224002660404c8082880000200202642400c82]⟩,
    ⟨2,
      freelyPackedNat%[0x440040a80480400002a0020440040a80080,
        0x600002a002040004088008040000280000440040a80480400002a0020440240a,
        0x80080200000a0020440040a80080400002a0000440040a80080400002e002044,
        0x0040a80080002000a0020400000880080400002a0020440040a80480400002e0,
        0x020040040a80080600002a0020440000a80080400002a0000440040a80080400,
        0x002a0420040040a80080002000a0020440040a8008040000280020440040a800,
        0x80400002e0020440240a80080400002a0020440000a800804000028002044004,
        0x0a80080400002a0420040240a80080400002a0020400040880080400002a0020]⟩,
    ⟨3,
      freelyPackedNat%[0x400000000000000000000,
        0x0004000000004400000000000000024000000400000000020000000000000000,
        0x0000000040200000000000000200000000000000000000000000000000020000,
        0x0000002000000002000000400000000000000000600000000000000000000000,
        0x0004000000020000004000000000000000000000000000000000400000000004,
        0x0000000040000000000000000200000004000000000000000200000000000000,
        0x0002400000000000000002000000000000000000000002000000002200000000,
        0x0000000020000002004000000000000000000000004000000020000000004000]⟩,
    ⟨4,
      freelyPackedNat%[0x20000042000084000008200200000020000,
        0x8400000800020000042002080000008000200000400000840004080002000004,
        0x2000284000008000200000420020840000080002004004200008400000800020,
        0x0000420000840040080000000004200008000000800020000042000084000408,
        0x0002000004200008400400800000000042002084000008000200000420000840,
        0x0000800020000002000084000008000200000420000840000080002000004000,
        0x0084000008000200000020000840040080000000004200008400000800020000,
        0x0400000840000080002000004200028400000800020000042000080000008000]⟩,
    ⟨5,
      freelyPackedNat%[0x400000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000020000000000000000000000,
        0x0000000000000000000002000000000000000000000000200000000000000000,
        0x0000000000000000000000000000000000400000000000000000000000000000,
        0x0000000000000040000000000000000000000004000000000000000020000000,
        0x0000000000000000000000000000000000002000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000400000000000000]⟩,
    ⟨6,
      freelyPackedNat%[0x400000000000000000,
        0x0000000000000000000000004000000020000000020000000000000000000000,
        0x0000000200000000000000000000000000000200000000000000000000000000,
        0x0000000000000000000000000400000000400000000000000000000000000000,
        0x4000000000000000000000000000004000000000000002020000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000200,
        0x0000000000000000000000002000000000000040400000000000000000000000,
        0x0020000000000000000000000000000000000000000000000000004000000000]⟩,
    ⟨7,
      freelyPackedNat%[0x20000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000400000000000000002000000000000000000000000000000000000,
        0x0000000000000000000000000020000000000000000000000000000000000000,
        0x0000000000000000000040000000000000000000000000000000000000000000,
        0x0000000000000000000400000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000]⟩,
    ⟨8,
      freelyPackedNat%[
        0x40000000000000000000000000000000000000000000000000000000000,
        4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000020000000000000000
  ]⟩]
private def candidate21GroupedFastMask139MultipleShiftCost (w : ℕ) :=
  136 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 139 multiple. -/
def candidate21GroupedFastMask139MultipleRows (r : Fin 1932) :=
  ShiftMaskRow.select candidate21GroupedFastMask139MultipleMasks r.val
private theorem candidate21GroupedFastMask139MultipleCover :
    detFortySixShiftWord7FastMultipleRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask139MultipleMasks =
      detFortySixShiftWord7FastMultipleRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask139MultipleGood (r : Fin 1932)
    (hr : candidate21GroupedFastMask139MultipleGuard r = true) :
    candidate21GroupedFastMask139Local.quotientGood
        ((r.val : ℤ) -
          (136 : ℤ) * (candidate21GroupedFastMask139MultipleRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 1932) (by decide) detFortySixShiftWord7.quotientGood
      (detFortySixShiftWord7.quotientGood_mod (P := 1932) (by decide) (by decide)
        (by decide))
      detFortySixShiftWord7FastMultipleValues
      candidate21GroupedFastMask139MultipleShiftCost
      candidate21GroupedFastMask139MultipleMasks
      candidate21GroupedFastMask139MultipleCover (by decide +kernel) r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask139MultipleShiftCost,
    candidate21GroupedFastMask139MultipleRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 139 multiple. -/
def candidate21GroupedFastMask139Multiple :
    NaturalShiftCase candidate21GroupedFastMask139Matrix oneTwoThreeCrossTwentyThreeMatrix
      23 136 1932
    where
  period_pos := by decide
  change := candidate21GroupedFastMask139Embedding
  change_checked := candidate21GroupedFastMask139Embedding_checked
  rows := candidate21GroupedFastMask139MultipleRows
  guard := candidate21GroupedFastMask139MultipleGuard
  allowed := fun _ ↦ True
  good := candidate21GroupedFastMask139Local.quotientGood
  good_mod :=
    candidate21GroupedFastMask139Local.quotientGood_mod (P := 1932) (by decide)
      (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask139Local.represents_quotient hg
  rows_checked := candidate21GroupedFastMask139MultipleGood

private def candidate21GroupedFastMask139Coeffs : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 23, 0, -2, -6, -3, -8, 11⟩

private def candidate21GroupedFastMask139UnitPoints : BitPlane.Vector :=
  ⟨⟨[14747661906305435116332528699443405166866018282665573299804806055116,
        25306602340921227764749267424285463870046933637309653967221857741422,
        3169749978066521477687862444650699023776124700079887317782091120206,
        7520367856415815599960169302373687370389112021298817881084952763852,
        16601656858527592628762145902799603488020845698765478082745200823584,
        21096026566512803683982082903355384445934817754714264909579551309824],
      [75557863725914323419136]⟩,
    ⟨[5055094554642720985016334261870654347738777562714474844753953685504,
        19377804852057659360745218102195466694245844702168047747958207022092,
        5897516458197352784793210168188028622071181630268490155910947669000,
        110881864422243952149086647554154442531663126972116801296400384,
        13480281865686716875786407811360031159235075055741653398388178550784,
        5054990000092301402283757247187950952577016512903887728114707464192],
      [7157190206149304061689920819928798781299354170061206449872337763123,
        794367784639658587804848500294849123544895471205394883425201060768,
        447217970115398954199420128880538607875678996430117174910213286322,
        7338143869601169442094922108654129801685248013621870807857385980048,
        7371092313017781520280945004494090587870047263293448801922116006400,
        210624583438259079093246753775078438039086750328848773848141660160]⟩,
    ⟨[19914714947986554090867320605031925915843868690327513690485157665932,
        105723667932069132853929709163929834658047641616658149126227630212,
        1790779941862883203964699779105608371507544419889211152841625092096,
        52656145834278593349672637688188196099976690684999303195346862080,
        6427752177035961102167848369365284235388926089831919692808192],
      [766247770789756352355663483839801642035750735024488512, 281474976710720]⟩,
    ⟨[], [766247770789756352355663483839801642035750735024488512]⟩⟩
private def candidate21GroupedFastMask139UnitValues : BitPlane.Words :=
  [196159429229406526177172844187898359189006173220898865152,
    26959946667150639794667015087019630673637144422540572481103610249215,
    8986648889050213264889005029006543557879048166032812069005977889450,
    16175968000290383876800209052211772173426056441954334742432300453068,
    19030550588576922207999322430565632999210542580757381662334753856090,
    4091198132229485511450015460952447760650793513389244802464234640236,
    11553322583323419640190368357036645597664711072414393456103459763930,
    7703782193106561811840616067414125060305440135462115605250208881516,
    11982198518646435717971001806869802797460354775852089839134999780464,
    13272589128346821102983263539917320021799496623010667321691297292160,
    13483263539319043833935629876047007803473312983901910144837790720000,
    26956655658232132866572139966479117021349100240200598988440253497344]
private def candidate21GroupedFastMask139UnitEdges : ℕ :=
  13479973333477240182717377032728522954843564707927401795572933328895
private def candidate21GroupedFastMask139UnitStep : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate21GroupedFastMask139UnitStartPacked : Array ℕ :=
  #[1863514577692920851763749985026536397653597885186801926144,
    2519984207433960414993536164809264850175787008, 226069139076574761359245312]
private def candidate21GroupedFastMask139UnitStart (r : Fin 84) : ℕ :=
  ((candidate21GroupedFastMask139UnitStartPacked.getD (r.val / 32) 0) >>>
      (8 * (r.val % 32))) %
    256

private theorem candidate21GroupedFastMask139UnitNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask139Coeffs
            candidate21GroupedFastMask139UnitPoints).check
        ⟨candidate21GroupedFastMask139UnitValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask139UnitSteps :
    BitPlane.stepCheck candidate21GroupedFastMask139UnitValues
        candidate21GroupedFastMask139UnitEdges candidate21GroupedFastMask139UnitStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask139UnitActive : List ℕ :=
  [2, 11, 23, 50, 71, 74]
private def candidate21GroupedFastMask139UnitActiveMask : ℕ :=
  0x4800004000000800804
private def candidate21GroupedFastMask139UnitR (r : Fin 84) :=
  BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask139Unit.cost r) r.val
    (candidate21GroupedFastMask139UnitStart r) candidate21GroupedFastMask139UnitEdges
    candidate21GroupedFastMask139UnitValues
private theorem candidate21GroupedFastMask139UnitRanges (r : Fin 84)
    (hg : candidate21GroupedFastMask139Unit.guard r = true) :
    BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask139Unit.cost r) r.val
        (candidate21GroupedFastMask139UnitStart r) candidate21GroupedFastMask139UnitEdges
        candidate21GroupedFastMask139UnitValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask139UnitShiftCost
      candidate21GroupedFastMask139UnitMasks candidate21GroupedFastMask139UnitCover
      candidate21GroupedFastMask139UnitActive candidate21GroupedFastMask139UnitActiveMask
      (by decide +kernel) (by decide +kernel) candidate21GroupedFastMask139UnitR _
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask139Unit.cost v = 0 ∨
      candidate21GroupedFastMask139Unit.cost v < v.val at hv
  simp only [candidate21GroupedFastMask139UnitR, BitPlane.rangeCheck, ite_eq_left hv]

private def candidate21GroupedFastMask139MultiplePoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x771456fe6036148c34b140123,
          0xe68c6d64d0274f2ea6960db62e078057485828e585b62918b988a10e2d0599a0],
        freelyPackedNat%[0x5c704d0e2b7e9dd4300e7ffd,
          0xc8e933980ed460dd4084bee7c001544d80c68380f7fe83bfdfbe66a8e737ba30],
        freelyPackedNat%[0x59b61c3f1e93ec8d878903603,
          0x2c42ea6d25860b922eb6ba8336ff867a33ef5bcf61f6a998e7297656be9eafe0],
        freelyPackedNat%[0x245f223cc0e4b6fea800e309f,
          0xe1945f0ffa02da15499a5a8b32a7f9384263d8b5340ff050ce56980fc7a81fd8],
        freelyPackedNat%[0x2af47e7d90b30e2c01c884c3e,
          0xf36080e61a86e9cb8e8317ca62a5bf35be041c0c66515ea75988145daff2f000],
        freelyPackedNat%[0x4e7546e8607291b2e64fbb800,
          0xc6c38c172bc3e7ee112af07c19824426020c1cc462cd3a1bb677abee50000000],
        freelyPackedNat%[0x134ba0000aa1442011c9a730e,
          0xe78260063a83e7dfb9b5efb52b15ba3b79f3e3ab881004a40000400c10440080],
        freelyPackedNat%[0x77beceecf4673b9fa2577a6f0,
          0x143d3710343900000004000030100112000000c1001004a40000405610440080],
        freelyPackedNat%[0x300100180040008004000,
          0x0800480100000000000800004000000400000000000000000000001800080000]],
      [freelyPackedNat%[0x10000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000001],
        43556142965880123323311949751266331066368,
        6129982163463555433433388108601236734474956488734408708]⟩,
    ⟨[freelyPackedNat%[0x5006051c10000003004910000,
          0x8080000093008025c04044811200000800100cc0009049161100306a01031000],
        freelyPackedNat%[0x5042041e18051a11e04d9008a,
          0x208404521180826f4040c59111008018116404c80298604f0b043f6208039004],
        freelyPackedNat%[0x70440412b0011a1064c890000,
          0x80840000010001634000058002400008211424880030651c140c2c0a00030006],
        freelyPackedNat%[0x70420904b8118a33204500002,
          0x8004000292000327c040c1980b000008415028c8023800152909094208010000],
        freelyPackedNat%[0x3040080828158a22c40900082,
          0xa0040010930082448000000800008010411028c00208600839081c0100000000],
        freelyPackedNat%[0x44040028119a02448000080,
          0x800000028280000280000409100000180004048000a005400000000000000000],
        freelyPackedNat%[0x604008149815802144498000a,
          0x62800040110000214040010010400010000000c0000000000000004200000000],
        freelyPackedNat%[0x11200000000000000008,
          0x0000044080000002000000000000000000000008000040000000000000000000]],
      [freelyPackedNat%[0x80012204208458c100228261,
          0x094be200401250103797202244040220888890260403002000a00084b4182189],
        freelyPackedNat%[0x43142a0414260cc102041004,
          0x141881a96069080016b91846a02f45a2840240151c44000000c0801040240290],
        freelyPackedNat%[0x180700103e801c80a1241720,
          0x1c5b088c0c5610900d303206203e5e658e0ac014844792200032009070bc01b0],
        freelyPackedNat%[0x20160e1420a4004093064320,
          0x112a51044c7750101b0c3222e4a259048e0181018c0780a00092c010965806e8],
        freelyPackedNat%[0xe19526042c0610c182263a15,
          0x1d002020404c0080063d1a0260b34725840a02153546022080e04014600c4000],
        freelyPackedNat%[0x391d2c146e04544192044f21,
          0x0058e88d28002c101a9118024082452086881011510080004000400400040000],
        freelyPackedNat%[0x6a1200006a86400193023b45,
          0x0542a8a940450800200e0040843801c000000000000000000000001400080000],
        freelyPackedNat%[0x800008001200008000000000,
          0x0800000020000c00040000006020002000000000040000000080000040000000],
        25711008708143844408671393477458601640355247900524685364822016]⟩,
    ⟨[freelyPackedNat%[0x34202000101200e84080000e,
          0x40000270d2100403860041000969809e0002242001a200013008080018080020],
        freelyPackedNat%[0x42000000000002000000002,
          0x0000001012080000100001000001000200000000008200000000000000000000],
        freelyPackedNat%[0x4200000000000e00000000c,
          0x0000007002000001060000000001001000000000008200001000000018041000],
        freelyPackedNat%[0x400000000000,
          0x00010010c0010002000000020000000800020000000200000000000000000000],
        freelyPackedNat%[0x40c00000000c,
          0x0001006000000003060000000000000000000000000000000000080018000000],
        freelyPackedNat%[0x20,
          0x0000001000000010000001000000003000000000008000000000000000000000]],
      [freelyPackedNat%[0x74359d3ffa5c9bf17ae5b8ed1,
          0xa3fe650a01a2c36c69d6acf91696264079fd98de761d7fde4fa577672793ef8f],
        freelyPackedNat%[0x38a0040020084850010680400,
          0x1310800001c021000185028180002c404a2001c40408886400510082017109d0],
        freelyPackedNat%[0x4000008000808000000002000,
          0x0000100000000200002000001010400000000040004000000000000080000400],
        freelyPackedNat%[0x100,
          0x0000000000000000000000000000000000000000000000000000000000000000]]⟩,
    ⟨[freelyPackedNat%[0x200000300000008004000,
          0x0000480120000800000800000000000000000000000000000000001000000000],
        freelyPackedNat%[0x200000000000000,
          0x0800400020001000000800004000000000000000000000000000000000000000],
        34359738368],
      [freelyPackedNat%[0x7fbfddffffcffbf1ff77fbfd3,
          0xf7feb78e1dffe7ecf9f7fefdbfff7fc7fffdffffff7dffffeffff7e7e7ffefff]]⟩⟩
private def candidate21GroupedFastMask139MultipleValues : BitPlane.Words :=
  [freelyPackedNat%[0x58edbf3dcdc1eefcdb0787cbd,
      0x90b8f09bfcca60e4bebf96ea87fc7d80bf3f4bfc7eda9ff157d76e9fe7e157d7],
    freelyPackedNat%[0x777afedfb7bfbd7faefdffb7f,
      0x6ff77ff5ffb7dfbf6f6e7dbf7dbbd7ff6cebf6e3e9ff76cffd2af97f7e9ffd2b],
    freelyPackedNat%[0x6a4beb90be5489b542569d609,
      0x75d924c76d5155f9a41a3479acd6b1521c67de571d964a633c67a5b54d34d399],
    freelyPackedNat%[0x7ff40a18bfdb7226027aeefb2,
      0x890346f675fbb88127b362ce4b9d099c45219a9a79679b4a5b493226f4a698d0],
    freelyPackedNat%[0x2652584b9d48ea9ed9341a166,
      0x4b472da32ccf74f4bb98e583da0b5135d0cb8758d4f43721fac2f60d2d6d7a53],
    freelyPackedNat%[0x2c97536af712bd37aea0e4a55,
      0x2da13843b25c26d2953dbd536ed5ca197367158cb7472ab26e8f3d36a8467e9e],
    freelyPackedNat%[0x5317a492f8a13fa40fdf7007b,
      0xfe13319c384fd91399df09a60c27eba19a0a260ee7fdcdc4b314242732774cfa],
    freelyPackedNat%[0x169ce995a92b721f425b5299a,
      0xabd964b768e6aab9131b31e75f5676d4e5b2c849c2554ba33366796d933c6f9c],
    freelyPackedNat%[0x69202289a91afb91fd2cb9408,
      0x061262e6e2ffe7ece9e9c63bc0488433060310d9c7964ea7c3f87e63ec738f60],
    freelyPackedNat%[0x31d94c333212a35669b0e251c,
      0xcb9c34bb4c88d4cd35f207c3ef90f925f83c1f60fc07f403fc803fca503bf080],
    freelyPackedNat%[0x43e1a0ad3c0bc3a0717e267e8,
      0xf81fecfd20f1f30fc5f7f803dfcf0113ffc01f360417bb5800807fb9af880080],
    freelyPackedNat%[0x7c01df413fc403ff81ffd9808,
      0xf7e06cfedf01eff005fffffc40000137ffffe0000417ffffff7f801800080080],
    freelyPackedNat%[0x201ef6fc02903b7fe4122200,
      0xfbffb7409000ebfdfe04000010100025ffffffb6fff844a400804052504c0000],
    freelyPackedNat%[0x7dfe2001001903ffff3ed9df7,
      0x08006c41b001e7fffbf3ffffcfcffeec00000080041044a40080405650440080],
    freelyPackedNat%[0x2003090001003b7ffbedddf7,
      0xf3ffb7fedfff14020404000010100136000000c9000000000000000400080000],
    freelyPackedNat%[0x7dffef6efff6fc00008004000,
      0x08006c41b0010c02040c00003030011200000049041044a40080405250440080],
    freelyPackedNat%[0x20030910019004800c126208,
      0x0c00480120000800000800002020002400000080000000000000000400080000],
    freelyPackedNat%[0x200000000000000,
      0x0000000000001000000000004000000000000000000000000000001800000000]]
private def candidate21GroupedFastMask139MultipleEdges : ℕ :=
  freelyPackedNat%[0x1001848801c8024006093104,
    0x06003620d8008e01020600003818009b00000064820822520040202f28260040]
private def candidate21GroupedFastMask139MultipleStep : List Bool :=
  [false, false, true, false, true, false, false, true, true, false, true, true, false,
    true, false, true]

private def candidate21GroupedFastMask139MultipleStartPacked : Array ℕ :=
  #[freelyPackedNat%[0x34000,
      0x00000018000002c14000480010000301400000200c0000010000200000000000],
    freelyPackedNat%[0xf8003a0,
      0x00006c34000000032000c0000000000002e000a85000000004420000003c1c00],
    679769227583313962167639883540025130577232964048983253187256497505136033792,
    freelyPackedNat%[0xfc7c0,
      0x0000f47800000000000000ec74001c80070001b0d400001a0cc0000190006200],
    freelyPackedNat%[0x27934980,
      0x0258009200000000000000000000240000000000008c002210c0000001048000],
    freelyPackedNat%[0xac0,
      0x000000000000154a60000148000000000000000000a200001400000000000000],
    freelyPackedNat%[0x17cbc0,
      0x000000000000000000000000000000000ba002e000b6002c800000000160ae00],
    1515353089511527925297116964999571225262694037674152886528648949765832441856,
    6039028053441743314655574084446172105771083281157610410266975274008576,
    freelyPackedNat%[0x3c1dc000,
      0x0001d8000000000000000000000000000000000000ea003a000e60039000e200],
    freelyPackedNat%[0x200000,
      0x00000000003f9f8fa003e000f60000000000000000f4003c8000000000000000],
    freelyPackedNat%[0x45800000,
      0x0000000000000011400000000000002250e000021800000020c0000000000000],
    freelyPackedNat%[0x1260,
      0x04924400000024000000000000000000000000023c0000000011c00468011800],
    freelyPackedNat%[0x1420,
      0x00028000000000000004fa6d34004c8013000000012e000000000004b0000000],
    freelyPackedNat%[0x54aa14e0,
      0x0530000000000000000000014a00000000000002914600002880000000000000],
    freelyPackedNat%[0x58000000,
      0x000000000057ab80000002b55800002ac0000000000000000000000000015400],
    freelyPackedNat%[0x1720,
      0x0000000000002e000000000000005bad96a005a0016200000000000000000000],
    10190898509540038890726122344669210492371707686013178793563430947127296,
    571692672471470796120327733220977506526624829960880128,
    5410969135883802009348848596025187954721669675579890719903398365023436800,
    10730058773525955230922231948864269951374597885954777450038506786228736,
    8946108496943450027075841349088024046075904,
    freelyPackedNat%[0x349a20,
      0x00000000000000000000000000000000000000000000000033c0000000019c00],
    9190346165800706021218821397517195855003648,
    freelyPackedNat%[0x1ae0,
      0x00000000000000000000000000000000000006b0000000003540000003500000],
    11754536746877678950474818577959019292111255879870577674214347550752768,
    142611229288739716563732680259072,
    freelyPackedNat%[0x3a0000,
      0x000001ce0000394000000000000000001c800000000000718000000003880000],
    185174501193907082533155787984626159275023682966541727432704,
    freelyPackedNat%[0x3c8000,
      0x0000000000003c40000003c00000000000000000000000778000000000000000],
    6791318405242107003076448771566481678296664789173865870329916799011782656,
    freelyPackedNat%[0x3e4000,
      0x0000000000000000000003e1ee00000000000000000000000000000000000000],
    freelyPackedNat%[0x7f800000,
      0x0003f80000000000000000000000000000000003f400000000000007e0000000],
    103245769343643048206845726238756104581716974916583751533199360,
    freelyPackedNat%[0x83c1a0a0,
      0x0000000000000000000000000000000020800000000000000020400000000000],
    3759850553848507911264178174939116371178980249283083608280367660677824774144,
    7509100025308133400730601705951323596971108704366730780692266427835482112,
    3915333095548899674356587261646307431073704315477036520403203333302131884032,
    58528299182513645445192039429041297726726950232313358174149291008,
    24330189234847789225348464770001009639424,
    59238164063563417517578890572064618179378491162818972995339419648,
    868015052443594446580542533650840039849438401177583616,
    15852448757992787941235242554616266100089163033696697254757420834488320,
    894953450622853063767862815401583276503439334332059648,
    236960590510847211945200083456377909536546407242152691105792,
    freelyPackedNat%[0x2620,
      0x0000000000000000000000000000000000000000000000004c00000000025e00],
    13328179747559317736933456623887497306308608,
    freelyPackedNat%[0x2780,
      0x00000000000000000000000000000000276009d4d80000004d40000000026600],
    17146526080307806909408221595344485108433223852735804097981896201601024,
    1870722095783555735502906856613244854698317816266752,
    freelyPackedNat%[0x514000,
      0x0000028600000000000000000000000000000000000000a10000000005040000],
    freelyPackedNat%[0x28e0,
      0x0000000000000028c00000000000000000000000000000000000000000000000],
    freelyPackedNat%[0x528000,
      0x0000000000000000000000000000000000000000000000a48000000000000000],
    9349224225128095238271669219828731708473655138015481675345221617799135232,
    3870695742618563197430071549147030809870008844288,
    freelyPackedNat%[0xab000000,
      0x0005540000000000000000000000000000000000000000000000000aa0000000],
    138196671806277080064277525095253607753609626879974418092654592,
    freelyPackedNat%[0xad800000,
      0x000002b40000000000000000000000002b200000000000000000000000000000],
    4961306557897843804548772043735225114126654634154458727173695218284064931840,
    2063640311911293406535417520093799391264829085843456, 855919480287157455691972608]
private def candidate21GroupedFastMask139MultipleStart (r : Fin 1932) : ℕ :=
  ((candidate21GroupedFastMask139MultipleStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask139MultipleNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask139Coeffs
            candidate21GroupedFastMask139MultiplePoints).check
        ⟨candidate21GroupedFastMask139MultipleValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask139MultipleSteps :
    BitPlane.stepCheck candidate21GroupedFastMask139MultipleValues
        candidate21GroupedFastMask139MultipleEdges
        candidate21GroupedFastMask139MultipleStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask139MultipleActivePart0 : List ℕ :=
  [1, 5, 7, 10, 11, 14, 15, 17, 19, 21, 22, 25, 30, 33, 34, 37, 38, 42, 43, 45, 51, 53,
    57, 58, 61, 63, 65, 66, 67, 74, 79, 83, 85, 86, 89, 90, 91, 97, 99, 102, 103, 106,
    107, 109, 111, 113, 114, 121, 122, 125, 126, 129, 130, 134, 135, 137, 143, 153, 155,
    157, 158, 159, 166, 169]
private def candidate21GroupedFastMask139MultipleActivePart1 : List ℕ :=
  [178, 181, 182, 189, 193, 194, 199, 201, 203, 205, 221, 222, 226, 227, 235, 245, 247,
    249, 250, 251, 258, 270, 273, 274, 281, 289, 291, 293, 295, 297, 314, 318, 319, 327,
    329, 337, 339, 341, 342, 343, 350, 358, 362, 365, 366, 373, 383, 385, 387, 389, 394,
    406, 410, 411, 413, 419, 425, 429, 431, 433, 434, 435, 442, 445]
private def candidate21GroupedFastMask139MultipleActivePart2 : List ℕ :=
  [454, 457, 458, 465, 475, 477, 478, 479, 481, 494, 497, 498, 502, 503, 511, 521, 523,
    525, 526, 527, 534, 541, 549, 567, 569, 590, 595, 610, 613, 618, 634, 641, 659, 665,
    682, 686, 687, 705, 710, 733, 734, 751, 770, 774, 779, 797, 802, 814, 825, 833, 841,
    843, 866, 871, 877, 886, 889, 894, 902, 917, 935, 946, 950, 958]
private def candidate21GroupedFastMask139MultipleActivePart3 : List ℕ :=
  [963, 977, 981, 986, 1009, 1010, 1022, 1027, 1034, 1050, 1055, 1073, 1078, 1093, 1101,
    1117, 1118, 1119, 1142, 1147, 1165, 1169, 1170, 1178, 1190, 1193, 1211, 1217, 1222,
    1234, 1238, 1239, 1257, 1262, 1285, 1303, 1326, 1331, 1349, 1354, 1366, 1369, 1377,
    1385, 1395, 1418, 1423, 1429, 1441, 1446, 1469, 1487, 1505, 1510, 1514, 1515, 1517,
    1533, 1538, 1561, 1579, 1586, 1602, 1607]
private def candidate21GroupedFastMask139MultipleActivePart4 : List ℕ :=
  [1625, 1630, 1653, 1661, 1671, 1694, 1699, 1705, 1717, 1721, 1722, 1745, 1763, 1786,
    1791, 1809, 1814, 1837, 1849, 1855, 1862, 1878, 1883, 1901, 1906, 1929]
private def candidate21GroupedFastMask139MultipleActive : List ℕ :=
  candidate21GroupedFastMask139MultipleActivePart0 ++
          candidate21GroupedFastMask139MultipleActivePart1 ++
        candidate21GroupedFastMask139MultipleActivePart2 ++
      candidate21GroupedFastMask139MultipleActivePart3 ++
    candidate21GroupedFastMask139MultipleActivePart4
private def candidate21GroupedFastMask139MultipleActiveMask : ℕ :=
  freelyPackedNat%[0x20000042000084000408200200000420000,
    0x8400000800020000062002084000008020200000420000840004080002000004,
    0x20002c4200008000200000420020840000080202024004200008400000800020,
    0x0000420000c40042080002400406200008400000e00020200042000084000408,
    0x400600000422000840440080002000404240208400000a020200400420000844,
    0x00008000600000420000c400020800020400042400084000028000202040ea00,
    0x80c64002e8020640240ea2082c40042a8020644040ea0280c40002aa02064004,
    0x0ea0080c60002a8620640240ea0082c66606acca0e68840ea6282c66426acca2]
private def candidate21GroupedFastMask139MultipleR (r : Fin 1932) :=
  BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask139Multiple.cost r) r.val
    (candidate21GroupedFastMask139MultipleStart r)
    candidate21GroupedFastMask139MultipleEdges candidate21GroupedFastMask139MultipleValues
private def candidate21GroupedFastMask139MultipleActiveTest (i : ℕ) : Bool :=
  if h : i < 1932 then candidate21GroupedFastMask139MultipleR ⟨i, h⟩ else true
private theorem candidate21GroupedFastMask139MultipleActivePart0Valid :
    candidate21GroupedFastMask139MultipleActivePart0.all
        candidate21GroupedFastMask139MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask139MultipleActivePart1Valid :
    candidate21GroupedFastMask139MultipleActivePart1.all
        candidate21GroupedFastMask139MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask139MultipleActivePart2Valid :
    candidate21GroupedFastMask139MultipleActivePart2.all
        candidate21GroupedFastMask139MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask139MultipleActivePart3Valid :
    candidate21GroupedFastMask139MultipleActivePart3.all
        candidate21GroupedFastMask139MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask139MultipleActivePart4Valid :
    candidate21GroupedFastMask139MultipleActivePart4.all
        candidate21GroupedFastMask139MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask139MultipleActiveValid :
    candidate21GroupedFastMask139MultipleActive.all
        candidate21GroupedFastMask139MultipleActiveTest =
      true :=
  by
  simp only [candidate21GroupedFastMask139MultipleActive, List.all_append,
    candidate21GroupedFastMask139MultipleActivePart0Valid,
    candidate21GroupedFastMask139MultipleActivePart1Valid,
    candidate21GroupedFastMask139MultipleActivePart2Valid,
    candidate21GroupedFastMask139MultipleActivePart3Valid,
    candidate21GroupedFastMask139MultipleActivePart4Valid, Bool.true_and]
private theorem candidate21GroupedFastMask139MultipleRanges (r : Fin 1932)
    (hg : candidate21GroupedFastMask139Multiple.guard r = true) :
    BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask139Multiple.cost r) r.val
        (candidate21GroupedFastMask139MultipleStart r)
        candidate21GroupedFastMask139MultipleEdges
        candidate21GroupedFastMask139MultipleValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask139MultipleShiftCost
      candidate21GroupedFastMask139MultipleMasks
      candidate21GroupedFastMask139MultipleCover
      candidate21GroupedFastMask139MultipleActive
      candidate21GroupedFastMask139MultipleActiveMask (by decide +kernel)
      (by decide +kernel) candidate21GroupedFastMask139MultipleR _
      candidate21GroupedFastMask139MultipleActiveValid r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask139Multiple.cost v = 0 ∨
      candidate21GroupedFastMask139Multiple.cost v < v.val at hv
  simp only [candidate21GroupedFastMask139MultipleR, BitPlane.rangeCheck, ite_eq_left hv]

theorem candidate21GroupedFastMask139_universal :
    Universal candidate21GroupedFastMask139Matrix.toQuadraticForm' := by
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
    have hRep := candidate21GroupedFastMask139Multiple.represents_of_bitplane_initials
        candidate21GroupedFastMask139Coeffs (by decide +kernel)
        candidate21GroupedFastMask139MultiplePoints candidate21GroupedFastMask139MultipleValues
        candidate21GroupedFastMask139MultipleEdges candidate21GroupedFastMask139MultipleStep
        candidate21GroupedFastMask139MultipleStart candidate21GroupedFastMask139MultipleNumbers
        candidate21GroupedFastMask139MultipleSteps (by decide +kernel)
        candidate21GroupedFastMask139MultipleRanges (n := k) hk (by trivial) (by
          apply decide_eq_true
          change (k % 1932) % 4 ≠ 0 ∧ (k % 1932) % 23 ≠ 0
          simpa only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 1932),
            Nat.mod_mod_of_dvd k (by decide : 23 ∣ 1932)] using And.intro hk4 hk23)
    simpa only [heq] using hRep
  · have hRep := candidate21GroupedFastMask139Unit.represents_of_bitplane_initials
        candidate21GroupedFastMask139Coeffs (by decide +kernel)
        candidate21GroupedFastMask139UnitPoints candidate21GroupedFastMask139UnitValues
        candidate21GroupedFastMask139UnitEdges candidate21GroupedFastMask139UnitStep
        candidate21GroupedFastMask139UnitStart candidate21GroupedFastMask139UnitNumbers
        candidate21GroupedFastMask139UnitSteps (by decide +kernel)
        candidate21GroupedFastMask139UnitRanges (n := n) hn (p) (by
          apply decide_eq_true
          change (n % 84) % 4 ≠ 0
          simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 84)] using hn4)
    simpa only [one_mul] using hRep

theorem candidate21GroupedFastMask139_target_universal :
    Universal (candidate21FullUpgradeQuadTarget 139).toQuadraticForm' :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := candidate21FullUpgradeQuadTarget 139) (B :=
      candidate21GroupedFastMask139Matrix) (by decide +kernel)
  rw [he]
  exact candidate21GroupedFastMask139_universal

end Freely290
