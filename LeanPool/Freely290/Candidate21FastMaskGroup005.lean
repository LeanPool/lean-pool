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

/-! # Candidate 21 fast mask group 005

Finite checks and representation data for escalation candidate 21.
-/


@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 21 grouped fast mask 147 computation. -/
def candidate21GroupedFastMask147Matrix : ShiftQuaternary :=
  ![![1, 0, -2, -8], ![0, 2, -3, -2], ![0, 0, 5, 8], ![0, 0, 0, 23]]

/-- The packed integer data used for candidate 21 grouped fast mask 147 embedding. -/
def candidate21GroupedFastMask147Embedding : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 98], ![0, 1, 1, 16], ![0, 0, 1, 6], ![0, 0, 0, 23]]

theorem candidate21GroupedFastMask147Embedding_checked :
    matrixSubformCheck candidate21GroupedFastMask147Matrix
        (scaledTernaryPlusMatrix oneTwoThreeCrossTwentyThreeMatrix 1 3335)
        candidate21GroupedFastMask147Embedding =
      true :=
  by decide +kernel

/-- The packed integer data used for candidate 21 grouped fast mask 147 local. -/
abbrev candidate21GroupedFastMask147Local :=
  detFortySixShiftWord7

/-- The packed integer data used for candidate 21 grouped fast mask 147 unit guard. -/
def candidate21GroupedFastMask147UnitGuard (r : Fin 84) : Bool :=
  decide (r.val % 4 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 147 unit masks. -/
def candidate21GroupedFastMask147UnitMasks : List ShiftMaskRow :=
  [⟨0, 0xeea6eeeeaeeeeee6ee6ea⟩, ⟨1, 0x4800004000000800804⟩]
private def candidate21GroupedFastMask147UnitShiftCost (w : ℕ) :=
  3335 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 147 unit. -/
def candidate21GroupedFastMask147UnitRows (r : Fin 84) :=
  ShiftMaskRow.select candidate21GroupedFastMask147UnitMasks r.val
private theorem candidate21GroupedFastMask147UnitCover :
    detFortySixShiftWord7FastUnitRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask147UnitMasks =
      detFortySixShiftWord7FastUnitRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask147UnitGood (r : Fin 84)
    (hr : candidate21GroupedFastMask147UnitGuard r = true) :
    candidate21GroupedFastMask147Local.localGood
        ((r.val : ℤ) - (3335 : ℤ) * (candidate21GroupedFastMask147UnitRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 84) (by decide) detFortySixShiftWord7.localGood
      (detFortySixShiftWord7.localGood_mod (P := 84) (by decide) (by decide))
      detFortySixShiftWord7FastUnitValues candidate21GroupedFastMask147UnitShiftCost
      candidate21GroupedFastMask147UnitMasks candidate21GroupedFastMask147UnitCover
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask147UnitShiftCost,
    candidate21GroupedFastMask147UnitRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 147 unit. -/
def candidate21GroupedFastMask147Unit :
    NaturalShiftCase candidate21GroupedFastMask147Matrix oneTwoThreeCrossTwentyThreeMatrix
      1 3335 84
    where
  period_pos := by decide
  change := candidate21GroupedFastMask147Embedding
  change_checked := candidate21GroupedFastMask147Embedding_checked
  rows := candidate21GroupedFastMask147UnitRows
  guard := candidate21GroupedFastMask147UnitGuard
  allowed := fun k ↦ k % 23 ≠ 0
  good := candidate21GroupedFastMask147Local.localGood
  good_mod :=
    candidate21GroupedFastMask147Local.localGood_mod (P := 84) (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [one_mul, oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask147Local.represents_unit_of_multiple_shift (c := 3335)
        (w := w) (by decide) h hg
  rows_checked := candidate21GroupedFastMask147UnitGood

/-- The packed integer data used for candidate 21 grouped fast mask 147 multiple guard. -/
def candidate21GroupedFastMask147MultipleGuard (r : Fin 1932) : Bool :=
  decide (r.val % 4 ≠ 0 ∧ r.val % 23 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 147 multiple masks. -/
def candidate21GroupedFastMask147MultipleMasks : List ShiftMaskRow :=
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
      freelyPackedNat%[0x20080062240044600088a00200800662000,
        0xc4600080c00204800622000c0602088c00200c00622400c4200088800200a006,
        0x6200084600088c04220800622000c4600088c00200400622000c4200088e0020,
        0x080022200084600080c04200800622000c460208a400200000622400c4600008,
        0x800200800262000c4600088c00200800622000c460008a400200c00622000442,
        0x00008c0020080062200084600088c04204800622000c0600088c002000006220,
        0x0044600088c00200a00222000c4600088c00224800622000c060008a40020080,
        0x0622000c4600008e00200a00622000c4600080c00220800622000c4602088c00]⟩,
    ⟨2,
      freelyPackedNat%[0x44800088020000040224080448000880200,
        0x2200022408044800088000002040204080448000880200024402240c00480008,
        0x8020022040224080408000880200020402200804480008802000244026408044,
        0x8000880200020002240804080008802000204020488044800088020002040264,
        0x0804480008802002206002408044800088020002040224880448000880200000,
        0x4022408044800088020002060024080408000880000020402240804480008802,
        0x00000402640c0048000880200020402240804480008800000204022088044800,
        0x0880200020402240c00480008802000202002408044800088020002040200080]⟩,
    ⟨3,
      freelyPackedNat%[0x80000000400000000000000,
        0x0004000000000000000022000000000000000000000000000000004004000000,
        0x0000040000000000000000000020000000000000028000000000000000000000,
        0x0000400000400400000000000000000000000000000000280000000000000080,
        0x4000000004000000000420000000000000002000000000000000000000000800,
        0x0008000000000000000040000200000000000004200000000000000028000000,
        0x0080000000000400000400000000040000000000000002000000000000000000,
        0x0000000000000800004000000000000004020000000000000400000000000000]⟩,
    ⟨4,
      freelyPackedNat%[0x80004000008200000000020800040000082,
        0x0000040802080004400008200000400020800040000082000000000208000400,
        0x0008000000400020800004000082000004000228000400000820000040002080,
        0x0040000082000044080208000400000820000040002080004000008200000000,
        0x0208000400000820000040002080004400008200000400000800040000082000,
        0x0040002080004000008200000400020800040000082040004000008000400000,
        0x8200000400020800040000080000004000208000000000820400040002280004,
        0x0000082000004000208000400000800000040802080000000008200000400002]⟩,
    ⟨5,
      freelyPackedNat%[0x20000000000000000000004000000000000,
        0x0000200000000000000020000000000000000000000000000000000000000000,
        0x0000000000000000000000000200000000000002000000000000000000000400,
        0x0000000000000400000000000000000000000000000000000000000000000000,
        0x0000000000000000004000000000000000020000000000000000000000000000,
        0x0000000000000000000000002000000000000000000000000000000000000000,
        0x0000000000000000000000000000420000000000000000000000000000020000]⟩,
    ⟨6,
      freelyPackedNat%[0x4000000000000000000000000000000000000000,
        0x0000000000000000040040000000000000000000000000000000000000000000,
        0x0000000000000000000000400000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000400000000000020000000000000004,
        0x0000000000000000000000000000000040000000000000000000200000000000,
        0x0000000000000000000000000000000000000000400000000000000000000000,
        0x0000000000000000000000000000000000000000000004000000000000000020]⟩,
    ⟨7,
      freelyPackedNat%[
        0x2000400000000000000000,
        3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000020,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0002000000000000000000000000000000000000000000000000000400000000,
        0x0000000000000000000000000000000000000000000000000000000000004000
  ]⟩,
    ⟨8,
      freelyPackedNat%[
        0x40000000000000000000000000000,
        5 × 0x0000000000000000000000000000000000000000000000000000000000000000
  ]⟩]
private def candidate21GroupedFastMask147MultipleShiftCost (w : ℕ) :=
  145 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 147 multiple. -/
def candidate21GroupedFastMask147MultipleRows (r : Fin 1932) :=
  ShiftMaskRow.select candidate21GroupedFastMask147MultipleMasks r.val
private theorem candidate21GroupedFastMask147MultipleCover :
    detFortySixShiftWord7FastMultipleRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask147MultipleMasks =
      detFortySixShiftWord7FastMultipleRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask147MultipleGood (r : Fin 1932)
    (hr : candidate21GroupedFastMask147MultipleGuard r = true) :
    candidate21GroupedFastMask147Local.quotientGood
        ((r.val : ℤ) -
          (145 : ℤ) * (candidate21GroupedFastMask147MultipleRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 1932) (by decide) detFortySixShiftWord7.quotientGood
      (detFortySixShiftWord7.quotientGood_mod (P := 1932) (by decide) (by decide)
        (by decide))
      detFortySixShiftWord7FastMultipleValues
      candidate21GroupedFastMask147MultipleShiftCost
      candidate21GroupedFastMask147MultipleMasks
      candidate21GroupedFastMask147MultipleCover (by decide +kernel) r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask147MultipleShiftCost,
    candidate21GroupedFastMask147MultipleRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 147 multiple. -/
def candidate21GroupedFastMask147Multiple :
    NaturalShiftCase candidate21GroupedFastMask147Matrix oneTwoThreeCrossTwentyThreeMatrix
      23 145 1932
    where
  period_pos := by decide
  change := candidate21GroupedFastMask147Embedding
  change_checked := candidate21GroupedFastMask147Embedding_checked
  rows := candidate21GroupedFastMask147MultipleRows
  guard := candidate21GroupedFastMask147MultipleGuard
  allowed := fun _ ↦ True
  good := candidate21GroupedFastMask147Local.quotientGood
  good_mod :=
    candidate21GroupedFastMask147Local.quotientGood_mod (P := 1932) (by decide)
      (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask147Local.represents_quotient hg
  rows_checked := candidate21GroupedFastMask147MultipleGood

private def candidate21GroupedFastMask147Coeffs : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 23, 0, -2, -8, -3, -2, 8⟩

private def candidate21GroupedFastMask147UnitPoints : BitPlane.Vector :=
  ⟨⟨[281262306265907303594174974991315948969283181635159758539769539623126220,
        324511726285983561697487751754228222914787023861038802140840354942315118,
        123411237458899397435427651117955004795163625519058946043320093068869198,
        141231368288599160213088955125745472464351854179011720229890763398766028,
        178428328040960641008262932187017564379854089846939544290485451090054432,
        196837266364802255577133819706334138684572610837954365359515668448870400],
      [0, 1208925819614629174706176]⟩,
    ⟨[131133608844443561170081387346607051399133178363582531180682464285032448,
        189799430222669190575613873898233702052430689051243451498151280624141324,
        24156227412752808589112118086197493430126228674848057174713111872537608,
        454172113377495294745061504177905433862584415127610207306177708032,
        55215234521830813182376535214629557716433583278103814410093675346788352,
        20705239040373285157666768111243769204496192349591213948846315157848064],
      [29315851084792578817660947680850130558604393531569585718334846502304627,
        224109613543008715241229240273829667167017395273282526655509407358548960,
        222687687903341924334348303811349566905190001980562280247661856778480114,
        30057037289621421124686047006751489484105340798387221004297033168732304,
        30191994113968844794756869136802270104025317824329526529357096596582912,
        221718601391353035616572932577311080348846093403449609793541980557410304]⟩,
    ⟨[302426555524250810430850816929519151247695552372461976435673243633720460,
        221288927240766310353731062096604393541156105956646091234126362141268100,
        117762976190519385604628270392676424146032094638051017115698954888331264,
        215679573337205118357427464548490226821484885682369347537557377777664,
        26328072917139296674479506920917618220928575675972489787203387392],
      [784637716969007021646064394094824661960997889551963783168, 1125899906842688]⟩,
    ⟨[], [784637716969007021646064394094824661960999015451870625856]⟩⟩
private def candidate21GroupedFastMask147UnitValues : BitPlane.Words :=
  [803469022128033636133651472480373401344258117677701253824512,
    441711766194596082395824375185729628956870974218904739530401550323154943,
    147237255398198694131941945562455652843520394040010169576409591716686506,
    176684706478320514371608031757609372039926821628043508898058230112767180,
    77949135210858336247623425658238109680835583919565451102698741383715418,
    127185489098776839124096264904044483562851371434642246395665424715649900,
    378606233947182400625748571242167268359318846881803018315833890230875866,
    252410574960492078329830658599314358784132645962191314043195836757105516,
    49079085132107977693434105328783641173021635987067569213593584151239792,
    54364525069411913752727008979575725607039306751615607228793721393258368,
    386511272103299092682138599058462833399148071277983050330340472848900096,
    441698286222065951578129344441071953487727314053222089340684481436057600]
private def candidate21GroupedFastMask147UnitEdges : ℕ :=
  220855883096896306686846709273160657839277096723343061513533854503141375
private def candidate21GroupedFastMask147UnitStep : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate21GroupedFastMask147UnitStartPacked : Array ℕ :=
  #[1961594292308337738698684194764775155424839879144002027520,
    2676089423823674776984286192717803380717649920, 240576249632526251834998784]
private def candidate21GroupedFastMask147UnitStart (r : Fin 84) : ℕ :=
  ((candidate21GroupedFastMask147UnitStartPacked.getD (r.val / 32) 0) >>>
      (8 * (r.val % 32))) %
    256

private theorem candidate21GroupedFastMask147UnitNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask147Coeffs
            candidate21GroupedFastMask147UnitPoints).check
        ⟨candidate21GroupedFastMask147UnitValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask147UnitSteps :
    BitPlane.stepCheck candidate21GroupedFastMask147UnitValues
        candidate21GroupedFastMask147UnitEdges candidate21GroupedFastMask147UnitStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask147UnitActive : List ℕ :=
  [2, 11, 23, 50, 71, 74]
private def candidate21GroupedFastMask147UnitActiveMask : ℕ :=
  0x4800004000000800804
private def candidate21GroupedFastMask147UnitR (r : Fin 84) :=
  BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask147Unit.cost r) r.val
    (candidate21GroupedFastMask147UnitStart r) candidate21GroupedFastMask147UnitEdges
    candidate21GroupedFastMask147UnitValues
private theorem candidate21GroupedFastMask147UnitRanges (r : Fin 84)
    (hg : candidate21GroupedFastMask147Unit.guard r = true) :
    BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask147Unit.cost r) r.val
        (candidate21GroupedFastMask147UnitStart r) candidate21GroupedFastMask147UnitEdges
        candidate21GroupedFastMask147UnitValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask147UnitShiftCost
      candidate21GroupedFastMask147UnitMasks candidate21GroupedFastMask147UnitCover
      candidate21GroupedFastMask147UnitActive candidate21GroupedFastMask147UnitActiveMask
      (by decide +kernel) (by decide +kernel) candidate21GroupedFastMask147UnitR _
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask147Unit.cost v = 0 ∨
      candidate21GroupedFastMask147Unit.cost v < v.val at hv
  simp only [candidate21GroupedFastMask147UnitR, BitPlane.rangeCheck, ite_eq_left hv]

private def candidate21GroupedFastMask147MultiplePoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x111315125f0a269b4c824520695b,
          0x0ce424d4f323864dbc212c280b129310a3ec542ce8711317d8992e7a8b3a8342],
        freelyPackedNat%[0xd54c02a0c3c9edb6e82be2d220c,
          0xe512c39c85e0d8329d4b4d0028d4b7bed38d25b096799ae8e768605d5a6e3b40],
        freelyPackedNat%[0x1dbe093b58f80a72f36d6700bc3a,
          0x57c04f03108281d172e614a7e79332635ee3b23c4dd9a9621ca44c1fb1f7a858],
        freelyPackedNat%[0x1708101fc0606c69b923674545e3,
          0x5d2f4477feb87c2c9e0a160b5a4202ab946dcf197f2c804e7854b241beaff398],
        freelyPackedNat%[0xe31422f06d7f92b012c54db7c1c,
          0x0cc10c83456b4242605cf29bdedd815067240e0d5cb73597a60ea857af5c4410],
        freelyPackedNat%[0x1e20d24fcbbce793cfac92100810,
          0xae150fd26146386f9db70b5c20001c143d368f0cd8bdf4f999f156a040044c02],
        freelyPackedNat%[0x1573d94024070521d0c30218c0c,
          0x3c0706f7cb647baccfb1ffe3dfdfcbefc5c9709303400500400a000010000e00],
        freelyPackedNat%[0xe5e2fcfddafdfa4e283d5de7be7,
          0xc03ba1981018800800000000000a18504011080101421100400a010050044600],
        freelyPackedNat%[0x180002000000070000022000000,
          0x0100022000010010000800000000000006000000000000000000020000000810]],
      [713623846352985011131543897642353555004194852,
        freelyPackedNat%[0x20000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000001],
        713623846352979940529142984724747568191373344, 5070602400912917605986812821504]⟩,
    ⟨[freelyPackedNat%[0x410008020000008406700040010,
          0x200460040c03c0a002800b84002580000a05c400020560018282000500081240],
        freelyPackedNat%[0xc3a16202083c000415e4a002068,
          0x48940000300dc0201200a48202064c0400419020206a10010200114a00088200],
        freelyPackedNat%[0x30142220818000013f42002060,
          0x000400400c05c0a00000ab0600070804020c140c622261038200110980208240],
        freelyPackedNat%[0x2a02a002820000012840000001,
          0x200400040807c0a00080a004000604040041c404604b40020002100200200200],
        freelyPackedNat%[0x42212a00000c00000570a040029,
          0x48142040340000880200020402018c000a00142c024850028280114c00000000],
        freelyPackedNat%[0x42812000201000044730a040050,
          0x0804404000040080020084840000440008058020204200000000010000000000],
        freelyPackedNat%[0x828100002024008057c08000018,
          0x208040042c024000100020000022000002000000000210000000010000000000],
        freelyPackedNat%[0x30000020010008000000000000,
          0x0080000010080000000000000000000400040000000000000200000000000000]],
      [freelyPackedNat%[0x3c58815cc6c21e1ba8005eadb04,
          0x960b1a1343901e43e849403941c03061b58003808d108c544544622067130993],
        freelyPackedNat%[0x1300a14d45603f751a00b4f14406,
          0x11690c39c2e00643a4784070a5500383d4b22943180086b06d71eea075d724a3],
        freelyPackedNat%[0x3c5c84140042867b80091e88e82,
          0x902188b102a01a5600261050d080010230902a11010082182d4026b042426102],
        freelyPackedNat%[0x3c4e94000202223180035d21184,
          0x050a011180001801296050588d10108a751223038c800c207434c88041050c2c],
        freelyPackedNat%[0x12842009446c2ca6088021411e00,
          0x10428ea341f01e0461081039948012e984000a90119084682505aa1050840c1a],
        freelyPackedNat%[0x340010458480ef1100021aa8b86,
          0x0402121100202200600c4038210010507032014085000e044000000000040412],
        freelyPackedNat%[0x180004495402047380010218404,
          0x12401b0082900543004a00000008201000100800000004000000000040004c02],
        freelyPackedNat%[0x1001c01008301040000000100000,
          0x0102010000100010000400002000100001000050000000000000000000000008],
        1532495540865888858358347027150309183618739122183602176]⟩,
    ⟨[freelyPackedNat%[0x8018008009c01400413010006,
          0x40d44008180140002c00a00802030c0000461000000002018100104202000002],
        freelyPackedNat%[0x1880000011000006,
          0x0010000018010000000020000000000020000000000002000000020000000000],
        freelyPackedNat%[0x10000000001000000010000,
          0x02d000000000c000200002000002000000060000020004008000000200080000],
        freelyPackedNat%[0x10000000801000000000000,
          0x8010000000010000000002000000000000060000020000000000000000000000],
        freelyPackedNat%[0x2010000,
          0x80c000000000c000200002000000000000000000020004000000100200000000],
        freelyPackedNat%[0xc00000002000000,
          0x0210000000010000000020000000000000000000000000000000000000000002]],
      [freelyPackedNat%[0x1eb2363bb7e3431e3d7b6c6e6479,
          0x39282ce5e52e14add2e94dc70d34e317ca29ee6f6c6ff9723ebbedbdcd7496f5],
        freelyPackedNat%[0x91e47040c82000828b48888b21,
          0x040094128340234211871036d00412e8019029109096c08c4043800874865390],
        freelyPackedNat%[0x100000004000000000,
          0x0000000000000000000004000000400000810040000000000020000000000008]]⟩,
    ⟨[freelyPackedNat%[0x20000000000000000020000000,
          0x0102032000000010001800000000000000000000000000000000000000000000],
        freelyPackedNat%[0x100000000000000000000000000,
          0x0000000000000000001800000000000004000000000000000000000000000000],
        freelyPackedNat%[0x70000000000000,
          0x0000000000100000000000000000000000000000000000000000000000000800]],
      [freelyPackedNat%[0x1edffeffffffe38efffbdcfefff9,
          0x7c2dfcdfe7ee3fefdfe7ddfffdfffffffbf9fffffdfff9ff7fffeffdfff7f7fd]]⟩⟩
private def candidate21GroupedFastMask147MultipleValues : BitPlane.Words :=
  [freelyPackedNat%[0x17c6dcc7b3761b03b661c3dfb2c9,
      0x383bdfc3a4e1b9be77fe5595f8df23f9187f93fc75e4f9ca9f5f5c5dfca9f0bf],
    freelyPackedNat%[0xbfd6b7f5ebdfdff5dbebf7d5db7,
      0xf7dfabfd5fdfefdda95ffb6abfecdc9fff9e6c9fdb9b27bff4acf3b79bff6f5f],
    freelyPackedNat%[0x1c907ea217e0d5d6e02bd58894fa,
      0x828ef6aa15ead088934bcfde624a49cbb2acd631314a7499b195caf3366caac9],
    freelyPackedNat%[0x131a0a83753b18666577597208ac,
      0xb6ff4f0c98d371edfecc92a331031095d4e956a67d9fd8b2ad29672d5d4e5c92],
    freelyPackedNat%[0x1ab34dd1ae6cd2ad4930774b59dd,
      0x98669567299723f82f647e8f90f9174bca1cd16f22be0c0feb04ed1734bada95],
    freelyPackedNat%[0x1ce39e15c78ee0b68eba996d1e0f,
      0xc2ab1e48369b99311ab664cb6a918572932e955264af51533a3579ae413b8ce6],
    freelyPackedNat%[0x1f3c1eee07f104baf0a7de901de0,
      0x813fe4723d7c61415ed8b7228ea1a77cec77388448bbdf85cc5a4a3487a31fc4],
    freelyPackedNat%[0xd55846c92e4aae89a058d8c7755,
      0xeb72b51357a94a4a6a8a3f3be4d7d2cc3552da4c898d4b19cd9672b8b637aaf2],
    freelyPackedNat%[0x1f0feba5602180e49ab6c7e661aa,
      0x14c204ca17a50f9b8cf8c7ccd71c0ca4836814a60e0c611e4fe27e3f17c7f912],
    freelyPackedNat%[0x9a9330e4488ac48d338ead7b9cb,
      0x1978da93b9c873ec0f0cf80f27ea1750bd951756f14d941ff2087cc047fc4218],
    freelyPackedNat%[0x109e3c2b8f2e00a71c3f22e8360f,
      0xe0fe1e4c2e197c180ffb000fd80a0fab03151fa8014feae0420a7dffa804460a],
    freelyPackedNat%[0x1e403fd00fd0009fe03fdd003ff0,
      0x01fde2003fe680180fe7fff0000a1ffff8eae000014fffffbdf5800000044e1a],
    freelyPackedNat%[0x903fdbf82150d7ffc0121037fb,
      0xfe8100902ff6ffeff0140000200017abbaeaf7aefff21500420a010050000410],
    freelyPackedNat%[0x1e4fc000082150cfffffcdefc000,
      0x018301b03fefffe7fff3ffffdff5f0000600000001421500420a03005004420a],
    freelyPackedNat%[0x90002400000097ffffedeff7fb,
      0xfefdfedfd009000800040000200a185443150851000000000000020000000410],
    freelyPackedNat%[0x1e4fffdbf7deaf30000020000000,
      0x018301b010190018000c0000200a08544115085101421500420a01005004420a],
    freelyPackedNat%[0x90002408215058000032100804,
      0x0102012000100010000800000000100002000000000000000000020000000410],
    freelyPackedNat%[0x120000000000060000000000000,
      0x0000020000000000001000000000000004000000000000000000000000000800]]
private def candidate21GroupedFastMask147MultipleEdges : ℕ :=
  freelyPackedNat%[0xd800120410a83c000019080402,
    0x00c181d8080c800c000e000010050c2a238a842880a10a80210501802802270d]
private def candidate21GroupedFastMask147MultipleStep : List Bool :=
  [false, false, true, false, true, false, false, true, true, false, true, true, false,
    true, false, true]

private def candidate21GroupedFastMask147MultipleStartPacked : Array ℕ :=
  #[freelyPackedNat%[0x50000,
      0x0000002600000442000078001a00060200000038180000028000400000000000],
    freelyPackedNat%[0x11800440,
      0x0000844000000003e000e80000000000036000d0640000000602e00000582a00],
    679769281503207698988071247700312582831810521540303817052232962309715412992,
    freelyPackedNat%[0x108820,
      0x0001007e00000000000000f478001d80074001c0dc00001b0d400001a0006400],
    freelyPackedNat%[0x27800000,
      0x0270000000000000000000009a00259240000000008e00231140000001108600],
    freelyPackedNat%[0x2d164ae0,
      0x00000000002a95000000014c0000290000000000000000001400000000000000],
    freelyPackedNat%[0xc40,
      0x00000000000018400000000000000017cbc002e800b8000016c0000000000000],
    1484151534435234396095145579172066152685445904402381594464610522046790631424,
    freelyPackedNat%[0x3b000000,
      0x03a800e60000000e200379b80000001b40000360000000000000000001a80000],
    3568202861290721478104511223628986257599670965549428234734300312951848960,
    freelyPackedNat%[0x228000,
      0x0000000000448000000440000000000000000000010e00428000000000010600],
    freelyPackedNat%[0x254000,
      0x00000000004a00124000000000004823c0000002380000468000000000000000],
    freelyPackedNat%[0x1380,
      0x0000000000000013600000000000002680000002640000002612e00000012c00],
    4499938618107447589893293196493128325941932781678368747325787839192367104,
    freelyPackedNat%[0x2b5580,
      0x0002ac0000000000000552a5500000000000053a980000002940000520000000],
    freelyPackedNat%[0x5b800000,
      0x0000016c005a8000000000016200000000000002c00000000000000002bd5c00],
    freelyPackedNat%[0x5f0017a0,
      0x05e0000000002ec00000000000005d00000005c8000000000000000000017000],
    freelyPackedNat%[0x325900,
      0x0000018e0000318000000000000062801840000000000060b000000002fc0000],
    freelyPackedNat%[0x19a0,
      0x0660000000000019600000000000003280000000000000000000000000000000],
    freelyPackedNat%[0x348000,
      0x0000000000000000000003459e00000000000000000000000000000003380000],
    5974701620693921887455335881494768432107422124574326680622356797132374016,
    45545043253921499121236940632214924379198542510029222657673658368,
    freelyPackedNat%[0x6f800000,
      0x0000000000000000000000000000003780000000000000000000000000000000],
    90792000174092905050200922925533657958167684614062810345766912,
    706384663367870684695771274129226108721662479781593088,
    3364076811338043763526598441414516854135529339944570285574173332412240494592,
    1414733584936314024821166918069361963026942701723136,
    98826689721927901956501964247076002296798983705527127940005888,
    freelyPackedNat%[0x1f80,
      0x00000000007d8000000000000000000000000000000000003e80000003e40000],
    1490731670099170943702604819765013550519249841160192,
    7177816200662186338932146096768106470549317809960521669428256864146030592,
    freelyPackedNat%[0x420000,
      0x0000020e00000000000830000000000000000000000000000000000004140000],
    329292052894104742889682632704,
    freelyPackedNat%[0x438000,
      0x0000000000000000000000000000000000000000000000868000000000021800],
    214990734436993828052202817430136242015667965638787144351744,
    freelyPackedNat%[0x22c0,
      0x0000000000000000000000000000000000000000000000004540000000022600],
    7800267449313360310511418141097215703542087721484818754812745383631912960,
    4070815637249397495359917444988644962919406966585286498010124009719723982848,
    freelyPackedNat%[0x93000000,
      0x0000024a000049000000000000000000000000048c0000004880000004840000],
    118913415275165280390130290657806451798323445417224762717896704,
    freelyPackedNat%[0x4ac000,
      0x0000000000000000000000000000000025400000000000948000000000000000],
    4254567731986349701027895458789476429954684593963981054995156900113922654208,
    1765493977895730725190051277921269887744366511915008,
    8585772455407461351570625170676712688021060872352650355013858882192670720,
    64380365805192189961723410261632201628931320488853672564849901568,
    freelyPackedNat%[0xa0800000,
      0x0004fc0000000000000000000000004f67600004e80000000000000000000000],
    129760247073913464750013438956548880153667891759289889263190016,
    975768645160702725366587600482453778111429991806795776,
    4636206697978480480826572641949418185531317745806430538957414022083847913472,
    1929182161276791852028863979185493585945830956896768,
    14504195607638081869389623491285460250001408,
    freelyPackedNat%[0x2a00,
      0x0000000000a78000000000000000000000000000000000005380000000000000],
    freelyPackedNat%[0x550000,
      0x00000000000000000000000000000054c000000002a200000000000000000000],
    freelyPackedNat%[0x560000,
      0x0000000000000000000000000000000000000ab800000000002ac00000000000],
    18710202987002545053130660696168078749980880170663035294236953016532992,
    432041073710597715986502123520,
    freelyPackedNat%[0x580000,
      0x0000000000000000000000000000000000000000000000af800000000002bc00],
    277761751790860639175052148932622772041647490614548393623552,
    freelyPackedNat%[0x2d20,
      0x000000000000002cc000000000000000000000000000000058c0000000000000],
    10021335695539898619355265512026240956959010227591401278095985221543395328,
    230712409241537751072399983378432]
private def candidate21GroupedFastMask147MultipleStart (r : Fin 1932) : ℕ :=
  ((candidate21GroupedFastMask147MultipleStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask147MultipleNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask147Coeffs
            candidate21GroupedFastMask147MultiplePoints).check
        ⟨candidate21GroupedFastMask147MultipleValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask147MultipleSteps :
    BitPlane.stepCheck candidate21GroupedFastMask147MultipleValues
        candidate21GroupedFastMask147MultipleEdges
        candidate21GroupedFastMask147MultipleStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask147MultipleActivePart0 : List ℕ :=
  [1, 5, 7, 10, 11, 14, 15, 17, 19, 21, 22, 25, 30, 33, 34, 37, 38, 42, 43, 45, 51, 53,
    57, 58, 61, 63, 65, 66, 67, 74, 79, 83, 85, 86, 89, 90, 91, 97, 99, 102, 103, 106,
    107, 109, 111, 113, 114, 121, 122, 125, 126, 129, 130, 134, 135, 137, 142, 143, 145,
    155, 159, 166, 175, 178]
private def candidate21GroupedFastMask147MultipleActivePart1 : List ℕ :=
  [182, 183, 189, 190, 191, 198, 201, 203, 205, 206, 214, 221, 229, 235, 237, 247, 251,
    258, 267, 270, 274, 275, 277, 281, 283, 287, 290, 293, 297, 298, 306, 313, 314, 321,
    327, 329, 339, 343, 350, 359, 362, 366, 367, 373, 375, 382, 385, 389, 390, 394, 398,
    405, 413, 419, 421, 431, 434, 435, 442, 451, 454, 458, 459, 465]
private def candidate21GroupedFastMask147MultipleActivePart2 : List ℕ :=
  [466, 467, 474, 477, 478, 481, 482, 490, 497, 503, 505, 511, 513, 523, 527, 534, 539,
    541, 543, 546, 550, 551, 557, 559, 566, 569, 573, 574, 590, 597, 603, 605, 610, 625,
    626, 638, 643, 649, 665, 666, 686, 689, 694, 695, 718, 735, 741, 755, 758, 770, 773,
    779, 781, 787, 810, 827, 833, 850, 873, 877, 879, 886, 898, 902]
private def candidate21GroupedFastMask147MultipleActivePart3 : List ℕ :=
  [919, 925, 941, 942, 946, 965, 970, 971, 986, 994, 1011, 1017, 1022, 1031, 1034, 1057,
    1063, 1086, 1091, 1093, 1103, 1109, 1121, 1126, 1149, 1155, 1177, 1178, 1190, 1195,
    1201, 1211, 1218, 1222, 1226, 1238, 1241, 1247, 1262, 1270, 1287, 1293, 1310, 1333,
    1339, 1362, 1379, 1381, 1385, 1394, 1402, 1425, 1431, 1450, 1453, 1454, 1466, 1471,
    1477, 1494, 1517, 1523, 1546, 1563]
private def candidate21GroupedFastMask147MultipleActivePart4 : List ℕ :=
  [1569, 1586, 1609, 1615, 1638, 1655, 1661, 1673, 1678, 1694, 1701, 1707, 1726, 1730,
    1747, 1753, 1763, 1770, 1793, 1799, 1822, 1839, 1845, 1862, 1877, 1885, 1891, 1914,
    1931]
private def candidate21GroupedFastMask147MultipleActive : List ℕ :=
  candidate21GroupedFastMask147MultipleActivePart0 ++
          candidate21GroupedFastMask147MultipleActivePart1 ++
        candidate21GroupedFastMask147MultipleActivePart2 ++
      candidate21GroupedFastMask147MultipleActivePart3 ++
    candidate21GroupedFastMask147MultipleActivePart4
private def candidate21GroupedFastMask147MultipleActiveMask : ℕ :=
  freelyPackedNat%[0x80004000008202000400020800040000082,
    0x0000040802080004400008204000420020800040000082000004000208000400,
    0x0008200000400020840064000082000004040228000400000820000040002080,
    0x0040400082400444080208400600000820000042002080284000008200000480,
    0x4208000404000c2000046000208000440040a200000400020800040000082824,
    0x004800208000400000c240000600020840060004282040006240a0c4a8408802,
    0x82820406640e0c48040c80282020446240a0c48040880282060406248a2c4804,
    0x0880282020406a40e0c480408802c2c66606acca0e68840ea6282c66426acca2]
private def candidate21GroupedFastMask147MultipleR (r : Fin 1932) :=
  BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask147Multiple.cost r) r.val
    (candidate21GroupedFastMask147MultipleStart r)
    candidate21GroupedFastMask147MultipleEdges candidate21GroupedFastMask147MultipleValues
private def candidate21GroupedFastMask147MultipleActiveTest (i : ℕ) : Bool :=
  if h : i < 1932 then candidate21GroupedFastMask147MultipleR ⟨i, h⟩ else true
private theorem candidate21GroupedFastMask147MultipleActivePart0Valid :
    candidate21GroupedFastMask147MultipleActivePart0.all
        candidate21GroupedFastMask147MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask147MultipleActivePart1Valid :
    candidate21GroupedFastMask147MultipleActivePart1.all
        candidate21GroupedFastMask147MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask147MultipleActivePart2Valid :
    candidate21GroupedFastMask147MultipleActivePart2.all
        candidate21GroupedFastMask147MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask147MultipleActivePart3Valid :
    candidate21GroupedFastMask147MultipleActivePart3.all
        candidate21GroupedFastMask147MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask147MultipleActivePart4Valid :
    candidate21GroupedFastMask147MultipleActivePart4.all
        candidate21GroupedFastMask147MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask147MultipleActiveValid :
    candidate21GroupedFastMask147MultipleActive.all
        candidate21GroupedFastMask147MultipleActiveTest =
      true :=
  by
  simp only [candidate21GroupedFastMask147MultipleActive, List.all_append,
    candidate21GroupedFastMask147MultipleActivePart0Valid,
    candidate21GroupedFastMask147MultipleActivePart1Valid,
    candidate21GroupedFastMask147MultipleActivePart2Valid,
    candidate21GroupedFastMask147MultipleActivePart3Valid,
    candidate21GroupedFastMask147MultipleActivePart4Valid, Bool.true_and]
private theorem candidate21GroupedFastMask147MultipleRanges (r : Fin 1932)
    (hg : candidate21GroupedFastMask147Multiple.guard r = true) :
    BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask147Multiple.cost r) r.val
        (candidate21GroupedFastMask147MultipleStart r)
        candidate21GroupedFastMask147MultipleEdges
        candidate21GroupedFastMask147MultipleValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask147MultipleShiftCost
      candidate21GroupedFastMask147MultipleMasks
      candidate21GroupedFastMask147MultipleCover
      candidate21GroupedFastMask147MultipleActive
      candidate21GroupedFastMask147MultipleActiveMask (by decide +kernel)
      (by decide +kernel) candidate21GroupedFastMask147MultipleR _
      candidate21GroupedFastMask147MultipleActiveValid r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask147Multiple.cost v = 0 ∨
      candidate21GroupedFastMask147Multiple.cost v < v.val at hv
  simp only [candidate21GroupedFastMask147MultipleR, BitPlane.rangeCheck, ite_eq_left hv]

theorem candidate21GroupedFastMask147_universal :
    Universal candidate21GroupedFastMask147Matrix.toQuadraticForm' := by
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
    have hRep := candidate21GroupedFastMask147Multiple.represents_of_bitplane_initials
        candidate21GroupedFastMask147Coeffs (by decide +kernel)
        candidate21GroupedFastMask147MultiplePoints candidate21GroupedFastMask147MultipleValues
        candidate21GroupedFastMask147MultipleEdges candidate21GroupedFastMask147MultipleStep
        candidate21GroupedFastMask147MultipleStart candidate21GroupedFastMask147MultipleNumbers
        candidate21GroupedFastMask147MultipleSteps (by decide +kernel)
        candidate21GroupedFastMask147MultipleRanges (n := k) hk (by trivial) (by
          apply decide_eq_true
          change (k % 1932) % 4 ≠ 0 ∧ (k % 1932) % 23 ≠ 0
          simpa only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 1932),
            Nat.mod_mod_of_dvd k (by decide : 23 ∣ 1932)] using And.intro hk4 hk23)
    simpa only [heq] using hRep
  · have hRep := candidate21GroupedFastMask147Unit.represents_of_bitplane_initials
        candidate21GroupedFastMask147Coeffs (by decide +kernel)
        candidate21GroupedFastMask147UnitPoints candidate21GroupedFastMask147UnitValues
        candidate21GroupedFastMask147UnitEdges candidate21GroupedFastMask147UnitStep
        candidate21GroupedFastMask147UnitStart candidate21GroupedFastMask147UnitNumbers
        candidate21GroupedFastMask147UnitSteps (by decide +kernel)
        candidate21GroupedFastMask147UnitRanges (n := n) hn (p) (by
          apply decide_eq_true
          change (n % 84) % 4 ≠ 0
          simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 84)] using hn4)
    simpa only [one_mul] using hRep

theorem candidate21GroupedFastMask147_target_universal :
    Universal (candidate21FullUpgradeQuadTarget 147).toQuadraticForm' :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := candidate21FullUpgradeQuadTarget 147) (B :=
      candidate21GroupedFastMask147Matrix) (by decide +kernel)
  rw [he]
  exact candidate21GroupedFastMask147_universal

/-- The integral matrix for the candidate 21 grouped fast mask 151 computation. -/
def candidate21GroupedFastMask151Matrix : ShiftQuaternary :=
  ![![1, 0, -2, -8], ![0, 2, -3, -2], ![0, 0, 5, 9], ![0, 0, 0, 23]]

/-- The packed integer data used for candidate 21 grouped fast mask 151 embedding. -/
def candidate21GroupedFastMask151Embedding : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 94], ![0, 1, 1, 13], ![0, 0, 1, 2], ![0, 0, 0, 23]]

theorem candidate21GroupedFastMask151Embedding_checked :
    matrixSubformCheck candidate21GroupedFastMask151Matrix
        (scaledTernaryPlusMatrix oneTwoThreeCrossTwentyThreeMatrix 1 3427)
        candidate21GroupedFastMask151Embedding =
      true :=
  by decide +kernel

/-- The packed integer data used for candidate 21 grouped fast mask 151 local. -/
abbrev candidate21GroupedFastMask151Local :=
  detFortySixShiftWord7

/-- The packed integer data used for candidate 21 grouped fast mask 151 unit guard. -/
def candidate21GroupedFastMask151UnitGuard (r : Fin 84) : Bool :=
  decide (r.val % 4 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 151 unit masks. -/
def candidate21GroupedFastMask151UnitMasks : List ShiftMaskRow :=
  [⟨0, 0xeea6eeeeaeeeeee6ee6ea⟩, ⟨1, 0x4800004000000800804⟩]
private def candidate21GroupedFastMask151UnitShiftCost (w : ℕ) :=
  3427 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 151 unit. -/
def candidate21GroupedFastMask151UnitRows (r : Fin 84) :=
  ShiftMaskRow.select candidate21GroupedFastMask151UnitMasks r.val
private theorem candidate21GroupedFastMask151UnitCover :
    detFortySixShiftWord7FastUnitRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask151UnitMasks =
      detFortySixShiftWord7FastUnitRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask151UnitGood (r : Fin 84)
    (hr : candidate21GroupedFastMask151UnitGuard r = true) :
    candidate21GroupedFastMask151Local.localGood
        ((r.val : ℤ) - (3427 : ℤ) * (candidate21GroupedFastMask151UnitRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 84) (by decide) detFortySixShiftWord7.localGood
      (detFortySixShiftWord7.localGood_mod (P := 84) (by decide) (by decide))
      detFortySixShiftWord7FastUnitValues candidate21GroupedFastMask151UnitShiftCost
      candidate21GroupedFastMask151UnitMasks candidate21GroupedFastMask151UnitCover
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask151UnitShiftCost,
    candidate21GroupedFastMask151UnitRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 151 unit. -/
def candidate21GroupedFastMask151Unit :
    NaturalShiftCase candidate21GroupedFastMask151Matrix oneTwoThreeCrossTwentyThreeMatrix
      1 3427 84
    where
  period_pos := by decide
  change := candidate21GroupedFastMask151Embedding
  change_checked := candidate21GroupedFastMask151Embedding_checked
  rows := candidate21GroupedFastMask151UnitRows
  guard := candidate21GroupedFastMask151UnitGuard
  allowed := fun k ↦ k % 23 ≠ 0
  good := candidate21GroupedFastMask151Local.localGood
  good_mod :=
    candidate21GroupedFastMask151Local.localGood_mod (P := 84) (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [one_mul, oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask151Local.represents_unit_of_multiple_shift (c := 3427)
        (w := w) (by decide) h hg
  rows_checked := candidate21GroupedFastMask151UnitGood

/-- The packed integer data used for candidate 21 grouped fast mask 151 multiple guard. -/
def candidate21GroupedFastMask151MultipleGuard (r : Fin 1932) : Bool :=
  decide (r.val % 4 ≠ 0 ∧ r.val % 23 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 151 multiple masks. -/
def candidate21GroupedFastMask151MultipleMasks : List ShiftMaskRow :=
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
      freelyPackedNat%[0x2480006a0000c60000a80002480006a0000,
        0x4600002c00024c004620000860000ac0002480006a0000c20000a80402480006,
        0xa0000460000ac0002480242a0000c60000ac0022420006a0000c20000ac00024,
        0x80006a0000c600002c0002480206a0000c60000a60002020006a0000c60000a8,
        0x0002480006a0040460200ac0002480046a4000c60000a60002080006a0000c20,
        0x000ac0002480006a0040c60200ac00024c020624000860000ac0002420006a00,
        0x00c60000ac0402480006a0000c60000ac00024c000220000860000a600220800,
        0x06a0000c60000ac0402480006a0040c602002c0002480002a4000c60000ac002]⟩,
    ⟨2,
      freelyPackedNat%[0x80080000200200640404c80800800042202,
        0x00640400c8080080000020200442400c8080080000220200640400c808008000,
        0x422020064000088482080000020200600400c8080880000220200640400c8080,
        0x08000022020024040088480080000220200442400c8080880000220200640404,
        0xc8080080004220200240400c8080080000020000640400c80800800002002006,
        0x40400c808008000022020064040088480080000220000640400c808088000020,
        0x0200640400c8080080000220200240000c8082080000220200600400c8080080,
        0x000220200640400c8080080000220200640000c8082080000220000402400c80]⟩,
    ⟨3,
      freelyPackedNat%[0x40000000000200000000000000,
        0x8000008000000000000200040200000000000400000000040000000000002000,
        0x0000080000000400000000402000000000000000000000000000400000020000,
        0x0000000000004000804000000000000000020000800000000000040000000000,
        0x0000000000000008040000000000000000200000000008000000400000000040,
        0x0000000000000000000000000000400000000000000400000000000000000000,
        0x0000000000000000200000000004000000000000004000004000000800000000,
        0x0000000000000002000002000000000000008000000000040000000200000000]⟩,
    ⟨4,
      freelyPackedNat%[0x40004080008000000200020400040800080,
        0x2000020002040004088008000000200020400040800480000002000004000408,
        0x0008020000200020400040800080000000000204000408000800000024000040,
        0x0040800080000002000204000408000800000000002040000080008000000240,
        0x0204000408000802000020002000004080008000000200020440000800080000,
        0x0020000040004080008000000200020000040880080000000000204000408000,
        0x8000000240020400040800080000002000204000408800800000020002044000,
        0x0800080000002000204000408000800000020002000004080008000000200020]⟩,
    ⟨5,
      freelyPackedNat%[0x20000000000000000000000000,
        0x0000000000000000000002000000000000000000000000000000000200000000,
        0x0000000000000000000000000020000000000000000000000000000000002000,
        0x0000000000000040000000000000000000000000000004004000000000000000,
        0x0000000000000000000400000000000000002000000000000000000000200000,
        0x0000002000000000000000000000000000000000000000000000000000000002,
        0x0000000000000000000000000000040000000000000000000000000000000004,
        0x0000000000000000000000000000000000000000000000000000000000000000]⟩,
    ⟨6,
      freelyPackedNat%[0x40000000000,
        0x0000000000000000000000000000000402000000004000000000000000000000,
        0x0000000000000000000000000000000000000020000000000000000000000000,
        0x0000000000000000000000000040000000000000000000000000000000000000,
        0x0000000000000000000000000000000400000000000000002000000000000000,
        0x0000000000000000000000000000000000000000000000000004000000000000,
        0x0000000000000000000000000000000000000000040000000000000040000000]⟩,
    ⟨7,
      freelyPackedNat%[0x400000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000200000000000000040000000000,
        0x0000000000000000000000000000000000000000002000000000000000000000,
        0x0000000000000000000000000000004000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000200000000000]⟩,
    ⟨8, 0x40000000000000000000000000000⟩]
private def candidate21GroupedFastMask151MultipleShiftCost (w : ℕ) :=
  149 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 151 multiple. -/
def candidate21GroupedFastMask151MultipleRows (r : Fin 1932) :=
  ShiftMaskRow.select candidate21GroupedFastMask151MultipleMasks r.val
private theorem candidate21GroupedFastMask151MultipleCover :
    detFortySixShiftWord7FastMultipleRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask151MultipleMasks =
      detFortySixShiftWord7FastMultipleRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask151MultipleGood (r : Fin 1932)
    (hr : candidate21GroupedFastMask151MultipleGuard r = true) :
    candidate21GroupedFastMask151Local.quotientGood
        ((r.val : ℤ) -
          (149 : ℤ) * (candidate21GroupedFastMask151MultipleRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 1932) (by decide) detFortySixShiftWord7.quotientGood
      (detFortySixShiftWord7.quotientGood_mod (P := 1932) (by decide) (by decide)
        (by decide))
      detFortySixShiftWord7FastMultipleValues
      candidate21GroupedFastMask151MultipleShiftCost
      candidate21GroupedFastMask151MultipleMasks
      candidate21GroupedFastMask151MultipleCover (by decide +kernel) r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask151MultipleShiftCost,
    candidate21GroupedFastMask151MultipleRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 151 multiple. -/
def candidate21GroupedFastMask151Multiple :
    NaturalShiftCase candidate21GroupedFastMask151Matrix oneTwoThreeCrossTwentyThreeMatrix
      23 149 1932
    where
  period_pos := by decide
  change := candidate21GroupedFastMask151Embedding
  change_checked := candidate21GroupedFastMask151Embedding_checked
  rows := candidate21GroupedFastMask151MultipleRows
  guard := candidate21GroupedFastMask151MultipleGuard
  allowed := fun _ ↦ True
  good := candidate21GroupedFastMask151Local.quotientGood
  good_mod :=
    candidate21GroupedFastMask151Local.quotientGood_mod (P := 1932) (by decide)
      (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask151Local.represents_quotient hg
  rows_checked := candidate21GroupedFastMask151MultipleGood

private def candidate21GroupedFastMask151Coeffs : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 23, 0, -2, -8, -3, -2, 9⟩

private def candidate21GroupedFastMask151UnitPoints : BitPlane.Vector :=
  ⟨⟨[9000393800511088854803649288064978440446858160318943912626389868966577292,
        24519151759371429856484148854904261748675765003242089060790079679139179118,
        18083936116908049679089304812851151486922218108599089954995874025827843662,
        18654180303466923933362451122070875985077626711061386179663975517992181196,
        19844483015545213469640186294542405322931049452967121683830679029900660000,
        6298792523685029789498283171573559247761726332188771302224453845945745408],
      [4835703278458516698824704, 4835703278458516698824704]⟩,
    ⟨[4196275483022093125268577537393377597808297149370510707295293766591971392,
        6073581767125388155944521413360547835812796998795995473651832538618790988,
        772999277207964283292129377955045963554765681353715981051829077072675912,
        14533507627240035748832597348167566318923776386942741484411951120384,
        1766887504698485538689518583226825799853977416927663030645113623071293440,
        662567649291919624319536571169197526994776758919288888293282146785689600],
      [15072883752942580576592091335210553261203848830916146547302779029550136115,
        21306284151606684772523191339403190131136764456002486439844101042873596832,
        7126006012909318733664548164917673483413184535735086773949903669923277234,
        961825193266443015327778207200887613621349621909794265309771358668865680,
        966143811646163135958439212088919129482259987008423672897565236833333760,
        21229771762739072993273008249064875608796417425053543816972513913727877120]⟩,
    ⟨[9677649776767454763827153983767426966235150286443395561438209110057032844,
        7081245671702487339253514818226162757241754528642196844460532284380420228,
        3768415238096620314826679418877167219944519294711959935353375024266657792,
        6901746346790563787435486613095690903910210814586744696672352190070784,
        842498333348457493583344221469363499115979970507733737928990392320],
      [4835703280710317049380928]⟩,
    ⟨[], [12554203471138736937004304575966258876087062354159101542464]⟩⟩
private def candidate21GroupedFastMask151UnitValues : BitPlane.Words :=
  [25711008708120460382474109664591308962358770602664473663635456,
    28269553036454149273332760011886696253239742350009903329945699220681916415,
    18846368690960862512652458726454907037667342032793150470663623852325251754,
    5653910607295972056408180771259073522963145810563422666286663035008109772,
    16629148844979078633421186793911861652686672584728870512610913888604150362,
    4069935651150754525591602011026206288350450694743009015374022748293337964,
    12115399486305245582480108444607589906489305226189320270758946166882547418,
    8077138398728400490055144658279034088280237763621261491969863818577107820,
    15705307242465957037837699169791369538545902080257251314223491549080525936,
    1739664802219599024166783993436957977085956246177905884219082936929492864,
    26503137225534252148315975483417442529717047498855100061549084640987308032,
    28269121677333185479485354106234218936381691787692718035994987897236226048]
private def candidate21GroupedFastMask151UnitEdges : ℕ :=
  14134776518214219132312296391725913777340884261564030967503971421215784959
private def candidate21GroupedFastMask151UnitStep : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate21GroupedFastMask151UnitStartPacked : Array ℕ :=
  #[2010634149616046182166151299633894534310460876122602078208,
    2742991659419266646408893347535748465235591168, 246620879018829773860241408]
private def candidate21GroupedFastMask151UnitStart (r : Fin 84) : ℕ :=
  ((candidate21GroupedFastMask151UnitStartPacked.getD (r.val / 32) 0) >>>
      (8 * (r.val % 32))) %
    256

private theorem candidate21GroupedFastMask151UnitNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask151Coeffs
            candidate21GroupedFastMask151UnitPoints).check
        ⟨candidate21GroupedFastMask151UnitValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask151UnitSteps :
    BitPlane.stepCheck candidate21GroupedFastMask151UnitValues
        candidate21GroupedFastMask151UnitEdges candidate21GroupedFastMask151UnitStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask151UnitActive : List ℕ :=
  [2, 11, 23, 50, 71, 74]
private def candidate21GroupedFastMask151UnitActiveMask : ℕ :=
  0x4800004000000800804
private def candidate21GroupedFastMask151UnitR (r : Fin 84) :=
  BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask151Unit.cost r) r.val
    (candidate21GroupedFastMask151UnitStart r) candidate21GroupedFastMask151UnitEdges
    candidate21GroupedFastMask151UnitValues
private theorem candidate21GroupedFastMask151UnitRanges (r : Fin 84)
    (hg : candidate21GroupedFastMask151Unit.guard r = true) :
    BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask151Unit.cost r) r.val
        (candidate21GroupedFastMask151UnitStart r) candidate21GroupedFastMask151UnitEdges
        candidate21GroupedFastMask151UnitValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask151UnitShiftCost
      candidate21GroupedFastMask151UnitMasks candidate21GroupedFastMask151UnitCover
      candidate21GroupedFastMask151UnitActive candidate21GroupedFastMask151UnitActiveMask
      (by decide +kernel) (by decide +kernel) candidate21GroupedFastMask151UnitR _
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask151Unit.cost v = 0 ∨
      candidate21GroupedFastMask151Unit.cost v < v.val at hv
  simp only [candidate21GroupedFastMask151UnitR, BitPlane.rangeCheck, ite_eq_left hv]

private def candidate21GroupedFastMask151MultiplePoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0x8e0fd9fbb68f469431099c8ed5c0,
          0xe98214c379009c9801965156f427ce483a3bd12d3e382e167a9082b4c1c56292],
        freelyPackedNat%[0x4d6421354a661f4938023ea4eda76,
          0xe610f964460a347c2b28bfbdb92bcd19ccdc2cc7489ef7d775b8099c6e12f314],
        freelyPackedNat%[0x1dfff39e843f6ee0abe488d07cf09,
          0x0c24487362037b692ca7fa00f72ad85ea84bbe057e5e09bdef6c8a5eed161316],
        freelyPackedNat%[0x3ad9e68670a9acfc0eaabf86a3d4c,
          0xd44aa11ee41caddbc602958f70e3812e49f9b44736bdc8b83942a497450d3b44],
        freelyPackedNat%[0xe95b79994102bda0affbfd4805a0,
          0x058b9a2f97ec202126d6f9cf654ede3e704b255364f272c3a02c403ede7ae000],
        freelyPackedNat%[0x2cd8b7cb403dd534f0d440160c430,
          0x0661a977f5a5d7d6cd284220b811a174504904577ea2ab7fd7d2afe000008000],
        freelyPackedNat%[0x596248104e817300005401558c0a3,
          0x05bbc37ff9b3fffeca7fadefedfe7f01ecb6dea8024410000804c00017000004],
        freelyPackedNat%[0x37beb7db333ec565e622fe2d53a5d,
          0xfe04069008040400200008208a12280044129040004510010804c0a013008804],
        freelyPackedNat%[0x80081c012180000010000002,
          0x008040000018080000000000300000000000000000000001c000000004010000]],
      [43556142965880123323311950050333493821449,
        392318858461667591295879804830602474318347265612495979521,
        39614081257132186388958019584]⟩,
    ⟨[freelyPackedNat%[0x6800784c800080071004204400900,
          0x2000c481540100000240040008602c414248090008560082080132300190b0c9],
        freelyPackedNat%[0x625470780030840b0804b00401900,
          0x36224491058100060250848cc8612c016042280918568088640126308013f5cc],
        freelyPackedNat%[0x22507874803100080805006410900,
          0x30020490d10000000270000800a1074101ca00091040808a3801160201905408],
        freelyPackedNat%[0x720470090120000f0800b46400800,
          0x30088002d12001000010c40800a009014acc0800104400084001142281018480],
        freelyPackedNat%[0xa4460088020000e0805946010000,
          0x260084114000000002004080c0a10041634e2100100480826401140000810000],
        freelyPackedNat%[0x85050010101800e0801202411100,
          0x0000c00004010004004044000001084043002100081000000800000000000000],
        freelyPackedNat%[0x2e4440400101000b0805004000100,
          0x002a000000000000001000000000000040000000000000000000002000018000],
        freelyPackedNat%[0x40000024000000001000000000000,
          0x0000400004000000000000000000010020000000000000002000000000000000]],
      [freelyPackedNat%[0x12305000a8e695022884993484b3,
          0x0985280402066c3101031953031cd0ae843000a627082a6183c2484c66600a02],
        freelyPackedNat%[0x88582740842e0c6724398ac080,
          0x41d0130800041648558c10420402801010114444c30037050024000540080002],
        freelyPackedNat%[0x10b01024c825890455a4b0b0e078,
          0x091123240240004995051b322706c0309411001287a84c0582f8010816000230],
        freelyPackedNat%[0x12b00027a4013802328009b8e206,
          0x89040a440814a8119c8218030018103e9431d000e1a92151802a49c530000020],
        freelyPackedNat%[0x18004022c0643d021d80389c00c5,
          0x08511b400a5888a8040319202506001a8011d2e2c009092582b840892e640800],
        freelyPackedNat%[0x8087004c8c32d047aa008b62601,
          0x00413160280c722804053a403000802e10109014010154000000000000000800],
        freelyPackedNat%[0x800007cc2699001d00013ac483,
          0x00102a08024e0001118000100000008004000040000100000000008004000800],
        freelyPackedNat%[0x10002000008000408008000020,
          0x0040300008100000200002000200001000000400820000008000800002000000],
        452312848583266388373324160190187140051835877600158453279131187530910662656]⟩,
    ⟨[freelyPackedNat%[0x82e110200100c184c200124120,
          0x0e0184020000004400300810c020c00008002000080814420000044080000000],
        freelyPackedNat%[0x80010024000041820200124000,
          0x0200800000001000001000002000000010000000080804000008000000000000],
        freelyPackedNat%[0x8100000400c08000000200a0,
          0x0200800000001000000000000000000000000000080800020000000080002000],
        freelyPackedNat%[0x808100200200010000000240b0,
          0x0200000000000000000010000000000000000000000800000000000000000000],
        freelyPackedNat%[0x10000020080000000000010,
          0x0000000000000000000000000000800000000000000000000000040080000000],
        freelyPackedNat%[0x800000000080000000000020,
          0x0200000000000000001000000000000000000000080000000000000000000000],
        freelyPackedNat%[0x40000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000]],
      [freelyPackedNat%[0x7e75d16cb93f8ce387839eeed9e4b,
          0x70ea5adddfe1a793d7c6c5ef1cc73fdb63ff8b7ff6d7aa8c7ec1fa3f59ffd7df],
        freelyPackedNat%[0x209000aa0c020901c110400008849,
          0x800408453486808b0849e200121c02900420d4520062813010b291b021240070],
        freelyPackedNat%[0x8000000040000,
          0x0000011000006000020000000080000001030000000400800000000000000000]]⟩,
    ⟨[freelyPackedNat%[0x10012000000000000000,
          0x0000400008180000000000002000000000000000000000000000000004000000],
        freelyPackedNat%[0x8010100000010000002,
          0x0080400000100000000000002000000000000000000000000000000000000000],
        452533704466376541918876144299984340563053042388088083300516766759318978560],
      [freelyPackedNat%[0x7ff7f3effc7f8de3e7f3feffdbf4d,
          0xf87f1ffff7e7f7ffffefefff1fff7ffffffffffff7f7fbfc7ffffbff7bffdfff]]⟩⟩
private def candidate21GroupedFastMask151MultipleValues : BitPlane.Words :=
  [freelyPackedNat%[0x1f3e7f2cce19e3c1ae634ff05a78c,
      0x3ffc07b9d0fe4f76fd2bb3fa03bccdfc87bc27f4ef99fb2a0faf17377fca2faf],
    freelyPackedNat%[0x6bcf8fd7f3fe7ffe7f9ef3dfaf8ff,
      0xd7f7fb7e7f1ffea977f55ccfff5bb267fe5bd99fdb6e66fffd56fccde7bffd57],
    freelyPackedNat%[0x7407d4157f4056eb9c0a7e832bfd1,
      0x04be2e905bb5c58214e3c5966ad2e8b45b2d8b2cba5d326754cbb25ccd66ab35],
    freelyPackedNat%[0xfd7fa826004efa7ed81240fe1d,
      0xef29304053b966efad44baac8c84836112a90aa6d77f9acb9b95d9ab51d530a0],
    freelyPackedNat%[0x3a6b319a652cd18734ca9944c32f4,
      0x8c8f128cc99513c1d43e956c99761697305f807e89b5083eba82bba5cb4b7aa3],
    freelyPackedNat%[0x66dea74453ba655546414b9741652,
      0xa92aa795c3268acb6a36f6b0d167dad8536e2d46d5ce514cde1bdecb92127e3a],
    freelyPackedNat%[0x7507f8177fc079fa904ef4006a890,
      0xae353b05bc59228fcf5b1841e147dcdd9cb0d084d9f7de16e32c120d247b9cf2],
    freelyPackedNat%[0x255d4aa1d74ad4b52d1454b2fd57a,
      0x1a8d69cf6a8ad91528131651ab6d4677cad5b359a3430c67abca5c6e2d635738],
    freelyPackedNat%[0x77f2955b02c053b1754f7c59b2a46,
      0x5189e04546c71619ac63dd7964787069b0e8a9aebc5960786bf0df2fc37d1fc0],
    freelyPackedNat%[0x3a64ea669b7305264198669b333a4,
      0x9b2e3189f4f41be1f07c15a175925691db122a4fc21b907ebc049f70127e6804],
    freelyPackedNat%[0x43870b85633c4cd07a1786613c3da,
      0x1f7013e18cf3e801df801fde10127fee4012bfb0825eef8068045fdfee810804],
    freelyPackedNat%[0x7c07f407fd005fef801ff8013fc02,
      0x1eff8c01f3100801ffffe00030127fffbfed4000825ffffe17fb200006010804],
    freelyPackedNat%[0x7f7fa804016f7fbe800843ffdc,
      0xe5405211fbfbf3fe20000a209a0056efdbed6bbfffe51000a80440a013018000],
    freelyPackedNat%[0x7ff8000280c04deffff7fe7ac0002,
      0x04c03211f7f7f7ffdffff5df75ed800040000000824510006804c0a011008804],
    freelyPackedNat%[0x800008016f7fbf7ff7afffdc,
      0xff7fdffe0404040020000a209a12291064129440000000014000800002010000],
    freelyPackedNat%[0x7ffff7fd7fbfb2100000010000002,
      0x04c032100c0c0c0020000a208a1229102412944082451001280440a011008804],
    freelyPackedNat%[0x80280c05b180408018500023,
      0x0080200008080800000000001000000040000000000000004000800002010000],
    freelyPackedNat%[0x10000000000000000000,
      0x0100400000100000000000002000000000000000000000018000000004000000]]
private def candidate21GroupedFastMask151MultipleEdges : ℕ :=
  freelyPackedNat%[0x40140e02d8c020400c280011,
    0x82e03908060e0600100005105d09148832094a2041228800f40260500b80c402]
private def candidate21GroupedFastMask151MultipleStep : List Bool :=
  [false, false, true, false, true, false, false, true, true, false, true, true, false,
    true, false, true]

private def candidate21GroupedFastMask151MultipleStartPacked : Array ℕ :=
  #[freelyPackedNat%[0x38000,
      0x0000001a00000301400048001000038180000028100000018000200000000000],
    freelyPackedNat%[0x10800400,
      0x00007c3c00000003a000d8000000000002e000b0540000000502600000482200],
    679713959692645900836909041332839462119035797682171506111982591681531495424,
    freelyPackedNat%[0x110860,
      0x0001088200000000000000f074001c80070001b8d800001a8d00000198006200],
    freelyPackedNat%[0x27800000,
      0x0000000000000009c00000009a002592800000000092002411c0000001188a00],
    freelyPackedNat%[0x2d000b00,
      0x00000000002b95400000000000000000000002a000a600001440000000000000],
    2738375702914793032797198570600658689917180279393339078260199959726962176,
    1484151534413842836849969901811521633643558968878099954793353972478075994112,
    freelyPackedNat%[0x3b9d8000,
      0x03a800e600000000000391c00000001b80000000000000368000000001ac0000],
    freelyPackedNat%[0x204000,
      0x000000000000200fe00001f00000000000000001ecf2000000000003c0000000],
    freelyPackedNat%[0x230000,
      0x0000000000452240000438000000000010c00000010a00418000000000010400],
    2138492302091010246130936084680213490345870745057359425732763859068282470400,
    freelyPackedNat%[0x1460,
      0x0000000000000000000002894200002800000002780000002693000000000000],
    freelyPackedNat%[0x56801580,
      0x0002a80000000000000540000000000000000000014e00000014c00520000000],
    freelyPackedNat%[0x2d0000,
      0x000000000059ac8000058801600000000000057ab80000000000000000000000],
    freelyPackedNat%[0x5d800000,
      0x0000017400000000000000000000002e57000002dc0000000000000002d96a00],
    freelyPackedNat%[0x61000000,
      0x06080000000030000000000000005f8000000000000000000017c00000017800],
    freelyPackedNat%[0x331920,
      0x00000000000000000006431c0000630018a000000000006230c0000000000000],
    3010707398382367061599222994212330365491259187298872310834173203179942969344,
    1262737414653900121464256134993376991259508233732096,
    11970216320214884068832154698655516619867274505641726259107445071937536,
    45868439535328618425069765963786145326393762254536038690842476544,
    freelyPackedNat%[0x388000,
      0x0000000000000000000000000000003840000000000000700000000000000000],
    179682037175443736864799472239319451160929932584635452096512,
    182036641745100343753437660417872466147873654186929073160192,
    6653283478402519773742644067767590593574762622312685987500799602712379392,
    2785987496162033841845322140095286788068560987136,
    freelyPackedNat%[0x7e800000,
      0x000000000000001f8000000000007d801f20000001ea00000000000000000000],
    freelyPackedNat%[0x2040,
      0x0000000000003fc0000000000000000000000000000000003f80000000000000],
    7233030171436510849233144105369146856237450398597241429411521132962512896,
    3759850553848401853353257081580930601680885900515021673123173694699303210496,
    14504451306927044211097583872035289230731133839998683391904902070140928,
    655237799095016610250883072,
    freelyPackedNat%[0x44c000,
      0x0000000000890000000000000000000000000004440000880000000000000000],
    freelyPackedNat%[0x8c800000,
      0x00000000000000230000000000000045c0000004540000000000000000000000],
    3254124739369588528812892010344858832945591353344,
    7950811791502729483983874339726942114873766592174931279708513350583320576,
    freelyPackedNat%[0x92000000,
      0x00000000000048c0000000024400000000000004840000000000000000000000],
    freelyPackedNat%[0x94800000,
      0x0000000000000000000000000000004a00000000000000004980000000024a00],
    120118618808359523109741397006334181288881634811141131096555520,
    freelyPackedNat%[0x2620,
      0x0004c00000000000000000025e00000025a00000000000004b00000000000000],
    4339376391095711913456578661824607900903901520178312616094822298904942346240,
    124537698431878162378243058163535074341143205158291669652602880,
    16984766400304903070640219504822367324391401745405975381082396254535680,
    66437498370550826342572529656803632846292906681967996102168281088,
    freelyPackedNat%[0x518000,
      0x0000000000000000000000000000005140000000000000a20000000000000000],
    132428015311452804074643649461412138380511392823363025791614976,
    999713887986732184944702944297729102364629879591272448,
    9303554075473679985462050902349430309904095310433534276246855064750129152,
    3904949687243506234996370025770847986608897172480,
    freelyPackedNat%[0xac800000,
      0x0000000000000000000005600000ab8000000000000000000000000000000000],
    freelyPackedNat%[0x2b80,
      0x00000000000056c0000000000000000000000000000000005680000000000000],
    57987571316116954955428583004730032128,
    5003710887524992309971696738714033252003777710091467997713575377373015048192,
    19249401920345556815473427103691222056498968319481955771498025752199168,
    freelyPackedNat%[0x2ce0,
      0x000000000000000000000000000000000000000002cc00000000000000000000],
    freelyPackedNat%[0x5a8000,
      0x0000000000b48000000000000000000000000000000000b40000000000000000],
    285608128960093974785409043554023987491958418347546535526400, 12842295812423680,
    10186977607862872151355180822718247184762898768687775281158767212077514752,
    458037814535590701712675962880]
private def candidate21GroupedFastMask151MultipleStart (r : Fin 1932) : ℕ :=
  ((candidate21GroupedFastMask151MultipleStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask151MultipleNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask151Coeffs
            candidate21GroupedFastMask151MultiplePoints).check
        ⟨candidate21GroupedFastMask151MultipleValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask151MultipleSteps :
    BitPlane.stepCheck candidate21GroupedFastMask151MultipleValues
        candidate21GroupedFastMask151MultipleEdges
        candidate21GroupedFastMask151MultipleStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask151MultipleActivePart0 : List ℕ :=
  [1, 5, 7, 10, 11, 14, 15, 17, 19, 21, 22, 25, 30, 33, 34, 37, 38, 42, 43, 45, 51, 53,
    57, 58, 61, 63, 65, 66, 67, 74, 79, 83, 85, 86, 89, 90, 91, 97, 99, 102, 103, 106,
    107, 109, 111, 113, 114, 121, 122, 125, 126, 129, 130, 134, 135, 137, 142, 143, 145,
    149, 159, 166, 169, 171]
private def candidate21GroupedFastMask151MultipleActivePart1 : List ℕ :=
  [182, 183, 189, 191, 193, 194, 195, 205, 206, 214, 217, 218, 229, 235, 237, 241, 251,
    258, 263, 270, 274, 275, 281, 283, 286, 287, 291, 297, 298, 306, 309, 310, 318, 321,
    327, 329, 333, 339, 342, 343, 350, 355, 361, 366, 367, 373, 375, 378, 379, 389, 390,
    394, 398, 401, 402, 413, 419, 421, 425, 435, 442, 445, 447, 458]
private def candidate21GroupedFastMask151MultipleActivePart2 : List ℕ :=
  [459, 465, 467, 470, 471, 478, 481, 482, 490, 493, 494, 505, 511, 513, 517, 527, 534,
    539, 543, 550, 551, 557, 559, 562, 563, 573, 574, 582, 585, 586, 594, 597, 603, 615,
    619, 626, 642, 649, 654, 665, 695, 711, 718, 734, 741, 757, 774, 787, 789, 803, 810,
    814, 822, 826, 833, 843, 849, 873, 877, 879, 885, 895, 902, 918]
private def candidate21GroupedFastMask151MultipleActivePart3 : List ℕ :=
  [925, 941, 946, 954, 961, 963, 971, 987, 994, 1010, 1017, 1030, 1033, 1063, 1066, 1079,
    1086, 1098, 1102, 1109, 1119, 1125, 1137, 1155, 1171, 1178, 1194, 1201, 1206, 1215,
    1217, 1222, 1230, 1247, 1263, 1270, 1286, 1293, 1297, 1306, 1309, 1326, 1339, 1355,
    1362, 1366, 1378, 1385, 1401, 1410, 1429, 1431, 1447, 1454, 1470, 1477, 1493, 1494,
    1513, 1523, 1539, 1546, 1562, 1569]
private def candidate21GroupedFastMask151MultipleActivePart4 : List ℕ :=
  [1578, 1585, 1615, 1618, 1631, 1638, 1654, 1661, 1677, 1705, 1707, 1719, 1723, 1730,
    1746, 1753, 1769, 1789, 1799, 1815, 1822, 1838, 1845, 1861, 1891, 1893, 1907, 1914,
    1930]
private def candidate21GroupedFastMask151MultipleActive : List ℕ :=
  candidate21GroupedFastMask151MultipleActivePart0 ++
          candidate21GroupedFastMask151MultipleActivePart1 ++
        candidate21GroupedFastMask151MultipleActivePart2 ++
      candidate21GroupedFastMask151MultipleActivePart3 ++
    candidate21GroupedFastMask151MultipleActivePart4
private def candidate21GroupedFastMask151MultipleActiveMask : ℕ :=
  freelyPackedNat%[0x40004080028000000200020400040800080,
    0x200002000204000408800a000000200020400040800480000002040204000408,
    0x00080200006000204000408000a0000402000204004408000800400024022040,
    0x0040800080004042804204000408000800020020802044004080048000000240,
    0x020400040800080a04042000204000408020a200000208020440440800280040,
    0x002000204000408000800000020042040004088008240640600ca0c088408022,
    0x8200640640ca0c00a4080228200644600ca0c20840c8228240640608ca0c4084,
    0x080228200640600ea0c00a408022c2c66606acca0e68840ea6282c66426acca2]
private def candidate21GroupedFastMask151MultipleR (r : Fin 1932) :=
  BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask151Multiple.cost r) r.val
    (candidate21GroupedFastMask151MultipleStart r)
    candidate21GroupedFastMask151MultipleEdges candidate21GroupedFastMask151MultipleValues
private def candidate21GroupedFastMask151MultipleActiveTest (i : ℕ) : Bool :=
  if h : i < 1932 then candidate21GroupedFastMask151MultipleR ⟨i, h⟩ else true
private theorem candidate21GroupedFastMask151MultipleActivePart0Valid :
    candidate21GroupedFastMask151MultipleActivePart0.all
        candidate21GroupedFastMask151MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask151MultipleActivePart1Valid :
    candidate21GroupedFastMask151MultipleActivePart1.all
        candidate21GroupedFastMask151MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask151MultipleActivePart2Valid :
    candidate21GroupedFastMask151MultipleActivePart2.all
        candidate21GroupedFastMask151MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask151MultipleActivePart3Valid :
    candidate21GroupedFastMask151MultipleActivePart3.all
        candidate21GroupedFastMask151MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask151MultipleActivePart4Valid :
    candidate21GroupedFastMask151MultipleActivePart4.all
        candidate21GroupedFastMask151MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask151MultipleActiveValid :
    candidate21GroupedFastMask151MultipleActive.all
        candidate21GroupedFastMask151MultipleActiveTest =
      true :=
  by
  simp only [candidate21GroupedFastMask151MultipleActive, List.all_append,
    candidate21GroupedFastMask151MultipleActivePart0Valid,
    candidate21GroupedFastMask151MultipleActivePart1Valid,
    candidate21GroupedFastMask151MultipleActivePart2Valid,
    candidate21GroupedFastMask151MultipleActivePart3Valid,
    candidate21GroupedFastMask151MultipleActivePart4Valid, Bool.true_and]
private theorem candidate21GroupedFastMask151MultipleRanges (r : Fin 1932)
    (hg : candidate21GroupedFastMask151Multiple.guard r = true) :
    BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask151Multiple.cost r) r.val
        (candidate21GroupedFastMask151MultipleStart r)
        candidate21GroupedFastMask151MultipleEdges
        candidate21GroupedFastMask151MultipleValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask151MultipleShiftCost
      candidate21GroupedFastMask151MultipleMasks
      candidate21GroupedFastMask151MultipleCover
      candidate21GroupedFastMask151MultipleActive
      candidate21GroupedFastMask151MultipleActiveMask (by decide +kernel)
      (by decide +kernel) candidate21GroupedFastMask151MultipleR _
      candidate21GroupedFastMask151MultipleActiveValid r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask151Multiple.cost v = 0 ∨
      candidate21GroupedFastMask151Multiple.cost v < v.val at hv
  simp only [candidate21GroupedFastMask151MultipleR, BitPlane.rangeCheck, ite_eq_left hv]

theorem candidate21GroupedFastMask151_universal :
    Universal candidate21GroupedFastMask151Matrix.toQuadraticForm' := by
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
    have hRep := candidate21GroupedFastMask151Multiple.represents_of_bitplane_initials
        candidate21GroupedFastMask151Coeffs (by decide +kernel)
        candidate21GroupedFastMask151MultiplePoints candidate21GroupedFastMask151MultipleValues
        candidate21GroupedFastMask151MultipleEdges candidate21GroupedFastMask151MultipleStep
        candidate21GroupedFastMask151MultipleStart candidate21GroupedFastMask151MultipleNumbers
        candidate21GroupedFastMask151MultipleSteps (by decide +kernel)
        candidate21GroupedFastMask151MultipleRanges (n := k) hk (by trivial) (by
          apply decide_eq_true
          change (k % 1932) % 4 ≠ 0 ∧ (k % 1932) % 23 ≠ 0
          simpa only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 1932),
            Nat.mod_mod_of_dvd k (by decide : 23 ∣ 1932)] using And.intro hk4 hk23)
    simpa only [heq] using hRep
  · have hRep := candidate21GroupedFastMask151Unit.represents_of_bitplane_initials
        candidate21GroupedFastMask151Coeffs (by decide +kernel)
        candidate21GroupedFastMask151UnitPoints candidate21GroupedFastMask151UnitValues
        candidate21GroupedFastMask151UnitEdges candidate21GroupedFastMask151UnitStep
        candidate21GroupedFastMask151UnitStart candidate21GroupedFastMask151UnitNumbers
        candidate21GroupedFastMask151UnitSteps (by decide +kernel)
        candidate21GroupedFastMask151UnitRanges (n := n) hn (p) (by
          apply decide_eq_true
          change (n % 84) % 4 ≠ 0
          simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 84)] using hn4)
    simpa only [one_mul] using hRep

theorem candidate21GroupedFastMask151_target_universal :
    Universal (candidate21FullUpgradeQuadTarget 151).toQuadraticForm' :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := candidate21FullUpgradeQuadTarget 151) (B :=
      candidate21GroupedFastMask151Matrix) (by decide +kernel)
  rw [he]
  exact candidate21GroupedFastMask151_universal

/-- The integral matrix for the candidate 21 grouped fast mask 150 computation. -/
def candidate21GroupedFastMask150Matrix : ShiftQuaternary :=
  ![![1, 0, -2, -8], ![0, 2, -3, -1], ![0, 0, 5, 11], ![0, 0, 0, 23]]

/-- The packed integer data used for candidate 21 grouped fast mask 150 embedding. -/
def candidate21GroupedFastMask150Embedding : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 1, 83], ![0, 1, 1, -1], ![0, 0, 1, -9], ![0, 0, 0, 23]]

theorem candidate21GroupedFastMask150Embedding_checked :
    matrixSubformCheck candidate21GroupedFastMask150Matrix
        (scaledTernaryPlusMatrix oneTwoThreeCrossTwentyThreeMatrix 1 3404)
        candidate21GroupedFastMask150Embedding =
      true :=
  by decide +kernel

/-- The packed integer data used for candidate 21 grouped fast mask 150 local. -/
abbrev candidate21GroupedFastMask150Local :=
  detFortySixShiftWord7

/-- The packed integer data used for candidate 21 grouped fast mask 150 unit guard. -/
def candidate21GroupedFastMask150UnitGuard (r : Fin 84) : Bool :=
  decide (r.val % 4 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 150 unit masks. -/
def candidate21GroupedFastMask150UnitMasks : List ShiftMaskRow :=
  [⟨0, 0xeea6eeeeaeeeeee6ee6ea⟩, ⟨1, 0x4800004000000800804⟩]
private def candidate21GroupedFastMask150UnitShiftCost (w : ℕ) :=
  3404 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 150 unit. -/
def candidate21GroupedFastMask150UnitRows (r : Fin 84) :=
  ShiftMaskRow.select candidate21GroupedFastMask150UnitMasks r.val
private theorem candidate21GroupedFastMask150UnitCover :
    detFortySixShiftWord7FastUnitRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask150UnitMasks =
      detFortySixShiftWord7FastUnitRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask150UnitGood (r : Fin 84)
    (hr : candidate21GroupedFastMask150UnitGuard r = true) :
    candidate21GroupedFastMask150Local.localGood
        ((r.val : ℤ) - (3404 : ℤ) * (candidate21GroupedFastMask150UnitRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 84) (by decide) detFortySixShiftWord7.localGood
      (detFortySixShiftWord7.localGood_mod (P := 84) (by decide) (by decide))
      detFortySixShiftWord7FastUnitValues candidate21GroupedFastMask150UnitShiftCost
      candidate21GroupedFastMask150UnitMasks candidate21GroupedFastMask150UnitCover
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask150UnitShiftCost,
    candidate21GroupedFastMask150UnitRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 150 unit. -/
def candidate21GroupedFastMask150Unit :
    NaturalShiftCase candidate21GroupedFastMask150Matrix oneTwoThreeCrossTwentyThreeMatrix
      1 3404 84
    where
  period_pos := by decide
  change := candidate21GroupedFastMask150Embedding
  change_checked := candidate21GroupedFastMask150Embedding_checked
  rows := candidate21GroupedFastMask150UnitRows
  guard := candidate21GroupedFastMask150UnitGuard
  allowed := fun k ↦ k % 23 ≠ 0
  good := candidate21GroupedFastMask150Local.localGood
  good_mod :=
    candidate21GroupedFastMask150Local.localGood_mod (P := 84) (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [one_mul, oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask150Local.represents_unit_of_multiple_shift (c := 3404)
        (w := w) (by decide) h hg
  rows_checked := candidate21GroupedFastMask150UnitGood

/-- The packed integer data used for candidate 21 grouped fast mask 150 multiple guard. -/
def candidate21GroupedFastMask150MultipleGuard (r : Fin 1932) : Bool :=
  decide (r.val % 4 ≠ 0 ∧ r.val % 23 ≠ 0)

/-- The packed integer data used for candidate 21 grouped fast mask 150 multiple masks. -/
def candidate21GroupedFastMask150MultipleMasks : List ShiftMaskRow :=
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
      freelyPackedNat%[0x80804020208242000484820808040242082,
        0x2240048482080c0402020a242400484800808040202082400004848208080402,
        0x40080224004848208280000020a24240048482080a040202082404004c482080,
        0x8040202080424044848208080002020824240048280080a040202082420000c4,
        0x820808040242082224044848208080402060a242400482820808040202082404,
        0x000848208080402020804240048482080c0002060824240048482080a0402020,
        0x82424004c48208080402000824240448482082c0400020824240048282080804,
        0x0202082424000848208080402000824240048482082804000608242400484800]⟩,
    ⟨2,
      freelyPackedNat%[0x600800c0020080240200480600800800200,
        0x80240000480600800c0000080242200480600800c00200802402000c02008008,
        0x00200c0240200484400800e0000080240200480600800c002008024020048020,
        0x0800c0020080200000484600800c0020080242200480600800c0020080240200,
        0x480600800800200c0020200480600800c0000080240200480600800c00200802,
        0x40200480200800c0020080060200484600800c0020080240200480600800c002,
        0x00802402000c0600800c0020080200200480400800c002008024020048060080,
        0x0c00200802402000c0600800c0020080060000480400800e0020080242200480]⟩,
    ⟨3,
      freelyPackedNat%[0x400000000000000000000,
        0x0000000000000000000020000000000000000000000000024000004000000000,
        0x0200200000000000000004000200000000000020000000000000200000000000,
        0x0000000002000400000000000200000000000000400000000000000000400400,
        0x0000000000000000024000000000000400020000000004000000000000000020,
        0x0040000000000000004200200000000000020000000000000000000000000000,
        0x0000000000400000000002000000400000000000000000000000000400000000,
        0x0000000000004004000000000020400020000000000000000000000000000002]⟩,
    ⟨4,
      freelyPackedNat%[0x40000080400040000280000400000a0000,
        0x040000280000000040a0000040000280200400000a0400040000280000402000,
        0xa0000040000280000000400a0000000000080000400000a00000400002800004,
        0x00000a0000040000280000400400a0000040000280000400000a040004000028,
        0x0000400000a0000040000280000000000a000004000028000040000080000040,
        0x000280000400000a0000040000280000400000a0000040000280000400000800,
        0x00040000280000402000a0000040000280000400000a00000000000800204000,
        0x00a0000040000280000402000a0000040000280000400000a000000000008020]⟩,
    ⟨5,
      freelyPackedNat%[0x2000000000000200000000000000,
        0x0000000000000000000000000000000000000400000000000000000000000000,
        0x0000000000000000000000000000040000000000004000000000000000020000,
        0x0000000000000000000000000000000000000000002000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000400000000000,
        0x0000000000000000000000000000000000040000000000000000000000000200,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000002000000000000000000000000000000000000004000000000]⟩,
    ⟨6,
      freelyPackedNat%[0x4000020000004000000000000000000000000000000000000000000004000000,
        0x0000000000000000040020000000000000200000000000000000000000000040,
        0x0000000000000002000000000000000000000000000000000000000000000000,
        0x0000000000000400000000000004000000000000000000000000000000000000,
        0x0000000040000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000002000000000002000000000,
        0x0000000000000000000000000000000000020000000000000000000000020000]⟩,
    ⟨7,
      freelyPackedNat%[0x4,
        0x0000000000000000200000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000004000000000000000000000000000000000000000000000020000000,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000400000000000000,
        0x0000000000000000000000000000000000000000020000000000000000000000]⟩,
    ⟨8,
      freelyPackedNat%[
        0x400000,
        5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000002000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000
  ]⟩]
private def candidate21GroupedFastMask150MultipleShiftCost (w : ℕ) :=
  148 * w ^ 2
/-- The finite residue data for candidate 21 grouped fast mask 150 multiple. -/
def candidate21GroupedFastMask150MultipleRows (r : Fin 1932) :=
  ShiftMaskRow.select candidate21GroupedFastMask150MultipleMasks r.val
private theorem candidate21GroupedFastMask150MultipleCover :
    detFortySixShiftWord7FastMultipleRequired &&&
        ShiftMaskRow.union candidate21GroupedFastMask150MultipleMasks =
      detFortySixShiftWord7FastMultipleRequired :=
  by decide +kernel
theorem candidate21GroupedFastMask150MultipleGood (r : Fin 1932)
    (hr : candidate21GroupedFastMask150MultipleGuard r = true) :
    candidate21GroupedFastMask150Local.quotientGood
        ((r.val : ℤ) -
          (148 : ℤ) * (candidate21GroupedFastMask150MultipleRows r : ℤ) ^ 2) =
      true :=
  by
  have h :=
    ShiftMaskRow.periodic_good (P := 1932) (by decide) detFortySixShiftWord7.quotientGood
      (detFortySixShiftWord7.quotientGood_mod (P := 1932) (by decide) (by decide)
        (by decide))
      detFortySixShiftWord7FastMultipleValues
      candidate21GroupedFastMask150MultipleShiftCost
      candidate21GroupedFastMask150MultipleMasks
      candidate21GroupedFastMask150MultipleCover (by decide +kernel) r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hr)
  simpa only [candidate21GroupedFastMask150MultipleShiftCost,
    candidate21GroupedFastMask150MultipleRows, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] using h

/-- The packed integer data used for candidate 21 grouped fast mask 150 multiple. -/
def candidate21GroupedFastMask150Multiple :
    NaturalShiftCase candidate21GroupedFastMask150Matrix oneTwoThreeCrossTwentyThreeMatrix
      23 148 1932
    where
  period_pos := by decide
  change := candidate21GroupedFastMask150Embedding
  change_checked := candidate21GroupedFastMask150Embedding_checked
  rows := candidate21GroupedFastMask150MultipleRows
  guard := candidate21GroupedFastMask150MultipleGuard
  allowed := fun _ ↦ True
  good := candidate21GroupedFastMask150Local.quotientGood
  good_mod :=
    candidate21GroupedFastMask150Local.quotientGood_mod (P := 1932) (by decide)
      (by decide) (by decide)
  represents k w h
    hg := by
    simpa only [oneTwoThreeCrossTwentyThree] using
      candidate21GroupedFastMask150Local.represents_quotient hg
  rows_checked := candidate21GroupedFastMask150MultipleGood

private def candidate21GroupedFastMask150Coeffs : CompactQuaternaryCoefficients :=
  ⟨1, 2, 5, 23, 0, -2, -8, -3, -1, 11⟩

private def candidate21GroupedFastMask150UnitPoints : BitPlane.Vector :=
  ⟨⟨[4500196900255544427401819174847296709438064468928343237388365384200488076,
        12259575879685714928242075499216948977894509529655341595443660014928554606,
        9041968058454024839544650994437048790690687889308475219030633842232376846,
        9327090151733461966681226429129276122804848513335560513177502963034676620,
        9922241507772606734820088724766742041585212665966427019275134441527463264,
        3149396261842514894749141040286944640866594674533689968049772247168647168],
      []⟩,
    ⟨[2098137741511046562634289134119487938277596861614600040060196703208603648,
        3036790883562694077972260706683062234494576221281721820965698066703057932,
        386499638603982141646065054352932314503782503706238498179867012061725704,
        7266753813620017874416298674083783179744297872680904892069194891264,
        883443752349242769344759657033423723049800421903025079471140039662370816,
        331283824645959812159768285584598763829857637682702625735984416473219072],
      [7536441876471284011194315384686906165444877022891760862785881738503650163,
        10653142075803342386261593904670252267396269742548139817680460026279394272,
        3563003006454659366832277441609147977525061646223026920107034948563757490,
        480912596633221507663892986005956630728100752997215646573886586859045008,
        483071905823081567979217095098885445659385125318822472565104065628910080,
        10614885881369536496636505720195358252445724926080997175232534026462953472]⟩,
    ⟨[4838824888383727381913575822328376735233245842953507023883394650884414604,
        3540622835851243669626760708954435690860238853340125551786882916468398212,
        1884207619048310157413339709798188571483697575313252645246952403030556672,
        3450873173395281893718108681957178177684656328501551419091090078171136,
        421249166674228746791672110734681769840399588905537292911746482176],
      [365375409332725729550921208179070754913983135744]⟩,
    ⟨[], [6277101735752056173168515152758592459984706909695067029568]⟩⟩
private def candidate21GroupedFastMask150UnitValues : BitPlane.Words :=
  [12855504354060230191237060149207637620842876916559378441568256,
    14134776518227074636666380005943348126619871175004951664972849610340958207,
    9423184345480431256326233260565153067908119559556129145419863975478864554,
    2826955303647986028204095062434776217180763967189861500607703543387573452,
    8314574422489539316710591333659501652991162829330858022239030522926488154,
    2034967825575377262795805600428756701555958366031293667386841089929155436,
    6057699743152622791240052134450684594703346776283441407885458557725161178,
    4038569199364200245027576922430377321922718558910136209467141542458612588,
    7852653621232978518918844063667277072978511680030263849414867296734092400,
    869832401109799512083392356472728172780393071344447445973396874730151808,
    13251568612767126074157987376422493139840119854941418657403694693908209664,
    14134560838666592739742677053027906492713554254783882844586175165135585280]
private def candidate21GroupedFastMask150UnitEdges : ℕ :=
  7067388259107109566156148195862956886011986139210974812124756411116683263
private def candidate21GroupedFastMask150UnitStep : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate21GroupedFastMask150UnitStartPacked : Array ℕ :=
  #[2010634149616046182166151299633894534310460876122602078208,
    2742991659419266646408893347535748465235591168, 245411953127157550647607296]
private def candidate21GroupedFastMask150UnitStart (r : Fin 84) : ℕ :=
  ((candidate21GroupedFastMask150UnitStartPacked.getD (r.val / 32) 0) >>>
      (8 * (r.val % 32))) %
    256

private theorem candidate21GroupedFastMask150UnitNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask150Coeffs
            candidate21GroupedFastMask150UnitPoints).check
        ⟨candidate21GroupedFastMask150UnitValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask150UnitSteps :
    BitPlane.stepCheck candidate21GroupedFastMask150UnitValues
        candidate21GroupedFastMask150UnitEdges candidate21GroupedFastMask150UnitStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask150UnitActive : List ℕ :=
  [2, 11, 23, 50, 71, 74]
private def candidate21GroupedFastMask150UnitActiveMask : ℕ :=
  0x4800004000000800804
private def candidate21GroupedFastMask150UnitR (r : Fin 84) :=
  BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask150Unit.cost r) r.val
    (candidate21GroupedFastMask150UnitStart r) candidate21GroupedFastMask150UnitEdges
    candidate21GroupedFastMask150UnitValues
private theorem candidate21GroupedFastMask150UnitRanges (r : Fin 84)
    (hg : candidate21GroupedFastMask150Unit.guard r = true) :
    BitPlane.rangeCheck 1 84 (candidate21GroupedFastMask150Unit.cost r) r.val
        (candidate21GroupedFastMask150UnitStart r) candidate21GroupedFastMask150UnitEdges
        candidate21GroupedFastMask150UnitValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask150UnitShiftCost
      candidate21GroupedFastMask150UnitMasks candidate21GroupedFastMask150UnitCover
      candidate21GroupedFastMask150UnitActive candidate21GroupedFastMask150UnitActiveMask
      (by decide +kernel) (by decide +kernel) candidate21GroupedFastMask150UnitR _
      (by decide +kernel) r ((detFortySixShiftWord7FastUnitGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask150Unit.cost v = 0 ∨
      candidate21GroupedFastMask150Unit.cost v < v.val at hv
  simp only [candidate21GroupedFastMask150UnitR, BitPlane.rangeCheck, ite_eq_left hv]

private def candidate21GroupedFastMask150MultiplePoints : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[0xb2c2ae8f3b4a9c9bc8c3eaae1139b3,
          0x4cc253b722fecb5f87a2d5da1a91e07d135604e969dd19ab617d9414b1b98120],
        freelyPackedNat%[0x38dc4bc8fe71f74f6aa464ba14e278a,
          0xa2dd9a62d1f73f75a596ed9b6d0442338641dc313f3445eae9ede30def90df26],
        freelyPackedNat%[0x1f9de2a388bd0bb7026159ee6a872,
          0x54667312c0a30b05f792c6edaf3c478b5fa72500f8756cfa8782aa6db3772b84],
        freelyPackedNat%[0x10f77d9aeddd544203f3c265bd16257,
          0x7b1f3b775d19e43a1eba7d64b7c148b39dcc38e9f7fc245b39ffce89a2eeb7ec],
        freelyPackedNat%[0x1c66d5ea7e2d8566d8842d90fadf6b,
          0x81417af718e4260dd58a7daddab2ff6468d4d84b15bb78ad4c04a85c7b99c800],
        freelyPackedNat%[0x8fa041efdcecc900a6dad1a00d0392,
          0x00e67a72d9fdd9b2262d021283cec03844719168c983fc46fa9b66a000000000],
        freelyPackedNat%[0x1648d2611a02460c9008220d80703a3,
          0x81c62bf3dff9effff9cb3f3dbc317fcabb0e0e920240001019002a0140200504],
        freelyPackedNat%[0x37b3c33fe75ca8d70f478dc27d0dc1c,
          0xfe989589a00a000080000a1021282a20280408828048a0000100000140000504],
        freelyPackedNat%[0x14088000210308108030100000021,
          0x00000000000000000000000001c0001040000000000000000000300000000800]],
      [freelyPackedNat%[0x20000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000],
        9444732965739290427392]⟩,
    ⟨[freelyPackedNat%[0x9120004800820895044004a0100448,
          0x0500098a8722900d098c858000154040104044200a00081140204300a08c8160],
        freelyPackedNat%[0x69800112400009308058200100040,
          0x014011032032000f10208410880180522101104009002024283408a09280852a],
        freelyPackedNat%[0x1f92000120000087094507001000c0,
          0x044411c3040210040908851008514058004132200200204360100980c8040000],
        freelyPackedNat%[0x6020049040228830d440188001488,
          0x100618c1a402100f008001108845001c100130c001000841281441a034040540],
        freelyPackedNat%[0x8ca80041008208930d450200301440,
          0x10461980820000000808000000458204200072c002000011480401808c000c00],
        freelyPackedNat%[0x1db00041008028020d058788200000,
          0x074719418110800d1900000000448214204140a0080000200820000000000000],
        freelyPackedNat%[0x169000010002209709040308200080,
          0x0101108006001040022480800000400000000000000020000800000000000800],
        freelyPackedNat%[0x808204000000020400000080000000,
          0x01000101000000000000000080004008004020000000001000000a0000000000],
        freelyPackedNat%[0x40,
          0x0000000000000000000000000000000000000000000000000000000000000000]],
      [freelyPackedNat%[0x24005b0808875d108f0002812480102,
          0xa030a21440c00a0084136860308a200000800111c0bcd080814b940101405090],
        freelyPackedNat%[0x34045a3a24855d568d01a5841cb2213,
          0xe080641458c80db0e403724262a824818e30811fb4abd1888301344901617090],
        freelyPackedNat%[0x604491a65a68512830b83802064b30,
          0x4898260010c544a06001606a028a10800e868808b0b7c5088202800e00100284],
        freelyPackedNat%[0x16000e3041b701000029050430e0205,
          0xa888c00450844d006451500312a82c2104300103a48d02081048305b01203010],
        freelyPackedNat%[0x340401026cb50012892884803830202,
          0x2800c43408416b200442780b01a23081ca8e080c904614088240805700420000],
        freelyPackedNat%[0x26000038488745428120028530ca226,
          0xc00020004008268044404802072a282104b08107647083800500300000000000],
        freelyPackedNat%[0x2000018008924400842a020540b2100,
          0x80a0400400040000801000406008002000000000800880001000100000000000],
        freelyPackedNat%[0x540020021044080080000040010,
          0x0000000000000000000000000080002000000000100000001040000000200000],
        13803492693581127574869511724554050904902217944340773110325048447598592]⟩,
    ⟨[freelyPackedNat%[0x4001203200044600e0c0002002004,
          0xc000180004000020000000010000042000600000180c83004002009010200080],
        freelyPackedNat%[0x401040330000464440c080a00a000,
          0xc200180006000064804000018420000000040000180401100020401000200000],
        freelyPackedNat%[0x4000203200000000c0c0000002000,
          0x00203840220200000008000000000000406000001a0c00004000000010008800],
        freelyPackedNat%[0x400002002040002000000000002000,
          0x0000000000000000000840000000000000600000020c00000000000000000000],
        freelyPackedNat%[0x2000000008000000000000,
          0x0000000000020000000800000000000000000000020800000000008010000000],
        freelyPackedNat%[0x2008000000000000,
          0x0020000000000000000000000000000000000000080800000000000000000000]],
      [freelyPackedNat%[0x1404004c00c000020a25050044020,
          0x00108020080c651060102a202002000082820108a04044080000200700011204],
        freelyPackedNat%[0x280a28200305120800400004821a82,
          0x2802001040010800060401884012488e20006086402020470800090001142412],
        freelyPackedNat%[0x100000000000000000,
          0x0000002001000000008000400000000000000000000000000000000000000000]]⟩,
    ⟨[freelyPackedNat%[0x8000000020208100000100000061,
          0x0100030100000000000000000180000000000000000000000000200000000000],
        freelyPackedNat%[0x21,
          0x0000000000000000000000000080002000000000000000000000200000000000],
        freelyPackedNat%[0x10000000000000000020000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000]],
      [freelyPackedNat%[0x3ba7ffdfcdf9fdf1ef3f1fefdffdf9e,
          0x3edfe4fefbfdfffffff7bffffe7fffdfff9fffffe5f3feffbfffdf7fefff7fff]]⟩⟩
private def candidate21GroupedFastMask150MultipleValues : BitPlane.Words :=
  [freelyPackedNat%[0x19c18f1b8cc46f8f9e37c39f3b6c306,
      0x161d87d61ae3aeadf5d2efe5f5f37fc2fce9bf27dc9efec55febbcebef8abfaf],
    freelyPackedNat%[0x2f7efeeef7bfbbfefddefdfeeef7efb,
      0xfdef7bfdefdefd72efaf53dfcbfcf3bff37e4eff3bed3dbffd957f967d7fee57],
    freelyPackedNat%[0x175d5825f528925aa8257f5625f529,
      0x557ed284bb2625196b5e3ab468a62595a6dce9a1a834548cf533d65f5ae69b35],
    freelyPackedNat%[0x3ec60402efecf5c650c69fdbbd00831,
      0x9c7ba4eb04043ddd4cebdfb8b138cad9ca908235353652a97ba4a725e9b4cda0],
    freelyPackedNat%[0x135332b4e65a24accb53b2d676c9a6c,
      0xb8c8b25b6cbc8fa539b876496d69a635595458708b713207eb616d633aabd4a3],
    freelyPackedNat%[0x169b5515cd2cf2b9f17a25baaaf4eb2,
      0xc4a5d89642660bc99974d4a9be42b465ede15176f4255849ae47b5d5b033f93a],
    freelyPackedNat%[0x1922751a077b48c0e3a001dfd087fc5,
      0x090b27124fd91b6fc499586b3a73473b70e66364f9ba6b92d38a064624fa61f2],
    freelyPackedNat%[0x1bb7ae4015697dbb5440694bff3ac28,
      0x90abf564f288220148d955636ed7d2eaa93da8ca5068d30ccab32d9686e37b38],
    freelyPackedNat%[0x20100020b76f7fe9af3f1e846062860,
      0x598fecf7fb79cc76111e60422dc2429b69852af2ee74fc1f1bfc1fe7f8dc76c0],
    freelyPackedNat%[0x1ddbc7bb198d92b2294cace884330b1,
      0x60cdd5469c618f8761e07593716b9713be41fc7f9037a00fed4015f940df8504],
    freelyPackedNat%[0x21e84f43c1d31e08660f60e70783f10,
      0xff8e14f99f89f007fe007fec212bbdf46845d702907f5fe019400ffebf000d04],
    freelyPackedNat%[0x3e184ffc01fce2087ff020fff803f8e,
      0x018fe8019ff60007ffff800020ebffcf97ba0002907fffffe6bfc00000000d04],
    freelyPackedNat%[0xc077fde21034c377f4f080043faf,
      0x7ef012811ff7fff880000a108143d5d7d7bbd77fffc8a01009402a0140200800],
    freelyPackedNat%[0x3ffbb000002301446fffdfe7ffbc061,
      0x018011809fffffff7ffff5ef5ed44030400000029048a01019401a0140200504],
    freelyPackedNat%[0xc488020020208377f6ff7ffbffce,
      0x7efffefee008000080000a10a1686a1868442880000000001000100000000800],
    freelyPackedNat%[0x3ffbb77fdfdefebb900020100000021,
      0x018011818008000080000a10a1282a08284428829048a01009400a0140200504],
    freelyPackedNat%[0xc48802023034c5880b0180040031,
      0x8100010100000000000000000040401040000000000000001000100000000800],
    freelyPackedNat%[0x10000000000000000000000000040,
      0x0000020000000000000000000180002000000000000000000000200000000000]]
private def candidate21GroupedFastMask150MultipleEdges : ℕ :=
  freelyPackedNat%[0xe2440101181a62c40580c0020038,
    0xc0c009c0c00400004000050850f4351c34221441482450080ca01d00a0100682]
private def candidate21GroupedFastMask150MultipleStep : List Bool :=
  [false, false, true, false, true, false, false, true, true, false, true, true, false,
    true, false, true]

private def candidate21GroupedFastMask150MultipleStartPacked : Array ℕ :=
  #[freelyPackedNat%[0x40000,
      0x0000001e00000381a00060001200038180000028100000018000200000000000],
    freelyPackedNat%[0xf8003a0,
      0x00007036000000034000c80000000000030000b8580000000502600000482200],
    665606682320018112295377897203513039369754405737192689283019058586535346688,
    freelyPackedNat%[0x104800,
      0x0000fc7c00000000000000f474001c8006e001a8d00000198c80000188006000],
    freelyPackedNat%[0x28940000,
      0x0270009800000009600000009400249200000000008e002311400000010c8400],
    freelyPackedNat%[0x2d164000,
      0x000000000000160ae000015400000000000002a000a400000000000000000000],
    freelyPackedNat%[0x198000,
      0x000000ca000019000000000000000018cc40000000c0002f000000000174b600],
    1571996961938007527431873748681725738060064395136828573270383252390119735296,
    freelyPackedNat%[0x1e0000,
      0x03b800000000000ea00001d0e600001c40000000000000380000000000000000],
    freelyPackedNat%[0x43000000,
      0x000208000000001020000200000000000000000000fe0000000f8003d1e40000],
    29676639916557393919647936327587160600794847634146347045366005760,
    freelyPackedNat%[0x4e000000,
      0x00026c00004d0000000000000000002652800002480000000000000488000000],
    2332238125507532797775256256684093799290830920671181575299896109894541065216,
    freelyPackedNat%[0x578015c0,
      0x000000000000000000056ab00000550015000000014e00000014c00000000000],
    freelyPackedNat%[0x16e0,
      0x05b0000000002d400005a2cc0000000000000002c96200002c00000000000000],
    38669357097049435193866499336385104354367365934896694434090545152,
    2756281421054279554149944101158961351001234585500088173017258331037426088448,
    freelyPackedNat%[0x1960,
      0x0000019400648000000003200000638000000000000000003198a00003100000],
    17524541896428826527953509217993626746880,
    freelyPackedNat%[0x350000,
      0x000000000000000000000349a200000000000000000000680019e00000000000],
    167913108963683953468401957555017543458581974528930550382592,
    87578123412117447719031471578947146416951513134422988181995520,
    freelyPackedNat%[0x378000,
      0x00037400000000000000000000000000000000000000000000000006e001b600],
    91193734011700278610634893283148958821912973278414997899182080,
    freelyPackedNat%[0x75001cc0,
      0x000000000000000000000000000000000000000000000000395c800000000000],
    95211079122345173825881245560270489334169000639817091874029568,
    39876991652423932810448196090434945024,
    3448898572981486446557536932382660767514494284082239197825823705314835562496,
    1438117611133608471512425875392822491341437686513664,
    freelyPackedNat%[0x3f4000,
      0x000001f800003ec000000000000000000000000001f4007c8000000000000000],
    7150209268342747709284551229936292730949123541582139404486568920334991360,
    22373565625051703972716880438638759903232,
    7398672083866747494584345885253397254691361751177061886889704406873276416,
    811148183586766011699734130539763384849988343409147904,
    freelyPackedNat%[0x8a44c000,
      0x0000000000000022200000000000000000000004400000000000000000000000],
    111682194075999824150166365417710800875293108067904102053587456,
    7800321369206694611791007475139585509190707783303132249408333353381265408,
    freelyPackedNat%[0x23a0,
      0x08e00000000000000000000000000000000000000000000046c0000000000000],
    15690688960281672362191544679949272437173450224540854961702628761943040,
    185711518946114262262705047994368,
    16229949600045584701619526452229574574529940748715558803521945785073664,
    25826567651101969181552745229482025025536,
    freelyPackedNat%[0x4d0000,
      0x0000000000004c80000000000000000000000000000000988026000000000000],
    243238617131238034988592372823577131134782168376084373962752,
    387475232296324026043425882112,
    freelyPackedNat%[0x2860,
      0x0005040000000000000000000000005027a000000000000000000009e0027600],
    3733694163421397925768679495775498189601192804352,
    freelyPackedNat%[0xa5002920,
      0x0000000000000000000000000000000000000000000000005200000000000000],
    9275947090221098791519002314476961588823131650578471724601686223533899776,
    56326250554337248685067677122221309952,
    4848246786355406931414189887765121248209577010659595263847303301908436877312,
    freelyPackedNat%[0x2b60,
      0x0000000000000000000005680000000000000005600000000000000000000000],
    freelyPackedNat%[0x578000,
      0x000000000000000000000000000000000000000002ba00ae0000000000000000],
    freelyPackedNat%[0x584000,
      0x0000000000b0002be00000000000000000000000000000000000000000000000],
    30114989472503054016508652757711486713856,
    freelyPackedNat%[0x5a4000,
      0x0005a0000000000000000000000000000000000002cc0000002ca00b20000000],
    146633097628145555954846519272763020357279239745503246394851328,
    freelyPackedNat%[0xb9800000,
      0x000002e400000000000000000000000000000005c40000000000000000000000],
    149846972627150843194287965110813412685195429170245431892043776,
    16377172062733228787496842209817133668368384, 6791428238074707968]
private def candidate21GroupedFastMask150MultipleStart (r : Fin 1932) : ℕ :=
  ((candidate21GroupedFastMask150MultipleStartPacked.getD (r.val / 32) 0) >>>
      (9 * (r.val % 32))) %
    512

private theorem candidate21GroupedFastMask150MultipleNumbers :
    (BitPlane.quadratic candidate21GroupedFastMask150Coeffs
            candidate21GroupedFastMask150MultiplePoints).check
        ⟨candidate21GroupedFastMask150MultipleValues, []⟩ =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask150MultipleSteps :
    BitPlane.stepCheck candidate21GroupedFastMask150MultipleValues
        candidate21GroupedFastMask150MultipleEdges
        candidate21GroupedFastMask150MultipleStep =
      true :=
  by decide +kernel
private def candidate21GroupedFastMask150MultipleActivePart0 : List ℕ :=
  [1, 5, 7, 10, 11, 14, 15, 17, 19, 21, 22, 25, 30, 33, 34, 37, 38, 42, 43, 45, 51, 53,
    57, 58, 61, 63, 65, 66, 67, 74, 79, 83, 85, 86, 89, 90, 91, 97, 99, 102, 103, 106,
    107, 109, 111, 113, 114, 121, 122, 125, 126, 129, 130, 134, 135, 137, 142, 143, 145,
    149, 153, 155, 158, 159]
private def candidate21GroupedFastMask150MultipleActivePart1 : List ℕ :=
  [169, 171, 178, 181, 182, 190, 191, 193, 194, 199, 201, 205, 206, 214, 217, 222, 227,
    237, 245, 247, 250, 251, 263, 270, 273, 274, 277, 283, 286, 290, 291, 293, 297, 306,
    309, 314, 319, 329, 337, 339, 341, 342, 343, 355, 362, 365, 366, 375, 378, 383, 385,
    389, 398, 401, 406, 411, 421, 425, 429, 431, 434, 435, 445, 447]
private def candidate21GroupedFastMask150MultipleActivePart2 : List ℕ :=
  [454, 457, 458, 466, 467, 470, 475, 477, 481, 490, 493, 498, 503, 513, 521, 523, 526,
    527, 539, 546, 549, 550, 559, 562, 567, 569, 573, 582, 585, 590, 613, 615, 625, 626,
    638, 659, 661, 677, 682, 689, 694, 705, 707, 730, 734, 751, 753, 758, 773, 774, 797,
    799, 814, 822, 842, 843, 845, 866, 881, 889, 891, 898, 914, 935]
private def candidate21GroupedFastMask150MultipleActivePart3 : List ℕ :=
  [937, 950, 953, 958, 970, 981, 983, 986, 1006, 1027, 1029, 1034, 1046, 1050, 1066, 1073,
    1075, 1098, 1109, 1118, 1119, 1121, 1142, 1165, 1167, 1177, 1178, 1190, 1211, 1213,
    1217, 1226, 1234, 1241, 1257, 1259, 1282, 1286, 1297, 1303, 1305, 1325, 1326, 1349,
    1351, 1366, 1374, 1395, 1397, 1418, 1441, 1443, 1453, 1454, 1466, 1469, 1487, 1489,
    1510, 1533, 1535, 1538, 1549, 1558]
private def candidate21GroupedFastMask150MultipleActivePart4 : List ℕ :=
  [1562, 1579, 1581, 1602, 1618, 1625, 1627, 1642, 1650, 1661, 1671, 1673, 1694, 1717,
    1719, 1726, 1742, 1763, 1765, 1769, 1786, 1790, 1809, 1811, 1814, 1834, 1849, 1855,
    1857, 1878, 1894, 1901, 1903, 1926]
private def candidate21GroupedFastMask150MultipleActive : List ℕ :=
  candidate21GroupedFastMask150MultipleActivePart0 ++
          candidate21GroupedFastMask150MultipleActivePart1 ++
        candidate21GroupedFastMask150MultipleActivePart2 ++
      candidate21GroupedFastMask150MultipleActivePart3 ++
    candidate21GroupedFastMask150MultipleActivePart4
private def candidate21GroupedFastMask150MultipleActiveMask : ℕ :=
  freelyPackedNat%[0x400000a0400040000282000400004a0000,
    0x440002280000400040a0000040000280200404000a0400040000280004402004,
    0xa0000040000280002400600a0000040000280000404000a00000600002820044,
    0x00000a0002040402280000400600a00000400002c0200400000a040004400428,
    0x0000400004a0040042400280000400040a02000400002c0000404000a0000060,
    0x004280004400000a0042042000280000400600a000004240228480640800ca02,
    0x00842402284c0640a00ca220084240228480640800ea02008424022c48264080,
    0x0ca0200842406286c0640a00ca22c2c66606acca0e68840ea6282c66426acca2]
private def candidate21GroupedFastMask150MultipleR (r : Fin 1932) :=
  BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask150Multiple.cost r) r.val
    (candidate21GroupedFastMask150MultipleStart r)
    candidate21GroupedFastMask150MultipleEdges candidate21GroupedFastMask150MultipleValues
private def candidate21GroupedFastMask150MultipleActiveTest (i : ℕ) : Bool :=
  if h : i < 1932 then candidate21GroupedFastMask150MultipleR ⟨i, h⟩ else true
private theorem candidate21GroupedFastMask150MultipleActivePart0Valid :
    candidate21GroupedFastMask150MultipleActivePart0.all
        candidate21GroupedFastMask150MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask150MultipleActivePart1Valid :
    candidate21GroupedFastMask150MultipleActivePart1.all
        candidate21GroupedFastMask150MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask150MultipleActivePart2Valid :
    candidate21GroupedFastMask150MultipleActivePart2.all
        candidate21GroupedFastMask150MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask150MultipleActivePart3Valid :
    candidate21GroupedFastMask150MultipleActivePart3.all
        candidate21GroupedFastMask150MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask150MultipleActivePart4Valid :
    candidate21GroupedFastMask150MultipleActivePart4.all
        candidate21GroupedFastMask150MultipleActiveTest =
      true :=
  by decide +kernel
private theorem candidate21GroupedFastMask150MultipleActiveValid :
    candidate21GroupedFastMask150MultipleActive.all
        candidate21GroupedFastMask150MultipleActiveTest =
      true :=
  by
  simp only [candidate21GroupedFastMask150MultipleActive, List.all_append,
    candidate21GroupedFastMask150MultipleActivePart0Valid,
    candidate21GroupedFastMask150MultipleActivePart1Valid,
    candidate21GroupedFastMask150MultipleActivePart2Valid,
    candidate21GroupedFastMask150MultipleActivePart3Valid,
    candidate21GroupedFastMask150MultipleActivePart4Valid, Bool.true_and]
private theorem candidate21GroupedFastMask150MultipleRanges (r : Fin 1932)
    (hg : candidate21GroupedFastMask150Multiple.guard r = true) :
    BitPlane.rangeCheck 23 1932 (candidate21GroupedFastMask150Multiple.cost r) r.val
        (candidate21GroupedFastMask150MultipleStart r)
        candidate21GroupedFastMask150MultipleEdges
        candidate21GroupedFastMask150MultipleValues =
      true :=
  by
  apply
    ShiftMaskRow.initial_sparse candidate21GroupedFastMask150MultipleShiftCost
      candidate21GroupedFastMask150MultipleMasks
      candidate21GroupedFastMask150MultipleCover
      candidate21GroupedFastMask150MultipleActive
      candidate21GroupedFastMask150MultipleActiveMask (by decide +kernel)
      (by decide +kernel) candidate21GroupedFastMask150MultipleR _
      candidate21GroupedFastMask150MultipleActiveValid r
      ((detFortySixShiftWord7FastMultipleGuardValid r).trans hg)
  intro v hv
  change
    candidate21GroupedFastMask150Multiple.cost v = 0 ∨
      candidate21GroupedFastMask150Multiple.cost v < v.val at hv
  simp only [candidate21GroupedFastMask150MultipleR, BitPlane.rangeCheck, ite_eq_left hv]

theorem candidate21GroupedFastMask150_universal :
    Universal candidate21GroupedFastMask150Matrix.toQuadraticForm' := by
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
    have hRep := candidate21GroupedFastMask150Multiple.represents_of_bitplane_initials
        candidate21GroupedFastMask150Coeffs (by decide +kernel)
        candidate21GroupedFastMask150MultiplePoints candidate21GroupedFastMask150MultipleValues
        candidate21GroupedFastMask150MultipleEdges candidate21GroupedFastMask150MultipleStep
        candidate21GroupedFastMask150MultipleStart candidate21GroupedFastMask150MultipleNumbers
        candidate21GroupedFastMask150MultipleSteps (by decide +kernel)
        candidate21GroupedFastMask150MultipleRanges (n := k) hk (by trivial) (by
          apply decide_eq_true
          change (k % 1932) % 4 ≠ 0 ∧ (k % 1932) % 23 ≠ 0
          simpa only [Nat.mod_mod_of_dvd k (by decide : 4 ∣ 1932),
            Nat.mod_mod_of_dvd k (by decide : 23 ∣ 1932)] using And.intro hk4 hk23)
    simpa only [heq] using hRep
  · have hRep := candidate21GroupedFastMask150Unit.represents_of_bitplane_initials
        candidate21GroupedFastMask150Coeffs (by decide +kernel)
        candidate21GroupedFastMask150UnitPoints candidate21GroupedFastMask150UnitValues
        candidate21GroupedFastMask150UnitEdges candidate21GroupedFastMask150UnitStep
        candidate21GroupedFastMask150UnitStart candidate21GroupedFastMask150UnitNumbers
        candidate21GroupedFastMask150UnitSteps (by decide +kernel)
        candidate21GroupedFastMask150UnitRanges (n := n) hn (p) (by
          apply decide_eq_true
          change (n % 84) % 4 ≠ 0
          simpa only [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 84)] using hn4)
    simpa only [one_mul] using hRep

theorem candidate21GroupedFastMask150_target_universal :
    Universal (candidate21FullUpgradeQuadTarget 150).toQuadraticForm' :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := candidate21FullUpgradeQuadTarget 150) (B :=
      candidate21GroupedFastMask150Matrix) (by decide +kernel)
  rw [he]
  exact candidate21GroupedFastMask150_universal

end Freely290
