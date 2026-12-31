/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.NineteenShiftMaskBlocks

public import LeanPool.Freely290.NineteenMultipleNaturalUniversal
public import LeanPool.Freely290.BalancedFiniteBool
public import LeanPool.Freely290.NineteenMultiplePackedInitial

/-! # Candidate 12 orthogonal family 27 bundled

Finite checks and representation data for escalation candidate 12.
-/

@[expose] public section
namespace Freely290

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal family 27 bundled matrix.
-/
def candidate12OrthogonalFamily27BundledMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -4], ![0, 2, -1, -3], ![0, 0, 3, 8], ![0, 0, 0, 10]]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal family 27 bundled unit
masks.
-/
def candidate12OrthogonalFamily27BundledUnitMasks : List ShiftMaskRow :=
  [⟨0, 0xaeeeeee6eeeea6ee6eaee⟩, ⟨1, 0x400000080000480080400⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal family 27 bundled unit.
-/
def candidate12OrthogonalFamily27BundledUnit (r : Fin 84) : ℕ :=
  ShiftMaskRow.select candidate12OrthogonalFamily27BundledUnitMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal family 27 bundled multiple
masks.
-/
def candidate12OrthogonalFamily27BundledMultipleMasks : List ShiftMaskRow :=
  [⟨0,
      freelyPackedNat%[
          0x604e4c2ac884680,
          0x0ae2604e4c2a888068208a2604c4c2ac8846820ae0204e4c2ac8842820ac2600,
          0xe4c28c8846820aa2404c0c2ac8846820ae2204e4c2ac8846820ae2600e4c2888,
          0x846820ae2604e0c0ac8846820ae2604a4c2ac8842820ac2604e482a88846820a,
          0xe2404e4c2ac8844820ae2604e4c2ac8842800ac2604e4c2ac88068208e2404e4,
          0xc0ac8846820ae0604a4c2ac8846820ae2604e482ac8846820aa2604c4c0ac884,
          0x4820ae2204a4c2ac8846800ae2600e4828c88068208e2604e0c2ac8844820ae0
        ]⟩,
    ⟨1,
      freelyPackedNat%[
          0x60080402008060,
          0x2004060080c02008020200c060000802008060200e060080402008460202c060,
          0x080c22008020200c2600c0c02008060200c060080c020080602004060080c220,
          0x00060200c0600c08020080602008060480c020084602024020084c0200806020,
          0x0c260080802008060200c060080c02008460202c060080c02000060200c26000,
          0x0c02008060200a060480402008060200c020084c02000020200c060080c02008,
          0x0602008060480c02008060200c020084c22008060200c060040c02008060200e
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x8a000040022800,
          0x440008a0000440228004200088200440022800040008a000040002800440008e,
          0x000000022800440008a200040022800440008a000040002800440008e0000040,
          0x2a800440008a000040020800040008a000040022800440008a00004402280044,
          0x0008a000440022800040008a000040022800440008a00004002a800420008800,
          0x0040020800440008a000040022800440008a00004002a800440008a200040020,
          0x800440008a000040002800440008e00000002280042000880000400228004400
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x800000800200004,
          0x0008800000000204040000080200000020000400008000008002000040000800,
          0x0000402000440040800000000200004000080000000020000400080000000402,
          0x0000000008000002002000040000800000000200004000884000000020000000,
          0x0080000000020020400008000000002000040000000000000204004000080200,
          0x0200200004000080000080020000400000400000002000440040800000200200,
          0x2040000800000000200004000084000004020000400008020000002002040000
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x2,
          0x0000000000000000004000000008000000000000004000000000000000000000,
          0x0000000000000000000000000000000000040000000000000000008000000000,
          0x0000400000000000000020000004000000000000000000000000000000000400,
          0x0000000000000000000000000000000000020000800000000000000040000008,
          0x0000002000000400000000000000000008000000000000000000000000000000,
          0x0000000400000000000002000000000000000000004000000800000000000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x2000040000,
          0x0000000002000040000804000000200004000080000000020000400000000000,
          0x0020000400008000000002000040000800000000200004000080000000020000,
          0x4000080000000020000400008000000002000040000800000000200000000080,
          0x0000000200004000080000000020000400008000000002000040000800000000,
          0x2000040000800000000200004000000000000020000000008000000002000040,
          0x0008004000002000040000800000000200000400080000000020000400008000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x8000000000000000000000000000000000000040000000000000200008000000,
          0x0000000000000000000000000000000000000000000002000000000000000000,
          0x0000000000000004000000004000000000000000000000000000000004000000,
          0x0000000000000000040000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000080000000000000400000000000000000000,
          0x0000000000000000020000000000000000004000000000000000000000000000
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x40000000000000000000000000000000000000000000,
          3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000002,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal family 27 bundled
multiple.
-/
def candidate12OrthogonalFamily27BundledMultiple (r : Fin 1596) : ℕ :=
  ShiftMaskRow.select candidate12OrthogonalFamily27BundledMultipleMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal family 27 bundled tail.
-/
def candidate12OrthogonalFamily27BundledTail :
    NineteenMultipleNaturalTailCertificate candidate12OrthogonalFamily27BundledMatrix
    where
  coefficient := 205
  change := ![![1, 0, 0, 53], ![0, 1, 0, 5], ![0, 0, 1, -41], ![0, 0, 0, 38]]
  change_checked := by decide +kernel
  unitRows := candidate12OrthogonalFamily27BundledUnit
  multipleRows := candidate12OrthogonalFamily27BundledMultiple
  unit_checked :=
    nineteenMaskUnitBlock 205 candidate12OrthogonalFamily27BundledUnitMasks
      (by decide +kernel) (by decide +kernel)
  multiple_checked :=
    nineteenMaskMultipleBlock 205 candidate12OrthogonalFamily27BundledMultipleMasks
      (by decide +kernel) (by decide +kernel)

open BitPlane

private def candidate12OrthogonalFamily27BundledUnitPackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -4, -1, -3, 8⟩

private def candidate12OrthogonalFamily27BundledUnitPackedV : BitPlane.Vector :=
  ⟨⟨[0x200440a20f1dbedfe4e20901c0402056b502fbb7bafefecb7889eb2000920827120,
        0xc7fdbd1315849141acaece652e157b0a9f9328dc50086c92d7910d6c8d220195a5a52,
        0x3e5931807f5d09089d56dc78a8ebe0bdcb19ee60fa4a2e2f20c0a8cb700540edc12962,
        0x78b03f4b341cc6e40e009852ec2bf21ddb9ee2877f3bd70e9801521fc714a9219c5614,
        0x3dffd0511ba14ef38022f2837a45085cf41b88700f7b700bdfff805db80709d2007560,
        0x5fe7ee0c40017f7f7f5d0003fefc66a2001feeff7084002bd77c7a80000fa8fbff8000,
        0x100000000000600000000000],
      [0x1000000000000000100000000000000052000000000000000,
        0x2080000000000000000100000000000100000000000000002000000600000000,
        0x2000000000000000000000000000000100000000000000040000001200000008,
        0x2000000000000001000000000000000100000000000000052000000400000000,
        0x100000000000000000000000000000000000000000000]⟩,
    ⟨[0x251e0ba7977200000000000505ab95190b20000000004000000000000011f60c20a898,
        0x250c092703102000834002c000a9111800001280091043006900040a0011940c20a818,
        0x240008a68641018081a0060100aa84180a0218808b01ac040481490602111604002010,
        0x211801a10441a0800080040505829100000003808b1088204a8201320000000c200008,
        0x201800a280002180a0a00100000391010000400080400020088301200000a004000880,
        0x8000000000040100000000001100000000042000000000105600000000],
      [0x52e1f458688c400008000002fa546ae674d00000000000000000000000ee09f3df5766,
        0x12413050400408145800a0001a0002003040202e64000000806890c0684400024b5402,
        0x58414450400412681c00381060504046d05ca0180404105090303000052e00a2984222,
        0x5a40c4502000122110161020e20400600484047834a0009a806432c1bc080030040044,
        0x1060845820800240140a28004a0042442000805a44a0000000182040406009e1415700,
        0x420010000000180c4000000290100800000524000000000000008000000a0000000000]⟩,
    ⟨[0x40000000000000000000000000,
        0x80000000000000080000000000040000000000000000000000000],
      [0x72e5b6bbe5bf0fb61365f2db4b20fbed609caef44f971a52736d7adb4d7bb6df6d86de,
        0x64becd2f3bd996eb35bf1f6ed0ed7dfe4da76b61deffacbf559e4b6dd73b9cfdb6cb7c,
        0x108524004022019401a8425249604001e41900ba02881250822902020044200021000,
        0x20008800000080004000060000000000000e00000000a000040000004100402000,
        0x10000000000000000000000000000000000000000000000040000000100000000]⟩,
    ⟨[], [0x800000000204000080000000000000080100000000040000000000000800000000001]⟩⟩

private def candidate12OrthogonalFamily27BundledUnitPackedN : Words :=
  [0x1fffffffffff800000000001fffffffffffffffffffffff800000000000,
    0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x555555555554aaaaaaaaaaad55555555555555555555555555555555552aaaaaaaaaaa,
    0x1999999999993333333333319999999999866666666666666666666666333333333333,
    0x4b4b4b4b4b4b69696969696b4b4b4b4b4b52d2d2d2d2d2d2d2d2d2d2d2969696969696,
    0x126d926d926db24db24db24d926d926d927b649b649b64a49b649b649b5b24db24db24,
    0x36db4924b6db692496db6924b6db4924b6c92db6d2492d92492db6d2493692496db692,
    0x24926db6db6db24924924db6db6d9249248db6db6492491b6db6db649224db6db6db24,
    0x471c71c71c703c71c71c71c0e38e1c71c711c71c78e38e238e38e3871c471c71c71c38,
    0x781f81f81f81c07e07e07e0703f01f81f81e07e07f03f03c0fc0fc07e0781f81f81fc0,
    0x7fe001ffe001ff8007ff8007fc001ffe001ff8007ffc003ff000fff8007fe001ffe000,
    0x7ffffe000001fffff8000007ffffe000001fffff8000003fffff0000007ffffe000000]

private def candidate12OrthogonalFamily27BundledUnitPackedE : ℕ :=
  0x3ffffffffffefffffffffffbffffffffffefffffffffffdfffffffffffbfffffffffff

private def candidate12OrthogonalFamily27BundledUnitPackedS : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate12OrthogonalFamily27BundledUnitPackedOffset (r : Fin 84) : ℕ :=
  (if r.val < 42 then
    (if r.val < 21 then
      (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 94] :
            Array (ℕ)).getD
        r.val 0
    else
      (#[94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 94, 141, 141, 141, 187, 187, 187, 187,
              187, 187, 187] :
            Array (ℕ)).getD
        (r.val - 21) 0)
  else
    (if r.val < 63 then
      (#[187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 233, 233,
              233, 233, 233, 233, 233] :
            Array (ℕ)).getD
        (r.val - 42) 0
    else
      (#[233, 233, 233, 233, 233, 233, 233, 233, 233, 233, 233, 233, 233, 233, 233, 233,
              233, 233, 233, 233, 279] :
            Array (ℕ)).getD
        (r.val - 63) 0))

private def candidate12OrthogonalFamily27BundledUnitPackedRow (r : Fin 84) : Prop :=
  nineteenNaturalUnitGuard r = true →
    rangeCheck 1 84 (candidate12OrthogonalFamily27BundledTail.unitCost r) r.val
        (candidate12OrthogonalFamily27BundledUnitPackedOffset r)
        candidate12OrthogonalFamily27BundledUnitPackedE
        candidate12OrthogonalFamily27BundledUnitPackedN =
      true

private instance (r : Fin 84) :
    Decidable (candidate12OrthogonalFamily27BundledUnitPackedRow r) := by
  unfold candidate12OrthogonalFamily27BundledUnitPackedRow; infer_instance

private theorem candidate12OrthogonalFamily27BundledUnitPackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 84,
        candidate12OrthogonalFamily27BundledUnitPackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledUnitPackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 84,
        candidate12OrthogonalFamily27BundledUnitPackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledUnitPackedCover (r : Fin 84) :
    candidate12OrthogonalFamily27BundledUnitPackedRow r :=
  by
  let b : Fin 2 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 2,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 84,
          candidate12OrthogonalFamily27BundledUnitPackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12OrthogonalFamily27BundledUnitPackedRow00
    · exact candidate12OrthogonalFamily27BundledUnitPackedRow01
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12OrthogonalFamily27BundledUnitPacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalUnitGuard ⟨n % 84, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12OrthogonalFamily27BundledTail.unitCost
          ⟨n % 84, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12OrthogonalFamily27BundledMatrix.toQuadraticForm' (1 * n) := by
  exact
    represents_scaled_initial (C := candidate12OrthogonalFamily27BundledUnitPackedCoeff)
      (s := 1) (P := 84) (by decide) candidate12OrthogonalFamily27BundledTail.unitCost
      nineteenNaturalUnitGuard candidate12OrthogonalFamily27BundledUnitPackedOffset (v :=
      candidate12OrthogonalFamily27BundledUnitPackedV) (target :=
      candidate12OrthogonalFamily27BundledUnitPackedN) (edge :=
      candidate12OrthogonalFamily27BundledUnitPackedE) (step :=
      candidate12OrthogonalFamily27BundledUnitPackedS) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
      candidate12OrthogonalFamily27BundledUnitPackedCover n hn hg hb

open BitPlane

private def candidate12OrthogonalFamily27BundledMultiplePackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -4, -1, -3, 8⟩

/-- Chunk 0 of the table `candidate12OrthogonalFamily27BundledMultiplePackedV`. -/
private def candidate12OrthogonalFamily27BundledMultiplePackedVChunk0 : Signed :=
  ⟨[freelyPackedNat%[
      0xf04a920,
      0x62812c338c47ff484a853442f9a4ca39a0f270d84207da03a0bb522925c31210,
      0x2a9a02f486313d200785c818e050c374e5849cb00c9cdeb882803b5cd227b100
    ],
        freelyPackedNat%[
            0x24352df,
            0x8a8671d0144b32d0af18dad15c6c968381237d684b021d3a1233111a81f2069a,
            0x081d663decae0d50603b6936f02300f8c5e878a42279b6a5c8a4e4e99e861719
          ],
        freelyPackedNat%[
            0xd6aaa14,
            0x4d058c6c786a1fe7936acf267e6fe0248fd9904ef88bbe762277f7c8e928a09a,
            0x8b26661d780cb33a680fe313227da9382b9fad15f953bc3fd10ab985ca070314
          ],
        freelyPackedNat%[
            0x7b2eb08,
            0xae2ef866eb9cf2e61bb2f2c9b48cdbe251dd61ff309bbd45bcc05102d9ea6f57,
            0x21fafb2ed657ea346489713d19bb981ab8531188060fed31b96608037d180bb0
          ],
        freelyPackedNat%[
            0x4cfb702,
            0xd601ed6c14d0f6c59ef3f078cd3116068ac269c4a18f698f3fbba2f3a68850d6,
            0xd9f4b3868e9225ec9a24a1c1e00ab12ab21fe3addd9200882b8620b56f1f3ec0
          ],
        freelyPackedNat%[
            0x7f73fc4,
            0xb1af74bb83eeccefe44cc933e470206cbf4d0f66f343d75f99ff71f55eb1a955,
            0x3a011552600104b6090481a0a02ab03ab39fd7fdfbedfcfe59f0d7eb02608a80
          ],
        freelyPackedNat%[
            0x6a101,
            0xa6a9a042187462b68440c970c03916269a4b6befbbcff3cf8e7ff3e3fe75b34b,
            0xe3bc6efddedadf5df4bb5a0c5b84c6e445201202402106020200002182c00100
          ],
        freelyPackedNat%[
            0x3cb3dc7,
            0x7c8739dbffc77b38f73315bd368dd89953b2f200246804101081801220840200,
            0xb048401860400618010070a66221283044204302003014840b8420b100608980
          ],
        freelyPackedNat%[
            0x420c220,
            0x0b00440400188401088822420842270020040410401008202600000001080400,
            0x0000800000a000200600000780c2004019c00400004003080008000200800200
          ]],
      [freelyPackedNat%[
          0x80000000000,
          0x0400000000000000004004000400000000000000000000000401000000004000
        ],
        freelyPackedNat%[
            0x4000000000000020,
            0x0400000000000000004000000000000100000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x40000000000000000000000000000000000000000000004000000000000020,
            0x0000000000000000004000000400000100000000000000000001000000000002
          ],
        freelyPackedNat%[
            0x40000000000000000000000000000000000000000000004000080000000000,
            0x0400000000000000004000000400000000000000000000000001000000004000
          ],
        freelyPackedNat%[
            0x10000000000000000000000000000000000000000000000000000000000000,
            0x0000000001000000000000000400000000000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x50000000000000000000000000000000000000000000000000000000000020,
            0x0400000000000000000004000000000000000000000000000000000000000000
          ]]⟩

/-- Chunk 1 of the table `candidate12OrthogonalFamily27BundledMultiplePackedV`. -/
private def candidate12OrthogonalFamily27BundledMultiplePackedVChunk1 : Signed :=
  ⟨[freelyPackedNat%[
        0xa0040e0,
        0x4038002100014040080450002d21000908e80088010414400081080000525000,
        0x198200300019b40000c64813e010e90000080230020ca08586100816a3002000
      ],
        freelyPackedNat%[
            0x2000080,
            0x6030002014004340000470000001001080000080039084400001401000501004,
            0x28120080005988000000250064102010008418000208180503010a0421000000
          ],
        freelyPackedNat%[
            0x2000048,
            0x0140800008050390080460008d0010988ca800200a8480004040000400120024,
            0x251600b20040001800824c9384018911008cc030006800042700600420000002
          ],
        freelyPackedNat%[
            0x80000b0,
            0x28788b000880c304000000808529018806ea00a81b0490500440000800819834,
            0x2886119120458c180044a5914010201100001040021400018710001200000108
          ],
        freelyPackedNat%[
            0xa004028,
            0x447001240480415000045400810801c88c2800381a100410c100040400801800,
            0x00820021104d341c0044c041440108000080025020401004a400080000004100
          ],
        freelyPackedNat%[
            0x8104038,
            0x0c4802001881c094000000000420000906000088288404100581001400400814,
            0x3802111220552008004064504011090100003800003000000200201080000100
          ],
        freelyPackedNat%[
            0xa000008,
            0x0040800010a0004000001000212000c906a000082800000040000808000240a0,
            0x0400000001510014000060010001800000000000000000040300000082000000
          ],
        freelyPackedNat%[
            0x100010,
            0x44300220000000000004000000000000040000001000000001000c0400000000,
            0x0080000000000000000000c00000000000000000000000000000000000000000
          ]],
      [freelyPackedNat%[
          0xc4be04,
          0x12865442e1580809b188882b020622003015f505c0032007382c93a33700250b,
          0xc200e20886804361e418100418e01488c452000b1580062a504090e1142b12d5
        ],
        freelyPackedNat%[
            0x1072a04,
            0x02854442e3581008458388490204a2002011f401400b4a07182a82203500250b,
            0x8208224482a0026023191008002006e00520050208004630408090a114289000
          ],
        freelyPackedNat%[
            0x5e8b500,
            0x828410104040040200d2883e5252e0244104a907c42009a91a06b1c2d008014a,
            0x8028c604c60243c3a601000c098404ee12110082d003032a000204411cf68064
          ],
        freelyPackedNat%[
            0x4f3a06,
            0x000404424110300a6660015142104a0061144c46004b030f3a3202222d002201,
            0x0249c000468000e21b09020c0a281044386204860080061a4822018904180420
          ],
        freelyPackedNat%[
            0x5643104,
            0x9007108202000009c3b800374014a2202005d004440a20ac10120141760c2043,
            0x02204444400243e30d200020114204004913010e0d00450a5006040010408200
          ],
        freelyPackedNat%[
            0x48f0003,
            0x92006402e1420802a4428a38004226060014e604402008083020218250240002,
            0x80200208000042832f10122000281042466004000002074a000c000000208a80
          ],
        freelyPackedNat%[
            0x10c0602,
            0x800060c220000423110008044210262211012d03c040628012040200800c0008,
            0x40018800008000200100002402a00000080000000000060a0804000000a00200
          ],
        freelyPackedNat%[
            0x200001,
            0x028000404008202000c082610002040401004000400000200000000000000040,
            0x0040040040800020000000000002002000000400400104000000002000400000
          ],
        freelyPackedNat%[
            0x800000000000000000000000000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]]⟩

/-- Chunk 2 of the table `candidate12OrthogonalFamily27BundledMultiplePackedV`. -/
private def candidate12OrthogonalFamily27BundledMultiplePackedVChunk2 : Signed :=
  ⟨[freelyPackedNat%[
        0x1000080,
        0x0200a001120520000000001040001000809070004091080400000a6002008004,
        0x00000100000020000000101410004000040004100040a6800100008811000100
      ],
        freelyPackedNat%[
            0x282,
            0x8200c091120d2020c10808025000500580957104c09109050c000ae286088104,
            0x80000940c00021010e001214130642841c0104924042a4a0118005891d800720
          ],
        freelyPackedNat%[
            0x1c0800a,
            0x0400200002082004020000140000208101900020600004000440000000008040,
            0x000000000000000600210000800020000082200000000a002000000000000000
          ],
        freelyPackedNat%[
            0x800000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]],
      [freelyPackedNat%[
          0x70020,
          0x20911402604002080482804801a4020800600241000ac24000b0001c08026211,
          0x12840282084008200150a10100008c2801200900982010020410200240242000
        ],
        freelyPackedNat%[
            0x3054,
            0x015000088000d0c028014020845081600e080a02180012008300200010040020,
            0x0e804400002810d00000e8026009000000104200008101170006081000004000
          ],
        freelyPackedNat%[
            0x38000000000000000080000001000000000000000000000000000000000010,
            0x00000000021000080000040004000000000000000080400a0000000000008000
          ],
        freelyPackedNat%[
            0x30000,
            0x00000000600000000000c0000000000000000001000000000000001800000000,
            0x00000000000000000000000000000c0000000800040140000001000400000000
          ],
        freelyPackedNat%[
            0x4,
            0x0010000000000000000080000000002000000000000000000000000000000000,
            0x04000000000000000010040000000000000010000400000d0001000000000000
          ],
        freelyPackedNat%[
            0x38000000000000000000000000000000000001000000000000000000000000,
            0x0000000000000000000000000400000000001000000000020000000000008000
          ]]⟩

private def candidate12OrthogonalFamily27BundledMultiplePackedV : BitPlane.Vector :=
  ⟨candidate12OrthogonalFamily27BundledMultiplePackedVChunk0,
   candidate12OrthogonalFamily27BundledMultiplePackedVChunk1,
   candidate12OrthogonalFamily27BundledMultiplePackedVChunk2,
    ⟨[],
      [freelyPackedNat%[
          0xffcfffb,
          0xffc7ffff9fffffffdfff3fffffffffdffffffffeffffffff7fffffe7ffffbfef,
          0xfbffffffffffffffffef7bfffbfff3ffffffe7fffb7fbff0fffefffbffff3fff
        ]]⟩⟩

private def candidate12OrthogonalFamily27BundledMultiplePackedN : Words :=
  [freelyPackedNat%[
      0xfc3ffc0,
      0x7007f8709f1eff41df0f3c7bfe83f831b80f87dc839cfe47b81fd1df3fd1b71f,
      0xfd1ee1fe8ef9df41e78ffd0ffcf033fce1fe9fab9b7c7830d3d1bbfbe70fd3d5
    ],
    freelyPackedNat%[
        0x77f03ff,
        0x8ffa7f8f7dff07fe2ff0fffc0ffc3fffc7f7f83fff631ffec7e3ffb8c3ff68f1,
        0x3ffd1e3dfd062fff5871fffff70fccfbfff5f87476fbffefbc3f46c7dffafc3b
      ],
    freelyPackedNat%[
        0x56e5517,
        0x2aa95ddaca4aa56b54446ed695292d5aea9a2295d535b49595495ab556a552d4,
        0xa9a5ab6b2a55456acaab56aaaeaaa62a2aacb2b52bd4b2a56aa5aa955156955a
      ],
    freelyPackedNat%[
        0x1f09de2,
        0x3ccfe1ec126dc1f05787b09f293e099d0cebc37867b8699ae6447c01d2d9936d,
        0xf437c2d3356411cc84e91dccc8373ab253373b26cc66e4c98f39c3266d64da6c
      ],
    freelyPackedNat%[
        0x3a944a9,
        0x659f54a5d4dbac52ed5255b2e59a9caaa2595676526abb34d517153345945926,
        0x556eae8b962f439af24dca5a526958efc898f1612a2a55bb16949751132846dd
      ],
    freelyPackedNat%[
        0xf24345d,
        0x6c40b41cb33963f43c3ecf8a5d05845621c74950ccfb27b60b1b026f847d7079,
        0xf40d76c6fae68fb8598fc131caef081b587510a782e46c585da20508dbea221e
      ],
    freelyPackedNat%[
        0x818f047,
        0x13c3fc8cece6e84dcd10fbfe3273c3f19837c8ce3e9a810b38cb10b84fed980a,
        0x0efef782841a6ff8882abaffcdeb3502c60797c4f2665c17ac4fc9ffe8ecce10
      ],
    freelyPackedNat%[
        0x5d2556b,
        0xa568a6d957544aeea65bad5315552a84ad5d926b572c3a53ad73bb1268a9edc3,
        0xa946bb0bd95372aceac32da56e4d96530b59bd0abcc97695c574d15171b07898
      ],
    freelyPackedNat%[
        0x65899cc,
        0x464cb06ee6997cb6c9723598661a4ce8f1996b73982f3c5c0e63d3c470c1f60c,
        0x0e87c3f3619c7ccf0cf3b13e708de81c139e460f408f8719f988dea27ec07ce0
      ],
    freelyPackedNat%[
        0xa4d40a1,
        0x22de62d54faa2d167528ab315c369a7a14bc298bb7983bb01afc97eda07a024f,
        0x604fb80bdeb17d240dfc119add50a84fa940550dbf21129bf77b0092fd5f0980
      ],
    freelyPackedNat%[
        0x980c3de,
        0x9e0066b3a098ebc80df76373738239f7cc446fe4701837cfc6019ffbde08064f,
        0xdf30801bbf8e841c0bff8e81c0c3a83fe73facf000611197fcf7ff4e00c00b80
      ],
    freelyPackedNat%[
        0x21262ee,
        0xdb6ebb2a48cc4def7644b2225bd4d28516a64df7a7afc41014811beddf73fbf0,
        0x9048c413df2ef9d7f50050256261002faa5faefdbfcffaea0a84209082608100
      ],
    freelyPackedNat%[
        0x9cdde20,
        0x4920666658442bdef3336eee8842318d35a22befefe7f3cfca7f680401080640,
        0xb0c8440bbf9ffbf3fcffcf9cdddf57e018c0020000211186098c20b182208880
      ],
    freelyPackedNat%[
        0xfff3ddf,
        0xb8df9991a7231000000022620842378d33a66fff9ffffffff9fef7fbfef7f9bf,
        0x4f373be40080003004004083c0c3006019c006000061178e0b8c20b382e08b80
      ],
    freelyPackedNat%[
        0xfffffff,
        0xf7ffffffffffffffffffdd9df7bdc872c8599000000000000000000000000000,
        0x000000000080003004004087c0c3006019c006000061178e0b8c20b382e08b80
      ],
    freelyPackedNat%[
        0x212a111,
        0x2a91222a4854a210844491512429128512a22208284804101280841220840240,
        0x9048440820d10224010010256261a8304d605302403005040108002100400100
      ],
    freelyPackedNat%[
        0x420c220,
        0x4320444c1098c421088822620842230823044410301008202301080401080400,
        0x2080801040e00438060060c18082004011800400004006080200000200800200
      ],
    freelyPackedNat%[
        0xc00000000000000000000000000040004000000400000000400000000000000,
        0x0000000000000000000000060000000000000000000000000000000000000000
      ]]

private def candidate12OrthogonalFamily27BundledMultiplePackedE : ℕ :=
  freelyPackedNat%[
      0x3197198,
      0xb7d8b3372c6e7318c66659b996359bc69bd3330c3c2c06181bc0c60b10c60320,
      0x5864620c3078831e03803873f171d4382ef02b8120388bc705c61059c17045c0
    ]

private def candidate12OrthogonalFamily27BundledMultiplePackedS : List Bool :=
  [false, false, true, false, true, true, true, false, false, true, true, false, true,
    true, true]

/-- Chunk 0 of the table `candidate12OrthogonalFamily27BundledMultiplePackedOffset`. -/
private def candidate12OrthogonalFamily27BundledMultiplePackedOffsetChunk0 (r : Fin 1596) : ℕ :=
  if r.val < 199 then
        (if r.val < 99 then
          (if r.val < 49 then
            (if r.val < 24 then
              (#[0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 6, 10, 10, 10, 12, 12, 12,
                      13, 14] :
                    Array (ℕ)).getD
                r.val 0
            else
              (#[14, 14, 16, 16, 17, 17, 18, 18, 19, 19, 20, 24, 24, 24, 26, 26, 26, 26,
                      27, 27, 27, 27, 27, 28, 28] :
                    Array (ℕ)).getD
                (r.val - 24) 0)
          else
            (if r.val < 74 then
              (#[28, 28, 29, 30, 30, 34, 34, 34, 34, 34, 35, 38, 38, 38, 38, 38, 38, 40,
                      40, 41, 41, 42, 43, 44, 44] :
                    Array (ℕ)).getD
                (r.val - 49) 0
            else
              (#[44, 44, 46, 46, 46, 47, 48, 48, 48, 48, 48, 48, 49, 52, 52, 52, 53, 54,
                      58, 58, 58, 60, 60, 60, 61] :
                    Array (ℕ)).getD
                (r.val - 74) 0))
        else
          (if r.val < 149 then
            (if r.val < 124 then
              (#[62, 62, 62, 62, 62, 63, 63, 64, 68, 69, 69, 70, 75, 75, 75, 77, 77, 77,
                      77, 78, 78, 78, 78, 79, 81] :
                    Array (ℕ)).getD
                (r.val - 99) 0
            else
              (#[81, 81, 81, 82, 83, 83, 87, 88, 88, 88, 88, 88, 89, 89, 89, 89, 89, 89,
                      90, 91, 92, 92, 93, 95, 96] :
                    Array (ℕ)).getD
                (r.val - 124) 0)
          else
            (if r.val < 174 then
              (#[96, 96, 96, 98, 98, 98, 99, 100, 100, 100, 100, 100, 100, 100, 101, 101,
                      101, 102, 103, 107, 107, 109, 111, 111, 111] :
                    Array (ℕ)).getD
                (r.val - 149) 0
            else
              (#[112, 113, 113, 113, 113, 113, 114, 114, 115, 115, 116, 116, 121, 125,
                      125, 125, 127, 127, 127, 127, 128, 128, 128, 128, 128] :
                    Array (ℕ)).getD
                (r.val - 174) 0)))
      else
        (if r.val < 299 then
          (if r.val < 249 then
            (if r.val < 224 then
              (#[129, 129, 129, 129, 130, 131, 131, 135, 135, 135, 135, 135, 135, 135,
                      135, 135, 135, 135, 135, 136, 136, 137, 137, 137, 137] :
                    Array (ℕ)).getD
                (r.val - 199) 0
            else
              (#[138, 138, 138, 140, 142, 142, 142, 146, 146, 146, 146, 146, 146, 146,
                      146, 147, 147, 147, 147, 148, 152, 152, 152, 154, 154] :
                    Array (ℕ)).getD
                (r.val - 224) 0)
          else
            (if r.val < 274 then
              (#[154, 154, 154, 154, 154, 155, 155, 156, 156, 163, 163, 163, 163, 164,
                      168, 168, 168, 169, 169, 169, 169, 169, 169, 169, 169] :
                    Array (ℕ)).getD
                (r.val - 249) 0
            else
              (#[169, 170, 170, 170, 171, 171, 171, 171, 175, 175, 175, 175, 175, 175,
                      175, 175, 176, 176, 176, 176, 177, 177, 178, 178, 178] :
                    Array (ℕ)).getD
                (r.val - 274) 0))
        else
          (if r.val < 349 then
            (if r.val < 324 then
              (#[178, 179, 179, 179, 179, 180, 180, 180, 180, 180, 180, 180, 181, 181,
                      181, 181, 182, 182, 182, 182, 183, 187, 187, 187, 188] :
                    Array (ℕ)).getD
                (r.val - 299) 0
            else
              (#[188, 188, 188, 189, 189, 189, 189, 189, 190, 190, 191, 191, 192, 192,
                      193, 198, 198, 198, 199, 199, 199, 199, 199, 199, 199] :
                    Array (ℕ)).getD
                (r.val - 324) 0)
          else
            (if r.val < 374 then
              (#[199, 199, 200, 200, 200, 200, 200, 200, 200, 203, 203, 203, 203, 203,
                      203, 203, 203, 203, 203, 203, 203, 204, 204, 205, 205] :
                    Array (ℕ)).getD
                (r.val - 349) 0
            else
              (#[205, 206, 207, 207, 207, 207, 209, 209, 209, 209, 209, 209, 209, 209,
                      209, 209, 209, 210, 210, 210, 210, 211, 216, 216, 216] :
                    Array (ℕ)).getD
                (r.val - 374) 0)))

/-- Chunk 1 of the table `candidate12OrthogonalFamily27BundledMultiplePackedOffset`. -/
private def candidate12OrthogonalFamily27BundledMultiplePackedOffsetChunk1 (r : Fin 1596) : ℕ :=
  if r.val < 598 then
        (if r.val < 498 then
          (if r.val < 448 then
            (if r.val < 423 then
              (#[217, 217, 217, 217, 217, 217, 217, 217, 217, 218, 218, 219, 219, 219,
                      219, 220, 223, 223, 223, 224, 224, 224, 224, 224] :
                    Array (ℕ)).getD
                (r.val - 399) 0
            else
              (#[224, 224, 224, 224, 225, 225, 225, 225, 225, 226, 226, 229, 229, 229,
                      229, 229, 229, 229, 229, 229, 229, 229, 229, 230, 230] :
                    Array (ℕ)).getD
                (r.val - 423) 0)
          else
            (if r.val < 473 then
              (#[231, 231, 231, 231, 232, 232, 232, 232, 233, 233, 233, 235, 235, 235,
                      235, 235, 235, 235, 235, 236, 236, 236, 236, 237, 240] :
                    Array (ℕ)).getD
                (r.val - 448) 0
            else
              (#[240, 240, 241, 241, 241, 241, 241, 241, 241, 241, 241, 242, 242, 244,
                      244, 244, 244, 245, 248, 248, 248, 249, 249, 249, 249] :
                    Array (ℕ)).getD
                (r.val - 473) 0))
        else
          (if r.val < 548 then
            (if r.val < 523 then
              (#[249, 249, 249, 249, 249, 250, 250, 250, 251, 251, 251, 251, 254, 254,
                      254, 254, 254, 254, 256, 256, 256, 256, 256, 256, 257] :
                    Array (ℕ)).getD
                (r.val - 498) 0
            else
              (#[257, 258, 258, 258, 258, 259, 259, 259, 259, 260, 260, 260, 260, 260,
                      260, 260, 260, 260, 260, 261, 263, 263, 263, 263, 264] :
                    Array (ℕ)).getD
                (r.val - 523) 0)
          else
            (if r.val < 573 then
              (#[267, 267, 267, 268, 268, 268, 268, 268, 268, 268, 268, 268, 269, 269,
                      270, 271, 272, 272, 273, 276, 276, 276, 277, 277, 277] :
                    Array (ℕ)).getD
                (r.val - 548) 0
            else
              (#[277, 277, 277, 277, 277, 277, 278, 278, 278, 278, 278, 278, 278, 281,
                      281, 281, 281, 281, 281, 281, 281, 281, 281, 281, 281] :
                    Array (ℕ)).getD
                (r.val - 573) 0)))
      else
        (if r.val < 698 then
          (if r.val < 648 then
            (if r.val < 623 then
              (#[282, 282, 283, 283, 283, 283, 284, 284, 284, 284, 286, 286, 286, 286,
                      286, 286, 286, 286, 286, 286, 286, 287, 287, 287, 287] :
                    Array (ℕ)).getD
                (r.val - 598) 0
            else
              (#[288, 291, 291, 293, 294, 294, 294, 294, 294, 294, 294, 294, 294, 295,
                      295, 296, 296, 296, 296, 297, 300, 300, 300, 301, 301] :
                    Array (ℕ)).getD
                (r.val - 623) 0)
          else
            (if r.val < 673 then
              (#[301, 301, 301, 301, 301, 301, 301, 302, 302, 302, 302, 302, 302, 302,
                      305, 305, 305, 305, 305, 305, 305, 305, 305, 305, 305] :
                    Array (ℕ)).getD
                (r.val - 648) 0
            else
              (#[305, 306, 306, 307, 307, 307, 307, 308, 308, 308, 308, 309, 309, 309,
                      309, 309, 309, 309, 309, 309, 309, 309, 310, 310, 310] :
                    Array (ℕ)).getD
                (r.val - 673) 0))
        else
          (if r.val < 748 then
            (if r.val < 723 then
              (#[310, 315, 318, 318, 318, 319, 319, 319, 319, 319, 319, 319, 320, 320,
                      321, 321, 322, 322, 322, 322, 323, 326, 326, 326, 327] :
                    Array (ℕ)).getD
                (r.val - 698) 0
            else
              (#[327, 327, 327, 327, 327, 327, 327, 327, 328, 328, 328, 328, 329, 329,
                      329, 332, 332, 332, 332, 332, 332, 332, 332, 332, 332] :
                    Array (ℕ)).getD
                (r.val - 723) 0)
          else
            (if r.val < 773 then
              (#[332, 332, 333, 333, 334, 334, 334, 334, 335, 335, 335, 335, 336, 336,
                      336, 336, 336, 336, 336, 336, 336, 336, 336, 337, 337] :
                    Array (ℕ)).getD
                (r.val - 748) 0
            else
              (#[337, 337, 338, 341, 341, 341, 343, 343, 343, 343, 343, 343, 343, 343,
                      343, 344, 344, 345, 345, 345, 345, 346, 351, 351, 351] :
                    Array (ℕ)).getD
                (r.val - 773) 0)))

/-- Chunk 2 of the table `candidate12OrthogonalFamily27BundledMultiplePackedOffset`. -/
private def candidate12OrthogonalFamily27BundledMultiplePackedOffsetChunk2 (r : Fin 1596) : ℕ :=
  if r.val < 997 then
        (if r.val < 897 then
          (if r.val < 847 then
            (if r.val < 822 then
              (#[352, 352, 352, 352, 352, 353, 353, 353, 353, 354, 354, 354, 354, 354,
                      354, 354, 357, 357, 357, 357, 357, 357, 357, 357] :
                    Array (ℕ)).getD
                (r.val - 798) 0
            else
              (#[357, 357, 357, 357, 357, 357, 357, 357, 357, 358, 358, 358, 358, 358,
                      359, 359, 359, 359, 360, 360, 360, 360, 360, 360, 360] :
                    Array (ℕ)).getD
                (r.val - 822) 0)
          else
            (if r.val < 872 then
              (#[360, 360, 360, 360, 360, 363, 363, 363, 364, 364, 364, 364, 364, 364,
                      364, 364, 364, 364, 364, 364, 364, 364, 364, 364, 367] :
                    Array (ℕ)).getD
                (r.val - 847) 0
            else
              (#[367, 367, 368, 368, 368, 368, 368, 368, 368, 368, 368, 368, 368, 368,
                      368, 368, 368, 368, 371, 371, 371, 371, 371, 371, 371] :
                    Array (ℕ)).getD
                (r.val - 872) 0))
        else
          (if r.val < 947 then
            (if r.val < 922 then
              (#[371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371,
                      371, 372, 372, 372, 374, 374, 374, 374, 374, 374, 374] :
                    Array (ℕ)).getD
                (r.val - 897) 0
            else
              (#[374, 374, 374, 374, 374, 379, 382, 382, 382, 383, 383, 383, 383, 383,
                      383, 383, 383, 383, 383, 383, 385, 385, 385, 385, 385] :
                    Array (ℕ)).getD
                (r.val - 922) 0)
          else
            (if r.val < 972 then
              (#[388, 388, 388, 389, 389, 389, 389, 389, 389, 389, 389, 389, 389, 389,
                      389, 390, 395, 395, 395, 398, 398, 398, 398, 398, 398] :
                    Array (ℕ)).getD
                (r.val - 947) 0
            else
              (#[398, 398, 398, 398, 398, 398, 398, 398, 398, 398, 398, 398, 398, 398,
                      398, 398, 399, 399, 399, 399, 399, 399, 399, 399, 399] :
                    Array (ℕ)).getD
                (r.val - 972) 0)))
      else
        (if r.val < 1097 then
          (if r.val < 1047 then
            (if r.val < 1022 then
              (#[399, 399, 399, 399, 399, 399, 399, 402, 402, 402, 404, 404, 404, 404,
                      404, 404, 404, 404, 404, 404, 404, 404, 404, 404, 404] :
                    Array (ℕ)).getD
                (r.val - 997) 0
            else
              (#[404, 407, 407, 407, 408, 408, 408, 408, 408, 408, 408, 408, 408, 409,
                      409, 409, 409, 409, 409, 409, 412, 412, 412, 412, 412] :
                    Array (ℕ)).getD
                (r.val - 1022) 0)
          else
            (if r.val < 1072 then
              (#[412, 412, 412, 412, 412, 412, 412, 412, 412, 412, 412, 412, 412, 412,
                      412, 412, 412, 414, 414, 414, 414, 415, 415, 415, 415] :
                    Array (ℕ)).getD
                (r.val - 1047) 0
            else
              (#[415, 415, 415, 415, 415, 415, 415, 415, 418, 418, 418, 419, 419, 419,
                      419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419] :
                    Array (ℕ)).getD
                (r.val - 1072) 0))
        else
          (if r.val < 1147 then
            (if r.val < 1122 then
              (#[419, 423, 426, 426, 426, 427, 427, 427, 427, 427, 427, 427, 427, 427,
                      427, 427, 427, 427, 427, 427, 427, 430, 430, 430, 430] :
                    Array (ℕ)).getD
                (r.val - 1097) 0
            else
              (#[430, 430, 430, 430, 430, 430, 430, 430, 430, 430, 430, 430, 430, 430,
                      430, 430, 430, 432, 433, 433, 433, 433, 433, 433, 433] :
                    Array (ℕ)).getD
                (r.val - 1122) 0)
          else
            (if r.val < 1172 then
              (#[433, 433, 433, 433, 433, 433, 433, 433, 433, 436, 436, 436, 437, 437,
                      437, 437, 437, 437, 437, 437, 437, 437, 437, 437, 437] :
                    Array (ℕ)).getD
                (r.val - 1147) 0
            else
              (#[437, 437, 437, 440, 440, 440, 441, 441, 441, 441, 441, 441, 441, 441,
                      441, 441, 441, 441, 441, 441, 441, 441, 444, 444, 444] :
                    Array (ℕ)).getD
                (r.val - 1172) 0)))

/-- Chunk 3 of the table `candidate12OrthogonalFamily27BundledMultiplePackedOffset`. -/
private def candidate12OrthogonalFamily27BundledMultiplePackedOffsetChunk3 (r : Fin 1596) : ℕ :=
  if r.val < 1396 then
        (if r.val < 1296 then
          (if r.val < 1246 then
            (if r.val < 1221 then
              (#[444, 444, 444, 444, 444, 444, 444, 444, 444, 444, 444, 444, 444, 444,
                      444, 444, 444, 444, 444, 445, 445, 445, 445, 445] :
                    Array (ℕ)).getD
                (r.val - 1197) 0
            else
              (#[445, 445, 446, 446, 446, 446, 446, 446, 446, 446, 446, 449, 449, 449,
                      450, 450, 450, 450, 451, 451, 451, 451, 451, 451, 451] :
                    Array (ℕ)).getD
                (r.val - 1221) 0)
          else
            (if r.val < 1271 then
              (#[451, 451, 451, 451, 451, 454, 454, 454, 455, 455, 455, 455, 455, 455,
                      455, 455, 455, 456, 456, 456, 456, 456, 456, 456, 459] :
                    Array (ℕ)).getD
                (r.val - 1246) 0
            else
              (#[459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459,
                      459, 459, 459, 459, 459, 459, 459, 460, 460, 460, 460] :
                    Array (ℕ)).getD
                (r.val - 1271) 0))
        else
          (if r.val < 1346 then
            (if r.val < 1321 then
              (#[460, 460, 460, 460, 460, 460, 460, 460, 460, 460, 460, 460, 464, 464,
                      464, 465, 465, 465, 465, 465, 465, 465, 465, 465, 465] :
                    Array (ℕ)).getD
                (r.val - 1296) 0
            else
              (#[465, 465, 465, 465, 465, 469, 472, 472, 472, 473, 473, 473, 473, 473,
                      473, 473, 473, 473, 473, 473, 473, 473, 473, 474, 474] :
                    Array (ℕ)).getD
                (r.val - 1321) 0)
          else
            (if r.val < 1371 then
              (#[477, 477, 477, 477, 477, 477, 477, 477, 477, 477, 477, 477, 477, 477,
                      477, 477, 477, 477, 477, 477, 477, 479, 480, 480, 480] :
                    Array (ℕ)).getD
                (r.val - 1346) 0
            else
              (#[480, 480, 480, 480, 480, 480, 480, 480, 480, 480, 480, 480, 484, 487,
                      487, 487, 488, 488, 488, 488, 488, 488, 488, 488, 488] :
                    Array (ℕ)).getD
                (r.val - 1371) 0)))
      else
        (if r.val < 1496 then
          (if r.val < 1446 then
            (if r.val < 1421 then
              (#[488, 488, 488, 488, 488, 488, 488, 491, 491, 491, 492, 492, 492, 492,
                      492, 492, 492, 492, 492, 492, 492, 492, 492, 492, 492] :
                    Array (ℕ)).getD
                (r.val - 1396) 0
            else
              (#[492, 495, 495, 495, 495, 495, 495, 497, 497, 497, 497, 497, 497, 498,
                      498, 498, 498, 498, 498, 498, 498, 498, 498, 499, 499] :
                    Array (ℕ)).getD
                (r.val - 1421) 0)
          else
            (if r.val < 1471 then
              (#[499, 499, 499, 499, 499, 502, 502, 502, 502, 508, 508, 508, 508, 508,
                      511, 511, 511, 513, 513, 513, 513, 514, 514, 514, 514] :
                    Array (ℕ)).getD
                (r.val - 1446) 0
            else
              (#[514, 514, 514, 514, 515, 515, 515, 515, 518, 518, 518, 519, 519, 519,
                      519, 519, 519, 519, 519, 519, 519, 519, 519, 519, 519] :
                    Array (ℕ)).getD
                (r.val - 1471) 0))
        else
          (if r.val < 1546 then
            (if r.val < 1521 then
              (#[519, 519, 522, 522, 522, 522, 522, 522, 522, 522, 522, 522, 522, 522,
                      522, 522, 522, 522, 522, 522, 522, 522, 522, 522, 523] :
                    Array (ℕ)).getD
                (r.val - 1496) 0
            else
              (#[523, 523, 523, 524, 524, 524, 524, 524, 524, 524, 524, 524, 524, 524,
                      524, 528, 528, 530, 531, 531, 531, 531, 531, 531, 531] :
                    Array (ℕ)).getD
                (r.val - 1521) 0)
          else
            (if r.val < 1571 then
              (#[531, 531, 531, 531, 531, 531, 531, 531, 531, 534, 534, 534, 535, 535,
                      535, 535, 535, 535, 535, 535, 535, 535, 535, 535, 535] :
                    Array (ℕ)).getD
                (r.val - 1546) 0
            else
              (#[535, 536, 536, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539,
                      539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539] :
                    Array (ℕ)).getD
                (r.val - 1571) 0)))

private def candidate12OrthogonalFamily27BundledMultiplePackedOffset (r : Fin 1596) : ℕ :=
  (if r.val < 798 then
    (if r.val < 399 then candidate12OrthogonalFamily27BundledMultiplePackedOffsetChunk0 r else
      candidate12OrthogonalFamily27BundledMultiplePackedOffsetChunk1 r) else
    (if r.val < 1197 then candidate12OrthogonalFamily27BundledMultiplePackedOffsetChunk2 r else
      candidate12OrthogonalFamily27BundledMultiplePackedOffsetChunk3 r))

private def candidate12OrthogonalFamily27BundledMultiplePackedRow (r : Fin 1596) : Prop :=
  nineteenNaturalMultipleGuard r = true →
    rangeCheck 19 1596 (candidate12OrthogonalFamily27BundledTail.multipleCost r) r.val
        (candidate12OrthogonalFamily27BundledMultiplePackedOffset r)
        candidate12OrthogonalFamily27BundledMultiplePackedE
        candidate12OrthogonalFamily27BundledMultiplePackedN =
      true

private instance (r : Fin 1596) :
    Decidable (candidate12OrthogonalFamily27BundledMultiplePackedRow r) := by
  unfold candidate12OrthogonalFamily27BundledMultiplePackedRow; infer_instance

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow02 :
    ∀ t : Fin 64,
      ∀ h : 128 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨128 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow03 :
    ∀ t : Fin 64,
      ∀ h : 192 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨192 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow04 :
    ∀ t : Fin 64,
      ∀ h : 256 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨256 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow05 :
    ∀ t : Fin 64,
      ∀ h : 320 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨320 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow06 :
    ∀ t : Fin 64,
      ∀ h : 384 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨384 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow07 :
    ∀ t : Fin 64,
      ∀ h : 448 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨448 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow08 :
    ∀ t : Fin 64,
      ∀ h : 512 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨512 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow09 :
    ∀ t : Fin 64,
      ∀ h : 576 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨576 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow10 :
    ∀ t : Fin 64,
      ∀ h : 640 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨640 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow11 :
    ∀ t : Fin 64,
      ∀ h : 704 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨704 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow12 :
    ∀ t : Fin 64,
      ∀ h : 768 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨768 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow13 :
    ∀ t : Fin 64,
      ∀ h : 832 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨832 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow14 :
    ∀ t : Fin 64,
      ∀ h : 896 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨896 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow15 :
    ∀ t : Fin 64,
      ∀ h : 960 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨960 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow16 :
    ∀ t : Fin 64,
      ∀ h : 1024 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨1024 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow17 :
    ∀ t : Fin 64,
      ∀ h : 1088 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨1088 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow18 :
    ∀ t : Fin 64,
      ∀ h : 1152 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨1152 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow19 :
    ∀ t : Fin 64,
      ∀ h : 1216 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨1216 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow20 :
    ∀ t : Fin 64,
      ∀ h : 1280 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨1280 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow21 :
    ∀ t : Fin 64,
      ∀ h : 1344 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨1344 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow22 :
    ∀ t : Fin 64,
      ∀ h : 1408 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨1408 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow23 :
    ∀ t : Fin 64,
      ∀ h : 1472 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨1472 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedRow24 :
    ∀ t : Fin 64,
      ∀ h : 1536 + t.val < 1596,
        candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨1536 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily27BundledMultiplePackedCover (r : Fin 1596) :
    candidate12OrthogonalFamily27BundledMultiplePackedRow r :=
  by
  let b : Fin 25 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 25,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 1596,
          candidate12OrthogonalFamily27BundledMultiplePackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow00
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow01
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow02
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow03
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow04
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow05
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow06
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow07
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow08
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow09
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow10
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow11
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow12
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow13
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow14
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow15
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow16
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow17
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow18
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow19
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow20
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow21
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow22
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow23
    · exact candidate12OrthogonalFamily27BundledMultiplePackedRow24
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12OrthogonalFamily27BundledMultiplePacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalMultipleGuard ⟨n % 1596, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12OrthogonalFamily27BundledTail.multipleCost
          ⟨n % 1596, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12OrthogonalFamily27BundledMatrix.toQuadraticForm' (19 * n) := by
  exact
    represents_scaled_initial (C :=
      candidate12OrthogonalFamily27BundledMultiplePackedCoeff) (s := 19) (P := 1596)
      (by decide) candidate12OrthogonalFamily27BundledTail.multipleCost
      nineteenNaturalMultipleGuard
      candidate12OrthogonalFamily27BundledMultiplePackedOffset (v :=
      candidate12OrthogonalFamily27BundledMultiplePackedV) (target :=
      candidate12OrthogonalFamily27BundledMultiplePackedN) (edge :=
      candidate12OrthogonalFamily27BundledMultiplePackedE) (step :=
      candidate12OrthogonalFamily27BundledMultiplePackedS) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
      candidate12OrthogonalFamily27BundledMultiplePackedCover n hn hg hb

theorem candidate12OrthogonalFamily27Bundled_universal :
    Universal candidate12OrthogonalFamily27BundledMatrix.toQuadraticForm' :=
  candidate12OrthogonalFamily27BundledTail.universal_of_represented_initials
    candidate12OrthogonalFamily27BundledUnitPacked_initial
    candidate12OrthogonalFamily27BundledMultiplePacked_initial

theorem candidate12OrthogonalFamily27Bundled_universal_of_comp {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (_hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate12OrthogonalFamily27BundledMatrix.toQuadraticForm') :
    Universal Q := by
  apply universal_of_comp f
  rw [hf]
  exact candidate12OrthogonalFamily27Bundled_universal

end Freely290
