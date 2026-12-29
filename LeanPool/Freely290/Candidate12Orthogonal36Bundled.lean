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

/-! # Candidate 12 orthogonal 36 bundled

Finite checks and representation data for escalation candidate 12.
-/

@[expose] public section
namespace Freely290

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 36 bundled matrix. -/
def candidate12Orthogonal36BundledMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -3], ![0, 2, -1, -3], ![0, 0, 3, 2], ![0, 0, 0, 10]]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 36 bundled unit masks.
-/
def candidate12Orthogonal36BundledUnitMasks : List ShiftMaskRow :=
  [⟨0, 0xaeeeeee6eeeea6ee6eaee⟩, ⟨1, 0x400000080000480080000⟩, ⟨2, 0x400⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 36 bundled unit. -/
def candidate12Orthogonal36BundledUnit (r : Fin 84) : ℕ :=
  ShiftMaskRow.select candidate12Orthogonal36BundledUnitMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 36 bundled multiple masks.
-/
def candidate12Orthogonal36BundledMultipleMasks : List ShiftMaskRow :=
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
          0x60002800068002,
          0xe0000e0002c0006800062400a0002c00028000e000460002800068000e0200e4,
          0x002c00068000e0400e0002c00020000e0004e0002c00068000e0000e40024000,
          0x6800060000a0002c00060000e0000e0002c00068000a0200e0002c0006800060,
          0x000a0002c00068200e0000e0002c00068002e0200e0002400068000e2000e000,
          0x2c00068000e000060402800068000a0000e0002400068000e0000e0002c00028,
          0x200e0000e0402c00068002a0000e0002c00068000e2000e0002c00060200e000
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x888000002202044,
          0x04088080000022060400408808000002002044000a8880000022000440408808,
          0x0000022020440408808000002002044040880800000020004404088080000022,
          0x0204004088080402022020440008808400002202044440880800000220204004,
          0x0880800000220200400088080000002020440408808000002206044040880800,
          0x0002202044040a88800000020204444088080000022020440408808000202002,
          0x0040408c08000002200044040880800000220204404088080400022020040408
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x400000020,
          0x0000000080000000020000400008000000002000040000804000004200000000,
          0x08002000002000042000c0000008020000400000000200002000040000800200,
          0x0002000040400800000080200004000000000000420000400008400000002000,
          0x0424008000000002000040000800020000200004000080800000020000420008,
          0x0000000020000400008000200002000000000848000000200004000080000000,
          0x0600004000080000000020000400008002000002000040000800000000600006
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x80000000000,
          0x0000000000004000000800000020000024000000000000000000000000000000,
          0x0000000000000000000000000240000000000008000000000000000000000040,
          0x0000480000000000000000000000000080000000000000000000000000000480,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0200000000000000000000000000000000000000000000000040000200000000,
          0x0000000000000000000000000000000000000400000000000000000080000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x2000040000800,
          0x0004002000040000000000000200004000080000000020000400008000000002,
          0x0000400008000000002000040000800000000200004000080000000020000400,
          0x0080000000020000000008000000002000040000800000000200004000080000,
          0x000020000400008000000002000040000c000000002000040000000000000200,
          0x0000000800000000200004000080000040020000400008000000002000000040,
          0x8000000002000040000800000000200404000000000000020000400008000000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x800000000000000000000004000000000000000000000000,
          0x0000000000000000000200000000000000000000000000200000000000000000,
          0x0000000000000000400000000000000000000000000000000000000400000000,
          0x0000000000000000004000000000000000000000000000000000800000000000,
          0x0000000000000000000000000000000000000000000000000000000000040000,
          0x0000000000000000002000000000000000000080000000000000000000000000
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x4000004000000000000000000000000000020000004000,
          0x0000000000000000000000000000000000000000000000000000000000008000,
          0x0000000000000000000000000400000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000200,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨8,
      freelyPackedNat%[
          0x4000000000000000000000000000000000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨9, 0x400000000000000000000000000000000000⟩,
    ⟨10,
      freelyPackedNat%[
          0x40000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨14, 0x400000000000000000000000000000000000000000⟩,
    ⟨16,
      freelyPackedNat%[
          0x40000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 36 bundled multiple. -/
def candidate12Orthogonal36BundledMultiple (r : Fin 1596) : ℕ :=
  ShiftMaskRow.select candidate12Orthogonal36BundledMultipleMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 36 bundled tail. -/
def candidate12Orthogonal36BundledTail :
    NineteenMultipleNaturalTailCertificate candidate12Orthogonal36BundledMatrix
    where
  coefficient := 141
  change := ![![1, 0, 0, 24], ![0, 1, 0, 8], ![0, 0, 1, -1], ![0, 0, 0, 19]]
  change_checked := by decide +kernel
  unitRows := candidate12Orthogonal36BundledUnit
  multipleRows := candidate12Orthogonal36BundledMultiple
  unit_checked :=
    nineteenMaskUnitBlock 141 candidate12Orthogonal36BundledUnitMasks (by decide +kernel)
      (by decide +kernel)
  multiple_checked :=
    nineteenMaskMultipleBlock 141 candidate12Orthogonal36BundledMultipleMasks
      (by decide +kernel) (by decide +kernel)

open BitPlane

private def candidate12Orthogonal36BundledUnitPackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -3, -1, -3, 2⟩

private def candidate12Orthogonal36BundledUnitPackedV : BitPlane.Vector :=
  ⟨⟨[0x2205007dbfc9c4e020102bbeedeebf6f113d6404815184840801006000000920827120,
        0x6de898ac83595d9c0abd854f3714021bf221ad90077fcba0ca6676dbb1865220195a5a52,
        0x18c03fae12aadb8f5f05ee5883e928b8815196e075437665800d800ba9328540edc12962,
        0x1fa59a0e81c0130a5f90eedc1dfcef5c02a43f8ed6c312e94a73648bd30214a9219c5614,
        0x68288dc070045e502842e7a0c03dedc0ff00bb70a565e2cdafd4d12041608709d2007560,
        0x77062000efeba000e3351000fdc21000f8f5000072ac1d4040800404c1e20fa8fbff8000,
        0x56dbebbdaf7bbbfb3e1c600000000000],
      [0x10000000200000000000000000000a400000000000000000000000000000000000,
        0x1040100000000000000000000000000000400000000002000000000000000600000000,
        0x1000000000000000000000000000000008000008000002000000000000001200000008,
        0x100000000000200000000000000000000a400000000000100000000000000400000000,
        0x8000000000000000001000000000000]⟩,
    ⟨[0x5d3cba9000000005ca8c85900000000000000008d56e46a30ae6e94458191f60c20a898,
        0x4938198106800584888c0000024400c0008140009448068202a4884448111940c20a818,
        0x4534330103400c05420c050022c06b002920c0405544400108064140581111604002010,
        0xd082300010008014880000022c4220040264000906400030224010008100000c200008,
        0x514000141400201c88080002010000060240000102b420100c0a00408000a004000880,
        0x1141440108444040001905600000000, 0x88000002000000000000000000000000],
      [0x7a2c344601000000a35733a6000001000000000172a90b95cd51916bba7e6e09f3df5766,
        0x182820028a00140000100582b9900100d12180d110090180ca40804922484400024b5402,
        0x222820020280070282023682601011416060000a22080b048a418028a86e2e00a2984222,
        0x622810002302c20420030024e0d28102c865837860200201800011081072080030040044,
        0x422c104003814500021221006912800030408080528009000550012b92086009e1415700,
        0x800000088000000804000000000000001000000000002008500004088620a0000000000,
        0x20200010400000000000000000000000]⟩,
    ⟨[0x100000000000000000000000000000000000000000000000000000000000000,
        0x20000000000000000000000, 0x20000000000000000000000],
      [0x5b5df2dfc26cbe5b07df6b04d13e5c69daf5b69abb64a61b7992daed9c7bfbb6df6d86de,
        0x66979dec66b7e3ed6beff26d877bfeb23c96dbae2fffcbb9a17e7cb6fdb73b9cfdb6cb7c,
        0x2920020128035084b02000f22e80a20445204040442908c404a5210023c0044200021000,
        0x100044001000080000000000380000000008000000200004100100000008804100402000,
        0x8000000000000000000000000000000008000000000000000000400000000100000000]⟩,
    ⟨[], [0x100100000000000400000001000000000100001000020000000000000000000001]⟩⟩

private def candidate12Orthogonal36BundledUnitPackedN : Words :=
  [0xffffffff00000000ffffffffffffffff00000000000000000000000000000000,
    0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x2aaaaaaa55555555aaaaaaaa55555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
    0x4ccccccc66666666cccccccc99999999cccccccc33333333333333333333333333333333,
    0x25a5a5a52d2d2d2d5a5a5a5a4b4b4b4ba5a5a5a596969696969696969696969696969696,
    0x4936c936b649b6496c936c936d926d92c936c936db24db24db24db24db24db24db24db24,
    0x24925b6d92db6d24da4925b6db4924b65b6da492496db692496db692496db692496db692,
    0x36db6db6249249b66c9249246d9249246db6c924924924db6db6db24924924db6db6db24,
    0x38e38e3838e38e3870e38e3871e38e3871c70e38e38e38e38e38e3c71c71c71c71c71c38,
    0x40fc0fc0c0fc0fc080fc0fc081fc0fc081f80fc003f03f03f03f03f81f81f81f81f81fc0,
    0xfff00000fff00000fff00001fff00001fff00003ffc003ffc003ffe001ffe001ffe000,
    0x7f000000ff000000ff000000fe000000fe000000fc000003fffffc000001fffffe000000,
    0x3fffffffffffe000000000000, 0xfffffffc000000000000000000000000]

private def candidate12Orthogonal36BundledUnitPackedE : ℕ :=
  0x3fffffff7fffffff7fffffff7fffffff7fffffff7fffffffffffffffffffffffffffffff

private def candidate12Orthogonal36BundledUnitPackedS : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate12Orthogonal36BundledUnitPackedOffset (r : Fin 84) : ℕ :=
  (if r.val < 42 then
    (if r.val < 21 then
      (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 128, 128, 128, 128, 128, 128, 128, 128,
              160] :
            Array (ℕ)).getD
        r.val 0
    else
      (#[160, 160, 160, 160, 160, 160, 160, 160, 160, 160, 160, 192, 192, 192, 224, 224,
              224, 224, 224, 224, 224] :
            Array (ℕ)).getD
        (r.val - 21) 0)
  else
    (if r.val < 63 then
      (#[224, 224, 224, 224, 224, 224, 224, 224, 224, 224, 224, 224, 224, 224, 256, 256,
              256, 256, 256, 256, 256] :
            Array (ℕ)).getD
        (r.val - 42) 0
    else
      (#[256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256,
              256, 256, 256, 256, 287] :
            Array (ℕ)).getD
        (r.val - 63) 0))

private def candidate12Orthogonal36BundledUnitPackedRow (r : Fin 84) : Prop :=
  nineteenNaturalUnitGuard r = true →
    rangeCheck 1 84 (candidate12Orthogonal36BundledTail.unitCost r) r.val
        (candidate12Orthogonal36BundledUnitPackedOffset r)
        candidate12Orthogonal36BundledUnitPackedE
        candidate12Orthogonal36BundledUnitPackedN =
      true

private instance (r : Fin 84) :
    Decidable (candidate12Orthogonal36BundledUnitPackedRow r) := by
  unfold candidate12Orthogonal36BundledUnitPackedRow; infer_instance

private theorem candidate12Orthogonal36BundledUnitPackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 84, candidate12Orthogonal36BundledUnitPackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledUnitPackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 84,
        candidate12Orthogonal36BundledUnitPackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledUnitPackedCover (r : Fin 84) :
    candidate12Orthogonal36BundledUnitPackedRow r :=
  by
  let b : Fin 2 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 2,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 84,
          candidate12Orthogonal36BundledUnitPackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12Orthogonal36BundledUnitPackedRow00
    · exact candidate12Orthogonal36BundledUnitPackedRow01
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12Orthogonal36BundledUnitPacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalUnitGuard ⟨n % 84, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12Orthogonal36BundledTail.unitCost ⟨n % 84, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12Orthogonal36BundledMatrix.toQuadraticForm' (1 * n) := by
  exact
    represents_scaled_initial (C := candidate12Orthogonal36BundledUnitPackedCoeff) (s :=
      1) (P := 84) (by decide) candidate12Orthogonal36BundledTail.unitCost
      nineteenNaturalUnitGuard candidate12Orthogonal36BundledUnitPackedOffset (v :=
      candidate12Orthogonal36BundledUnitPackedV) (target :=
      candidate12Orthogonal36BundledUnitPackedN) (edge :=
      candidate12Orthogonal36BundledUnitPackedE) (step :=
      candidate12Orthogonal36BundledUnitPackedS) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) candidate12Orthogonal36BundledUnitPackedCover n hn
      hg hb

open BitPlane

private def candidate12Orthogonal36BundledMultiplePackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -3, -1, -3, 2⟩

private def candidate12Orthogonal36BundledMultiplePackedV : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[
      0x331869c69584f399ea0420a1b870e8f9ac51ed51e78c20420,
      0x50b4e2bf173dd7da1170607a7496250b403a04ffffee6a06d980d864294500a0
    ],
        freelyPackedNat%[
            0x41c9f5420414e8812e23143d9bcf715c0f20b108657720ed1,
            0x2cb7a3218d09d3561621832d9c5c4c1486eae291f04750d96697b972a6e01144
          ],
        freelyPackedNat%[
            0x6b10d81eb6e2e151e363202bbd729a3950d1b4cbf683f38f1,
            0x08098f8b94c8893ed154cc58bdd3518f685488ac758b6888a772b1379ab3787e
          ],
        freelyPackedNat%[
            0x4593e53726306999844cb0892af55b16f273b584143223395,
            0x612169cb1469d3d802eecf38f814b0b04cd4439dd176fe908edf4a52d3fe98b8
          ],
        freelyPackedNat%[
            0xda33756bf201c1cc737bd3bfe60ac8da7371dcdd9f4dca531,
            0x142aa14b3e5d1b7e1f5fb04449949052ca9cd75850382f5f30044052dbf8d100
          ],
        freelyPackedNat%[
            0x7e59413099143a000418640c809a210b21d46ccf9d9798e44,
            0xfd3e04b427a5972820e4284208d410a8c0ad55867f7efc1effefbb25e0c01000
          ],
        freelyPackedNat%[
            0xc55350845c83a808d42a451c2a0e2c9172d7eddd73aefdab5,
            0xe9b06f7f159ed957df1b76bdb613c9053123006527006c900022000080c03000
          ],
        freelyPackedNat%[
            0xbffbfcaf3b463bf5cf67d7b0f7655aadce250103660944420,
            0x049c420025d01ca8400400820d101400020190da3f80a9082001000080810000
          ],
        freelyPackedNat%[
            0x1000030c000000000030000010000000002800000000,
            0x003f800007041f00000001000008e04004422082b000d0000000000000000000
          ],
        0x2fbc00000000000000000000000005d000000000000000000000000],
      [freelyPackedNat%[
          0x2000000000000800000000000000000022000000000a,
          0x0040000000002000000000000020020000000000000000000000048000000600
        ],
        freelyPackedNat%[
            0x20000000000008000000000000000000200000000008,
            0x0040100000002000000000000000000000000000000000000000000800000200
          ],
        freelyPackedNat%[
            0x4020000000400000000400000000000080000000000000,
            0x0200100040002000000000000000000000000000000000000000008000000000
          ],
        freelyPackedNat%[
            0x80000008000000000000000000000000000008,
            0x0040000040002000000000000000020000000000000000000000048800000400
          ],
        freelyPackedNat%[
            0x20000000000008000400000000000000220000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ],
        0x40100000002000000000000020000000000000000000000000000000000000,
        freelyPackedNat%[
            0x80002000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ],
        0x2000000000000000000000000000000000000000000000000000]⟩,
    ⟨[freelyPackedNat%[
        0xe446843140290473113a095e0382000820885108087107150,
        0x82001000e8000001a080c8120040882080891a00000741e1001f80085c003000
      ],
        freelyPackedNat%[
            0x35aed46140a0044950b621042b88010820883918089105409,
            0x02220000e00c028c0484462200728220c098182200c000214111748a09407210
          ],
        freelyPackedNat%[
            0x800c585100a10602d0bc201a0308015820806008087010010,
            0x824a0000a00e02850444ee0040200a2040918a0244c74040c00fa4021d442200
          ],
        freelyPackedNat%[
            0x60c04a4b48a1044340840942080a019800807b3848701001b,
            0x00a21000ac8e02698080800040b00002001996a04dc400410111040840441280
          ],
        freelyPackedNat%[
            0xd54426080c28025000322118089a00c000800228689004040,
            0x10200080ac022061a040a0000084802080100280098041410000440804403400
          ],
        freelyPackedNat%[
            0xc1a6da50800804228088004408000118000000100c3101440,
            0x10000080888c028020c008004064002a00018880008001a04000000040401000
          ],
        freelyPackedNat%[
            0x100642708421064890902842009080800008120844000210a,
            0x02421000440b0200004020000014002000000022480101800004000040000000
          ],
        freelyPackedNat%[
            0x220040880002000008000000804000080020004000040,
            0x00200000000020c00000000000000200000000220c0000004006000000002000
          ],
        0x40420000000000000000000000000a0400100000000000000000000],
      [freelyPackedNat%[
          0x20100002316080008418081c4251e065b4780440000e08a4,
          0x2d000f4910000002481b01c1be0160d03b0660000010be1e00e00851a21b8945
        ],
        freelyPackedNat%[
            0x10100030008800c0094018045320713328080820420280,
            0x4401c667110050005b0201051a09308110604004920014023c00096180ba8121
          ],
        freelyPackedNat%[
            0xa0101000004b0042a01d2a1502176005d3204460204482a4,
            0x0014c64d1150d0020200018c12096050134621483200381232200925a0a88040
          ],
        freelyPackedNat%[
            0x4224671040441402050607a054b400445030c20004,
            0x2c11a41e01101002101000c002000045232661009030080c00a0007080990160
          ],
        freelyPackedNat%[
            0x10004201248840040800080607004052184c0830008000,
            0x6410216201204500080a01c4180060903b0401540200aa1208a0015000030800
          ],
        freelyPackedNat%[
            0x21000800240a800204010a004200e02900400429100c0024,
            0x0504a1580330141218100041ae0140900e020050100020100020000000810000
          ],
        freelyPackedNat%[
            0x8000100304028002000400010002c2301038000020020080,
            0x0401080000605500002000800000044002400001220028000020000000810000
          ],
        freelyPackedNat%[
            0x841202c000000000018004400000200000800000000,
            0x0005000000609400000000000900040000200009820034100000000000000000
          ],
        freelyPackedNat%[
            0x1000000000,
            0x0000000000600000000000000000000000000054800000000000000000000000
          ],
        0x1000000000000000000000000000000000000000000000000000000]⟩,
    ⟨[freelyPackedNat%[
        0x8001ae849124f000030014a1130150b00000c261250304052,
        0x000420112631a150803044581004b408048220510c0c000000872a0400010000
      ],
        freelyPackedNat%[
            0x200000400040000000080000000000000080000000,
            0x0210000000020004420000040000000000040000400000000000000000000000
          ],
        freelyPackedNat%[
            0x8000000000000000000000000000000102000000,
            0x0008000000000000024000000000000000010000008000000000000000000000
          ]],
      [freelyPackedNat%[
          0x236c41080081005d9095021ac4602809788f2180820410528,
          0xc080822a190416823104820125920a051038cc2c92031412462094633044c230
        ],
        freelyPackedNat%[
            0x4106904100020a802800084000142244c0400400008004,
            0x10600a0208c844020000012001804000030004882040001c0030004000840400
          ],
        freelyPackedNat%[
            0x20000000c0280000000840040010410400000060800,
            0x10010000000000800000000200200000000040000001040c0820000000000000
          ],
        freelyPackedNat%[
            0x84080000000800000010020000000060000,
            0x00000002000000000000800000000000100000000000ea000800008008000000
          ],
        freelyPackedNat%[
            0x4680000000000000000000000000000000,
            0x00400000000000000000800100200000000000000000ea100010008000000000
          ],
        freelyPackedNat%[
            0x200000000000000010020000000000000,
            0x0000000000000000000000020000000000000000000010100020000000000000
          ]]⟩,
    ⟨[],
      [freelyPackedNat%[
          0xfffbfff7ffffff7b17fffffff3ffffffefb1fbffffff9feff,
          0xef3ffffdffffffffffff7ffcfe5fffffeffffffffffe01e3f7cfff7ff7fffbff
        ]]⟩⟩

private def candidate12Orthogonal36BundledMultiplePackedN : Words :=
  [freelyPackedNat%[
      0xe6638439633f0cf7f17b9fdfcba71e0e6b81d5cc0873978f4,
      0xbfc01f4bf8000003e89f4fd0bfe1f8f4af8ffa00001601e30ecfaadbf61bfd55
    ],
    freelyPackedNat%[
        0xd9fc7bff9ffcff9fef8f7e783cdee3fd9f7e6fb3ffee7e78f,
        0x56fffcf637ffffff9f66be3f4fbfff8f577fc7ffffe9ffdeffb877a6edfe47bb
      ],
    freelyPackedNat%[
        0x94aad2add569aadd52124b6d51045ab6a22b7ed552493bb58,
        0x84954e755aaaaaa632c4269e7b6b5258922553aaaaaf55755492c4ca4d4cd1da
      ],
    freelyPackedNat%[
        0x1934e4f8fa4e33119d5b83b25a5073273bcdad1a648e3341d,
        0x27d987a6e3333336c6e87d14a26c9c1d23c25d33330a67999d1b16e38e78a56c
      ],
    freelyPackedNat%[
        0xaaea5252491a66c05532c6b6f535369c9d1562892a290153b,
        0x8d4b4d9ca969696fb325db72669bb5c46159336969472d4ac8f13257a1ca14dd
      ],
    freelyPackedNat%[
        0x79e1b1c65b39e14b3cca218e3cfc1e63974ce67b16ea903f1,
        0xe3f8d4e6e718e7136393332a7f998b3580b0f418e70d1cc54f40b505952a721e
      ],
    freelyPackedNat%[
        0x7e4743744fbe03b1d45e18207bc11ff90fdc204fee80fe72,
        0x38f837c7a707e0f199e7750eb1c78776380bce07e0c8fdc1ca7859e97ee3b490
      ],
    freelyPackedNat%[
        0x52a95962699149d2585544d49ace55555a977aa6a3bd553a2,
        0xcaad5d170daab5555d4d9a48db352a5932d297554a9356966c5a9e71a74d2718
      ],
    freelyPackedNat%[
        0x6531e18472e18d9361a18724e31077999b1672c8c331e9dbc,
        0xf4ce65e7f63339961e0e1d8f13d9cbe1c4e0d866731d9907f05ce07ec77007e0
      ],
    freelyPackedNat%[
        0x136f535c3654a45ec5dbbd29a1e421575e3283d9a188b5a60,
        0xfb9ac7f8229694bfa04bc08de91559de02ddb0d2d69f4b70207dff80473ee800
      ],
    freelyPackedNat%[
        0xe97ccf046d306fa2c5fc0d3c5c04ff215dc003f79809fa060,
        0xff46380026718c7fffb0018ff6f2c04006bc4f31ce613910607bffff38002000
      ],
    freelyPackedNat%[
        0x942eee5fca9a45bf7e22482d5dff48481ddafd292240bbbbf,
        0x04ab420004a52957bfbbdef20504926004dd6fa56b7e5267bfa5000040413000
      ],
    freelyPackedNat%[
        0x6a8221045a8a2ffd3bddbac30004c8c95ff7fed499b600060,
        0x04a6c200226c9b3ffffffe7df2f349dffd43206cd900c91060230000c0c11000
      ],
    freelyPackedNat%[
        0xfffd9cfba5451000000008030004c9c95ffffffc7ffffff9f,
        0xfb5e3dffd9e38700000000000010c040044320e3c700391060270000c0c13000
      ],
    freelyPackedNat%[
        0xfffffffffffffffffffff7fcfffb3636a0000000000000000,
        0x003e000007e07f00000000000010c040044320e03f01f91060270000c0c13000
      ],
    freelyPackedNat%[
        0x955152a44aaaaa4244224512a20449494225012aa24944420,
        0x04ab420022b555a840442082050492600661b0b55580ad984002000080802000
      ],
    freelyPackedNat%[
        0x263001030c000800008030000818000080000c40000040,
        0x00338000033999c0000001000818e400000200c6660130000004000000000000
      ],
    freelyPackedNat%[
        0x3000000000,
        0x003c0000043e1e000000000000000000000000f87801c0000000000000000000
      ],
    0x3fe0000000000000000000000000ff800000000000000000000000,
    0x7c00000000000000000000000000000000000000000000000000000]

private def candidate12Orthogonal36BundledMultiplePackedE : ℕ :=
  freelyPackedNat%[
      0x4aa9b9d22d5d752162112689d10264e4a1168095f324a2230,
      0x025fe10013fffff4202210c1068e7b300331d87fffc0fecc3013800060609800
    ]

private def candidate12Orthogonal36BundledMultiplePackedS : List Bool :=
  [false, false, true, false, true, true, true, false, false, true, true, false, true,
    true, true]

/-- Chunk 0 of the table `candidate12Orthogonal36BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal36BundledMultiplePackedOffsetChunk0 (r : Fin 1596) : ℕ :=
  if r.val < 199 then
        (if r.val < 99 then
          (if r.val < 49 then
            (if r.val < 24 then
              (#[0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 6, 7, 7, 7, 8, 8, 8, 9,
                      10] :
                    Array (ℕ)).getD
                r.val 0
            else
              (#[10, 10, 11, 11, 14, 14, 15, 15, 17, 17, 18, 19, 19, 19, 20, 20, 20, 20,
                      21, 21, 21, 21, 21, 24, 24] :
                    Array (ℕ)).getD
                (r.val - 24) 0)
          else
            (if r.val < 74 then
              (#[24, 24, 25, 26, 26, 27, 27, 27, 27, 27, 28, 29, 29, 29, 29, 29, 29, 32,
                      32, 33, 33, 34, 35, 36, 36] :
                    Array (ℕ)).getD
                (r.val - 49) 0
            else
              (#[36, 36, 37, 37, 37, 38, 39, 39, 39, 39, 39, 39, 40, 41, 41, 41, 42, 43,
                      44, 44, 44, 45, 45, 45, 46] :
                    Array (ℕ)).getD
                (r.val - 74) 0))
        else
          (if r.val < 149 then
            (if r.val < 124 then
              (#[47, 47, 47, 47, 47, 51, 51, 52, 54, 55, 55, 56, 57, 57, 57, 58, 58, 58,
                      58, 59, 59, 59, 59, 60, 63] :
                    Array (ℕ)).getD
                (r.val - 99) 0
            else
              (#[63, 63, 63, 64, 65, 65, 66, 69, 69, 69, 69, 69, 70, 70, 70, 70, 70, 70,
                      73, 81, 82, 82, 82, 82, 82] :
                    Array (ℕ)).getD
                (r.val - 124) 0)
          else
            (if r.val < 174 then
              (#[82, 82, 82, 83, 83, 83, 84, 85, 85, 85, 85, 85, 85, 85, 86, 86, 86, 86,
                      104, 104, 104, 104, 105, 105, 105] :
                    Array (ℕ)).getD
                (r.val - 149) 0
            else
              (#[106, 107, 107, 107, 107, 107, 110, 110, 114, 114, 114, 114, 114, 114,
                      114, 114, 115, 115, 115, 115, 116, 116, 116, 116, 116] :
                    Array (ℕ)).getD
                (r.val - 174) 0)))
      else
        (if r.val < 299 then
          (if r.val < 249 then
            (if r.val < 224 then
              (#[119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 120,
                      120, 120, 120, 120, 120, 123, 123, 124, 124, 124, 124] :
                    Array (ℕ)).getD
                (r.val - 199) 0
            else
              (#[124, 124, 124, 125, 126, 126, 126, 127, 128, 128, 128, 128, 128, 128,
                      128, 129, 129, 129, 129, 129, 129, 129, 129, 130, 130] :
                    Array (ℕ)).getD
                (r.val - 224) 0)
          else
            (if r.val < 274 then
              (#[130, 131, 132, 132, 132, 132, 132, 135, 135, 136, 136, 136, 136, 136,
                      139, 139, 139, 144, 144, 144, 144, 145, 145, 145, 145] :
                    Array (ℕ)).getD
                (r.val - 249) 0
            else
              (#[145, 149, 149, 149, 150, 150, 150, 150, 150, 150, 150, 150, 150, 150,
                      151, 151, 153, 153, 153, 153, 156, 156, 157, 157, 157] :
                    Array (ℕ)).getD
                (r.val - 274) 0))
        else
          (if r.val < 349 then
            (if r.val < 324 then
              (#[157, 157, 157, 157, 157, 158, 158, 158, 159, 160, 160, 160, 162, 162,
                      162, 162, 163, 163, 163, 163, 163, 163, 163, 163, 164] :
                    Array (ℕ)).getD
                (r.val - 299) 0
            else
              (#[164, 164, 165, 166, 166, 166, 166, 166, 169, 169, 170, 170, 170, 170,
                      170, 170, 170, 170, 171, 171, 171, 171, 172, 172, 172] :
                    Array (ℕ)).getD
                (r.val - 324) 0)
          else
            (if r.val < 374 then
              (#[172, 172, 174, 174, 174, 174, 174, 175, 175, 175, 176, 176, 176, 176,
                      176, 177, 177, 177, 177, 177, 177, 179, 179, 180, 180] :
                    Array (ℕ)).getD
                (r.val - 349) 0
            else
              (#[180, 180, 180, 180, 180, 180, 181, 181, 181, 183, 184, 184, 184, 184,
                      184, 184, 184, 185, 185, 185, 185, 186, 186, 186, 186] :
                    Array (ℕ)).getD
                (r.val - 374) 0)))

/-- Chunk 1 of the table `candidate12Orthogonal36BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal36BundledMultiplePackedOffsetChunk1 (r : Fin 1596) : ℕ :=
  if r.val < 598 then
        (if r.val < 498 then
          (if r.val < 448 then
            (if r.val < 423 then
              (#[187, 187, 187, 188, 189, 189, 189, 189, 189, 191, 191, 192, 192, 192,
                      192, 192, 192, 192, 192, 193, 193, 193, 193, 194] :
                    Array (ℕ)).getD
                (r.val - 399) 0
            else
              (#[194, 194, 194, 194, 196, 196, 196, 196, 219, 219, 219, 219, 219, 219,
                      219, 219, 219, 220, 220, 220, 220, 220, 220, 222, 222] :
                    Array (ℕ)).getD
                (r.val - 423) 0)
          else
            (if r.val < 473 then
              (#[223, 223, 223, 223, 224, 224, 224, 224, 225, 225, 226, 227, 228, 228,
                      228, 228, 228, 228, 228, 229, 229, 229, 229, 229, 229] :
                    Array (ℕ)).getD
                (r.val - 448) 0
            else
              (#[229, 229, 230, 230, 230, 231, 232, 232, 232, 232, 232, 234, 234, 235,
                      235, 235, 235, 235, 235, 235, 235, 236, 236, 236, 236] :
                    Array (ℕ)).getD
                (r.val - 473) 0))
        else
          (if r.val < 548 then
            (if r.val < 523 then
              (#[237, 237, 237, 237, 237, 246, 246, 246, 248, 248, 248, 248, 248, 248,
                      248, 248, 248, 248, 249, 249, 249, 249, 249, 249, 251] :
                    Array (ℕ)).getD
                (r.val - 498) 0
            else
              (#[251, 252, 252, 252, 252, 252, 252, 253, 253, 254, 254, 254, 255, 256,
                      256, 256, 256, 256, 256, 256, 257, 257, 257, 257, 257] :
                    Array (ℕ)).getD
                (r.val - 523) 0)
          else
            (if r.val < 573 then
              (#[257, 257, 257, 258, 258, 258, 259, 260, 260, 260, 260, 260, 263, 263,
                      264, 265, 265, 265, 265, 265, 265, 265, 265, 265, 265] :
                    Array (ℕ)).getD
                (r.val - 548) 0
            else
              (#[265, 265, 265, 265, 265, 265, 267, 267, 267, 267, 267, 268, 268, 268,
                      268, 268, 268, 268, 268, 269, 269, 269, 269, 269, 269] :
                    Array (ℕ)).getD
                (r.val - 573) 0)))
      else
        (if r.val < 698 then
          (if r.val < 648 then
            (if r.val < 623 then
              (#[271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 272,
                      272, 272, 272, 272, 272, 272, 272, 272, 272, 272, 272] :
                    Array (ℕ)).getD
                (r.val - 598) 0
            else
              (#[272, 272, 272, 272, 272, 272, 272, 273, 273, 273, 273, 273, 275, 277,
                      277, 277, 277, 277, 277, 277, 277, 277, 277, 277, 277] :
                    Array (ℕ)).getD
                (r.val - 623) 0)
          else
            (if r.val < 673 then
              (#[277, 277, 278, 278, 278, 278, 278, 280, 280, 280, 280, 280, 280, 280,
                      280, 280, 280, 280, 280, 280, 281, 281, 281, 281, 281] :
                    Array (ℕ)).getD
                (r.val - 648) 0
            else
              (#[281, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283,
                      284, 284, 284, 284, 284, 284, 284, 284, 287, 287, 287] :
                    Array (ℕ)).getD
                (r.val - 673) 0))
        else
          (if r.val < 748 then
            (if r.val < 723 then
              (#[287, 287, 287, 287, 287, 287, 287, 287, 288, 294, 294, 294, 294, 294,
                      296, 296, 296, 296, 296, 296, 296, 296, 296, 296, 296] :
                    Array (ℕ)).getD
                (r.val - 698) 0
            else
              (#[296, 296, 296, 296, 296, 296, 296, 296, 298, 298, 298, 298, 298, 298,
                      298, 298, 298, 298, 298, 298, 298, 299, 299, 299, 299] :
                    Array (ℕ)).getD
                (r.val - 723) 0)
          else
            (if r.val < 773 then
              (#[299, 299, 301, 301, 301, 301, 301, 302, 302, 302, 303, 303, 303, 303,
                      303, 304, 304, 304, 304, 304, 304, 304, 304, 304, 304] :
                    Array (ℕ)).getD
                (r.val - 748) 0
            else
              (#[304, 304, 304, 305, 305, 305, 306, 306, 306, 307, 307, 307, 307, 307,
                      307, 309, 309, 309, 309, 309, 309, 309, 309, 309, 309] :
                    Array (ℕ)).getD
                (r.val - 773) 0)))

/-- Chunk 2 of the table `candidate12Orthogonal36BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal36BundledMultiplePackedOffsetChunk2 (r : Fin 1596) : ℕ :=
  if r.val < 997 then
        (if r.val < 897 then
          (if r.val < 847 then
            (if r.val < 822 then
              (#[309, 309, 309, 309, 309, 312, 312, 312, 312, 314, 314, 314, 314, 314,
                      314, 314, 314, 315, 315, 315, 315, 315, 316, 316] :
                    Array (ℕ)).getD
                (r.val - 798) 0
            else
              (#[316, 316, 316, 316, 318, 318, 318, 318, 318, 318, 318, 318, 318, 318,
                      318, 318, 318, 319, 319, 319, 319, 319, 319, 319, 319] :
                    Array (ℕ)).getD
                (r.val - 822) 0)
          else
            (if r.val < 872 then
              (#[319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 320, 320, 320,
                      320, 320, 321, 323, 323, 323, 323, 323, 323, 323, 323] :
                    Array (ℕ)).getD
                (r.val - 847) 0
            else
              (#[323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 325, 325, 325,
                      325, 325, 325, 325, 325, 325, 325, 325, 325, 325, 326] :
                    Array (ℕ)).getD
                (r.val - 872) 0))
        else
          (if r.val < 947 then
            (if r.val < 922 then
              (#[326, 326, 326, 326, 326, 328, 328, 328, 328, 328, 328, 328, 328, 328,
                      328, 328, 328, 328, 329, 329, 329, 329, 329, 329, 329] :
                    Array (ℕ)).getD
                (r.val - 897) 0
            else
              (#[329, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 334, 334,
                      334, 334, 334, 334, 336, 336, 336, 336, 337, 337, 337] :
                    Array (ℕ)).getD
                (r.val - 922) 0)
          else
            (if r.val < 972 then
              (#[337, 337, 337, 337, 337, 337, 337, 337, 337, 337, 337, 337, 340, 340,
                      340, 340, 340, 340, 340, 340, 340, 340, 340, 340, 340] :
                    Array (ℕ)).getD
                (r.val - 947) 0
            else
              (#[341, 341, 341, 341, 341, 341, 343, 343, 343, 343, 343, 344, 344, 344,
                      344, 344, 344, 344, 344, 345, 345, 345, 345, 345, 345] :
                    Array (ℕ)).getD
                (r.val - 972) 0)))
      else
        (if r.val < 1097 then
          (if r.val < 1047 then
            (if r.val < 1022 then
              (#[345, 345, 345, 345, 345, 345, 345, 346, 346, 346, 347, 347, 347, 348,
                      348, 348, 348, 348, 348, 350, 350, 350, 350, 350, 350] :
                    Array (ℕ)).getD
                (r.val - 997) 0
            else
              (#[350, 350, 350, 350, 350, 350, 350, 350, 350, 351, 351, 351, 352, 354,
                      354, 354, 354, 354, 358, 358, 358, 358, 358, 358, 358] :
                    Array (ℕ)).getD
                (r.val - 1022) 0)
          else
            (if r.val < 1072 then
              (#[358, 359, 359, 359, 359, 359, 359, 361, 361, 361, 361, 361, 361, 361,
                      361, 361, 361, 361, 361, 361, 362, 362, 362, 362, 362] :
                    Array (ℕ)).getD
                (r.val - 1047) 0
            else
              (#[362, 362, 362, 362, 362, 362, 362, 362, 362, 362, 362, 362, 362, 362,
                      363, 363, 363, 363, 363, 363, 365, 365, 368, 368, 368] :
                    Array (ℕ)).getD
                (r.val - 1072) 0))
        else
          (if r.val < 1147 then
            (if r.val < 1122 then
              (#[368, 368, 368, 368, 368, 368, 368, 368, 368, 369, 369, 369, 369, 369,
                      371, 371, 371, 371, 371, 371, 371, 371, 371, 371, 371] :
                    Array (ℕ)).getD
                (r.val - 1097) 0
            else
              (#[371, 371, 372, 372, 372, 372, 372, 372, 374, 374, 374, 374, 374, 374,
                      374, 374, 374, 374, 374, 374, 374, 375, 375, 375, 375] :
                    Array (ℕ)).getD
                (r.val - 1122) 0)
          else
            (if r.val < 1172 then
              (#[375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375, 375,
                      375, 376, 376, 376, 376, 376, 376, 378, 378, 378, 378] :
                    Array (ℕ)).getD
                (r.val - 1147) 0
            else
              (#[379, 379, 379, 380, 380, 380, 381, 381, 381, 381, 381, 381, 381, 381,
                      381, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383] :
                    Array (ℕ)).getD
                (r.val - 1172) 0)))

/-- Chunk 3 of the table `candidate12Orthogonal36BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal36BundledMultiplePackedOffsetChunk3 (r : Fin 1596) : ℕ :=
  if r.val < 1396 then
        (if r.val < 1296 then
          (if r.val < 1246 then
            (if r.val < 1221 then
              (#[383, 383, 384, 385, 385, 388, 388, 388, 388, 390, 390, 390, 390, 390,
                      390, 390, 390, 391, 391, 391, 391, 391, 392, 392] :
                    Array (ℕ)).getD
                (r.val - 1197) 0
            else
              (#[392, 392, 392, 392, 392, 392, 392, 392, 392, 392, 392, 392, 392, 392,
                      392, 392, 392, 393, 393, 393, 393, 393, 393, 395, 395] :
                    Array (ℕ)).getD
                (r.val - 1221) 0)
          else
            (if r.val < 1271 then
              (#[395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395,
                      395, 395, 396, 398, 398, 398, 398, 398, 398, 398, 398] :
                    Array (ℕ)).getD
                (r.val - 1246) 0
            else
              (#[398, 398, 398, 398, 398, 398, 398, 398, 398, 398, 398, 400, 400, 400,
                      400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 404] :
                    Array (ℕ)).getD
                (r.val - 1271) 0))
        else
          (if r.val < 1346 then
            (if r.val < 1321 then
              (#[404, 404, 404, 404, 404, 404, 404, 404, 404, 404, 404, 404, 404, 404,
                      404, 404, 404, 404, 404, 404, 404, 404, 404, 404, 406] :
                    Array (ℕ)).getD
                (r.val - 1296) 0
            else
              (#[406, 410, 410, 410, 410, 410, 410, 410, 410, 410, 410, 410, 410, 410,
                      410, 410, 410, 410, 412, 412, 412, 412, 412, 412, 412] :
                    Array (ℕ)).getD
                (r.val - 1321) 0)
          else
            (if r.val < 1371 then
              (#[412, 412, 412, 412, 412, 412, 412, 412, 412, 412, 412, 412, 414, 414,
                      414, 414, 414, 414, 414, 414, 414, 414, 414, 414, 414] :
                    Array (ℕ)).getD
                (r.val - 1346) 0
            else
              (#[414, 414, 414, 414, 414, 414, 414, 414, 417, 417, 417, 417, 417, 417,
                      417, 417, 417, 417, 417, 417, 417, 417, 417, 417, 417] :
                    Array (ℕ)).getD
                (r.val - 1371) 0)))
      else
        (if r.val < 1496 then
          (if r.val < 1446 then
            (if r.val < 1421 then
              (#[419, 419, 419, 419, 419, 419, 419, 420, 420, 420, 421, 421, 421, 421,
                      421, 421, 421, 421, 421, 423, 423, 423, 423, 423, 423] :
                    Array (ℕ)).getD
                (r.val - 1396) 0
            else
              (#[423, 423, 423, 423, 423, 423, 423, 423, 423, 424, 424, 424, 424, 426,
                      426, 426, 426, 426, 430, 430, 430, 430, 430, 430, 430] :
                    Array (ℕ)).getD
                (r.val - 1421) 0)
          else
            (if r.val < 1471 then
              (#[430, 430, 430, 430, 430, 430, 430, 430, 430, 430, 430, 430, 430, 430,
                      431, 431, 431, 435, 435, 435, 435, 435, 435, 435, 435] :
                    Array (ℕ)).getD
                (r.val - 1446) 0
            else
              (#[435, 438, 438, 438, 438, 438, 438, 438, 438, 438, 438, 438, 438, 438,
                      438, 438, 439, 439, 439, 439, 441, 441, 441, 441, 441] :
                    Array (ℕ)).getD
                (r.val - 1471) 0))
        else
          (if r.val < 1546 then
            (if r.val < 1521 then
              (#[441, 441, 441, 441, 441, 441, 441, 441, 441, 441, 441, 441, 441, 441,
                      443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443] :
                    Array (ℕ)).getD
                (r.val - 1496) 0
            else
              (#[443, 443, 445, 445, 445, 445, 445, 445, 445, 445, 445, 445, 445, 445,
                      445, 445, 445, 445, 445, 445, 445, 445, 445, 445, 445] :
                    Array (ℕ)).getD
                (r.val - 1521) 0)
          else
            (if r.val < 1571 then
              (#[445, 445, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447,
                      447, 447, 447, 447, 447, 447, 447, 449, 449, 449, 449] :
                    Array (ℕ)).getD
                (r.val - 1546) 0
            else
              (#[449, 449, 449, 449, 449, 449, 449, 449, 449, 450, 450, 450, 450, 450,
                      450, 452, 452, 452, 452, 452, 452, 452, 452, 452, 452] :
                    Array (ℕ)).getD
                (r.val - 1571) 0)))

private def candidate12Orthogonal36BundledMultiplePackedOffset (r : Fin 1596) : ℕ :=
  (if r.val < 798 then
    (if r.val < 399 then candidate12Orthogonal36BundledMultiplePackedOffsetChunk0 r else
      candidate12Orthogonal36BundledMultiplePackedOffsetChunk1 r) else
    (if r.val < 1197 then candidate12Orthogonal36BundledMultiplePackedOffsetChunk2 r else
      candidate12Orthogonal36BundledMultiplePackedOffsetChunk3 r))

private def candidate12Orthogonal36BundledMultiplePackedRow (r : Fin 1596) : Prop :=
  nineteenNaturalMultipleGuard r = true →
    rangeCheck 19 1596 (candidate12Orthogonal36BundledTail.multipleCost r) r.val
        (candidate12Orthogonal36BundledMultiplePackedOffset r)
        candidate12Orthogonal36BundledMultiplePackedE
        candidate12Orthogonal36BundledMultiplePackedN =
      true

private instance (r : Fin 1596) :
    Decidable (candidate12Orthogonal36BundledMultiplePackedRow r) := by
  unfold candidate12Orthogonal36BundledMultiplePackedRow; infer_instance

private theorem candidate12Orthogonal36BundledMultiplePackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow02 :
    ∀ t : Fin 64,
      ∀ h : 128 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨128 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow03 :
    ∀ t : Fin 64,
      ∀ h : 192 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨192 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow04 :
    ∀ t : Fin 64,
      ∀ h : 256 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨256 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow05 :
    ∀ t : Fin 64,
      ∀ h : 320 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨320 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow06 :
    ∀ t : Fin 64,
      ∀ h : 384 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨384 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow07 :
    ∀ t : Fin 64,
      ∀ h : 448 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨448 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow08 :
    ∀ t : Fin 64,
      ∀ h : 512 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨512 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow09 :
    ∀ t : Fin 64,
      ∀ h : 576 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨576 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow10 :
    ∀ t : Fin 64,
      ∀ h : 640 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨640 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow11 :
    ∀ t : Fin 64,
      ∀ h : 704 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨704 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow12 :
    ∀ t : Fin 64,
      ∀ h : 768 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨768 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow13 :
    ∀ t : Fin 64,
      ∀ h : 832 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨832 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow14 :
    ∀ t : Fin 64,
      ∀ h : 896 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨896 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow15 :
    ∀ t : Fin 64,
      ∀ h : 960 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨960 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow16 :
    ∀ t : Fin 64,
      ∀ h : 1024 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨1024 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow17 :
    ∀ t : Fin 64,
      ∀ h : 1088 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨1088 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow18 :
    ∀ t : Fin 64,
      ∀ h : 1152 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨1152 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow19 :
    ∀ t : Fin 64,
      ∀ h : 1216 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨1216 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow20 :
    ∀ t : Fin 64,
      ∀ h : 1280 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨1280 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow21 :
    ∀ t : Fin 64,
      ∀ h : 1344 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨1344 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow22 :
    ∀ t : Fin 64,
      ∀ h : 1408 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨1408 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow23 :
    ∀ t : Fin 64,
      ∀ h : 1472 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨1472 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedRow24 :
    ∀ t : Fin 64,
      ∀ h : 1536 + t.val < 1596,
        candidate12Orthogonal36BundledMultiplePackedRow ⟨1536 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal36BundledMultiplePackedCover (r : Fin 1596) :
    candidate12Orthogonal36BundledMultiplePackedRow r :=
  by
  let b : Fin 25 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 25,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 1596,
          candidate12Orthogonal36BundledMultiplePackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12Orthogonal36BundledMultiplePackedRow00
    · exact candidate12Orthogonal36BundledMultiplePackedRow01
    · exact candidate12Orthogonal36BundledMultiplePackedRow02
    · exact candidate12Orthogonal36BundledMultiplePackedRow03
    · exact candidate12Orthogonal36BundledMultiplePackedRow04
    · exact candidate12Orthogonal36BundledMultiplePackedRow05
    · exact candidate12Orthogonal36BundledMultiplePackedRow06
    · exact candidate12Orthogonal36BundledMultiplePackedRow07
    · exact candidate12Orthogonal36BundledMultiplePackedRow08
    · exact candidate12Orthogonal36BundledMultiplePackedRow09
    · exact candidate12Orthogonal36BundledMultiplePackedRow10
    · exact candidate12Orthogonal36BundledMultiplePackedRow11
    · exact candidate12Orthogonal36BundledMultiplePackedRow12
    · exact candidate12Orthogonal36BundledMultiplePackedRow13
    · exact candidate12Orthogonal36BundledMultiplePackedRow14
    · exact candidate12Orthogonal36BundledMultiplePackedRow15
    · exact candidate12Orthogonal36BundledMultiplePackedRow16
    · exact candidate12Orthogonal36BundledMultiplePackedRow17
    · exact candidate12Orthogonal36BundledMultiplePackedRow18
    · exact candidate12Orthogonal36BundledMultiplePackedRow19
    · exact candidate12Orthogonal36BundledMultiplePackedRow20
    · exact candidate12Orthogonal36BundledMultiplePackedRow21
    · exact candidate12Orthogonal36BundledMultiplePackedRow22
    · exact candidate12Orthogonal36BundledMultiplePackedRow23
    · exact candidate12Orthogonal36BundledMultiplePackedRow24
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12Orthogonal36BundledMultiplePacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalMultipleGuard ⟨n % 1596, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12Orthogonal36BundledTail.multipleCost
          ⟨n % 1596, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12Orthogonal36BundledMatrix.toQuadraticForm' (19 * n) := by
  exact
    represents_scaled_initial (C := candidate12Orthogonal36BundledMultiplePackedCoeff)
      (s := 19) (P := 1596) (by decide) candidate12Orthogonal36BundledTail.multipleCost
      nineteenNaturalMultipleGuard candidate12Orthogonal36BundledMultiplePackedOffset
      (v := candidate12Orthogonal36BundledMultiplePackedV) (target :=
      candidate12Orthogonal36BundledMultiplePackedN) (edge :=
      candidate12Orthogonal36BundledMultiplePackedE) (step :=
      candidate12Orthogonal36BundledMultiplePackedS) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
      candidate12Orthogonal36BundledMultiplePackedCover n hn hg hb

theorem candidate12Orthogonal36Bundled_universal :
    Universal candidate12Orthogonal36BundledMatrix.toQuadraticForm' :=
  candidate12Orthogonal36BundledTail.universal_of_represented_initials
    candidate12Orthogonal36BundledUnitPacked_initial
    candidate12Orthogonal36BundledMultiplePacked_initial

theorem candidate12Orthogonal36Bundled_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate12Orthogonal36BundledMatrix.toQuadraticForm') :
    Universal Q := by
  apply universal_of_comp f
  rw [hf]
  exact candidate12Orthogonal36Bundled_universal

end Freely290
