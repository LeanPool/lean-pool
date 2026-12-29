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

/-! # Candidate 12 orthogonal 29 bundled

Finite checks and representation data for escalation candidate 12.
-/

@[expose] public section
namespace Freely290

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 29 bundled matrix. -/
def candidate12Orthogonal29BundledMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -3], ![0, 2, -1, -4], ![0, 0, 3, 1], ![0, 0, 0, 10]]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 29 bundled unit masks.
-/
def candidate12Orthogonal29BundledUnitMasks : List ShiftMaskRow :=
  [⟨0, 0xaeeeeee6eeeea6ee6eaee⟩, ⟨1, 0x400000080000080080400⟩, ⟨2, 0x400000000⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 29 bundled unit. -/
def candidate12Orthogonal29BundledUnit (r : Fin 84) : ℕ :=
  ShiftMaskRow.select candidate12Orthogonal29BundledUnitMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 29 bundled multiple masks.
-/
def candidate12Orthogonal29BundledMultipleMasks : List ShiftMaskRow :=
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
          0x60000c02008060,
          0x200c0600804020080602004060080c02008020200e060000802008460202c060,
          0x080422008060200c2600c0c02008020200c060080c02008060200c060080c220,
          0x080602004060080c02000060200c0604808020084602028060084c0200806020,
          0x04220080c02008060200c060080802008060202c060080c02008060200c26008,
          0x0c02000060200e060400c020080602008060084402008060200c020080c02000,
          0x020200c060080c020080602008060080c22008060200c0200c0c02008060200e
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x8a000040020800,
          0x440008a000040002800460008a2000000228004000088000440022800440008e,
          0x000040022800440008a2000400228004000088000040022800040008e0000440,
          0x02800440008a04000002a800440008a000440022800440008a00004400280044,
          0x0008a000000022800440008a000040020c00040008a000040022800440008a00,
          0x004002a800440008a000040022800040008a000040022800440008a00004002a,
          0x8004000088000040020800440008a000040022800460008a0000400228004400
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x800000000200004,
          0x0000000000800204004000880000000020004400008020000002000040000000,
          0x0000002000040040800000000200004000080200000020000400008000000002,
          0x0000400088000002402000040000800000000200004000080000000020000000,
          0x0084000004020020400008000000002000040000800000000204004020080000,
          0x0200200004000080000000020000400000000008002000000040840000200200,
          0x2440000802000000200004000080400000020000000008000000002002040000
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x80000002002,
          0x0000800000004000000000000000000000000004000000800000000000000800,
          0x0008000000000000000000000000000040040000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000400000000000000000,
          0x0000000000000000000000000000000000020000000000000000000000000000,
          0x0000000000000000008000000000000048000000000000000000000200000000,
          0x0000000400000000002000000000000400000000000000000000000000000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x2000040000,
          0x8000000002000040000804000000200000000080000000020000400008000000,
          0x0020000400000000000002000040000800000000200004000080000000020000,
          0x4000000000000020000400008000000002000040000800000000200004000480,
          0x0000000200004000080000000020000400008000000002000040000800000000,
          0x2000000000800000000200004000080000000020000400008000000002000040,
          0x0008000000002000040000800000000200004400400000000020000000008000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x4000000004000000000000000000000,
          0x0000000000008000000000000000000000000000000000000000000000000000,
          0x2000080000000000000000000000000000000000000000000000000002000000,
          0x0000000000000000000000000000000000004000000000000000000000000000,
          0x0000000000000000000000000000040000000000000000000000000000000000,
          0x0000000000000000000002000000000000000000080000000000000400000000
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x20000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000040000000000000000000040000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0800000000000000000000000000000020000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000040000000000000000,
          0x0000400000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨9, 0x400000000000000000000000000000000000000000000000000000⟩,
    ⟨14,
      freelyPackedNat%[
          0x4000000000000000000000000000000000000,
          0x0000040000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000400000000000000000000000000000000000000
        ]⟩,
    ⟨21,
      freelyPackedNat%[
          0x4000000000000000000000000000000000,
          5 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨35, 0x400000000000000000⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 29 bundled multiple. -/
def candidate12Orthogonal29BundledMultiple (r : Fin 1596) : ℕ :=
  ShiftMaskRow.select candidate12Orthogonal29BundledMultipleMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 29 bundled tail. -/
def candidate12Orthogonal29BundledTail :
    NineteenMultipleNaturalTailCertificate candidate12Orthogonal29BundledMatrix
    where
  coefficient := 129
  change := ![![1, 0, 0, 23], ![0, 1, 0, 14], ![0, 0, 1, 3], ![0, 0, 0, 19]]
  change_checked := by decide +kernel
  unitRows := candidate12Orthogonal29BundledUnit
  multipleRows := candidate12Orthogonal29BundledMultiple
  unit_checked :=
    nineteenMaskUnitBlock 129 candidate12Orthogonal29BundledUnitMasks (by decide +kernel)
      (by decide +kernel)
  multiple_checked :=
    nineteenMaskMultipleBlock 129 candidate12Orthogonal29BundledMultipleMasks
      (by decide +kernel) (by decide +kernel)

open BitPlane

private def candidate12Orthogonal29BundledUnitPackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -3, -1, -4, 1⟩

private def candidate12Orthogonal29BundledUnitPackedV : BitPlane.Vector :=
  ⟨⟨[0x881403b7f9388422012050520480084480e020102bf76f7dfbc44f5960827120,
        0x37a262b04b2bb390c0d6e4d5d892576272970abd814fb8a018dc886b64195a5a52,
        0x6300feba755b71fe5876fcd40cf026a6c5475f05ea581f4945c05465b82dc12962,
        0x7e9668781802614e835188a9d842a90dd7615f90eadcefe77ae0a90fe3a19c5614,
        0x20a23702008bca06a576bdfea7a02aa9dbd22842e7a001ef6e07c02edc12007560,
        0x5c188001fd74001bdc86502080e223afdff7e3351000ee1080063d40003bff8000,
        0x157bf1a45f5f1cd4400000000000000000000000000000000000],
      [0x40000000000000000000000000000000000000002900000000000,
        0x4100000000000000000000000100000008000000000000000000100000000001,
        0x4000000000000000000000000000100000000000000000000002000000000008,
        0x4000000000040000000200000100000000000000000000000002900000000000,
        0x80200000100000008000000000000000000000000000000]⟩,
    ⟨[0x174f2ea42000000e810b6b80b8313bf6282d5ca8c859000000000000000c20a898,
        0x124e06620d000b0c81014900a031129600054888c000012200600205000c20a818,
        0x114d0c8206801804810241001011311408055420c45011603580a4830104002010,
        0x34208c0220010020000400080202912282c14880400116211010099000c200008,
        0x14500028280040800010980a02103a600001c8808001008000180900004000880,
        0xa80024980200108102008000000000000000000000000000000,
        0x80200000000000000000000000000000000000000000000],
      [0x68b0d118000000117cf4943f47c6c409d7d2a35733a60000080000000033df5766,
        0x60a0800940028011446400524482400040d000100182cc800004486034024b5402,
        0x8a080085000e0412ca0802a42860001c3028202328200808208180002a2984222,
        0x8a0400040584091285080204344c009071020030024069408121960de30040044,
        0x8b041005028a00068e0802904ca00000250021221004894000410202021415700,
        0x20000001000000113020003540ce44081480804000000000000040000000000000,
        0x6041000000000000000000000000000000000000000000000]⟩,
    ⟨[0x0, 0x40000000000000000000000000000000000000000000,
        0x40000000000000000000000000000000000000000000],
      [0x6d77cb3c6d97cb7b5dfedf2fa5fb6db71a5907df6f0489f2e34ebd6da6df6d86df,
        0x1a5e77b0d6fc7dac9b91fdbde97596df36876beff26d3bdff59725b6ebbdb6cb7c,
        0x24800805006a1081a40300001204a0016924b02000f27405102148101000021000,
        0x40011002000100000048000200000001803000000000c000000002000000402000,
        0x20000000000000000000000000000000000000000000000000002000000000000]⟩,
    ⟨[], [0x402000000002000040000800000000000004000000080000000040000001]⟩⟩

private def candidate12Orthogonal29BundledUnitPackedN : Words :=
  [0x3ffffffe00000000000000000000000000000ffffffffffffffc0000000,
    0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
    0x33333330cccccccccccccccccccccccccccccccccccccccccccb33333333333333,
    0x16969695a5a5a5ba5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5969696956969696,
    0x24db24dac936c9336c936c936c936c936c936c936c936c936c924db24d9b24db24,
    0x12496db65b6da48925b6da4925b6da4925b6da4925b6da4925b6db6924896db692,
    0x5b6db6d8924936cdb6db6c924924936db6db6c9249246c9249236db2492db6db24,
    0x638e38e31c71c70e38e38f1c71c71c71c71c70e38e388f1c71c471c38e31c71c38,
    0x3f03f001f81f8103f03f01f81f81f81f81f80fc0fc00fe07e007e03f001f81fc0,
    0x3ffc0001ffe001fc003ffe001ffe001ffe000fff0000fff80007ffc0001ffe000,
    0x7c000003e00000000003fffffe000001ffffff000000f00000078000003e000000,
    0x3fffffffffffe0000000000000000000000000000000000,
    0x1ffffc0000000000000000000000000000000000000000000000]

private def candidate12Orthogonal29BundledUnitPackedE : ℕ :=
  0x3ffffffdffffffefffffffffffffffffffffffffffff7ffffffbffffffdfffffff

private def candidate12Orthogonal29BundledUnitPackedS : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate12Orthogonal29BundledUnitPackedOffset (r : Fin 84) : ℕ :=
  (if r.val < 42 then
    (if r.val < 21 then
      (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 30, 30, 30, 30, 30, 30, 30, 30, 59] :
            Array (ℕ)).getD
        r.val 0
    else
      (#[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 88, 88, 88, 205, 205, 205, 205, 205,
              205, 205] :
            Array (ℕ)).getD
        (r.val - 21) 0)
  else
    (if r.val < 63 then
      (#[205, 205, 205, 205, 205, 205, 205, 205, 205, 205, 205, 205, 205, 205, 234, 234,
              234, 234, 234, 234, 234] :
            Array (ℕ)).getD
        (r.val - 42) 0
    else
      (#[234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234, 234,
              234, 234, 234, 234, 263] :
            Array (ℕ)).getD
        (r.val - 63) 0))

private def candidate12Orthogonal29BundledUnitPackedRow (r : Fin 84) : Prop :=
  nineteenNaturalUnitGuard r = true →
    rangeCheck 1 84 (candidate12Orthogonal29BundledTail.unitCost r) r.val
        (candidate12Orthogonal29BundledUnitPackedOffset r)
        candidate12Orthogonal29BundledUnitPackedE
        candidate12Orthogonal29BundledUnitPackedN =
      true

private instance (r : Fin 84) :
    Decidable (candidate12Orthogonal29BundledUnitPackedRow r) := by
  unfold candidate12Orthogonal29BundledUnitPackedRow; infer_instance

private theorem candidate12Orthogonal29BundledUnitPackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 84, candidate12Orthogonal29BundledUnitPackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledUnitPackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 84,
        candidate12Orthogonal29BundledUnitPackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledUnitPackedCover (r : Fin 84) :
    candidate12Orthogonal29BundledUnitPackedRow r :=
  by
  let b : Fin 2 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 2,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 84,
          candidate12Orthogonal29BundledUnitPackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12Orthogonal29BundledUnitPackedRow00
    · exact candidate12Orthogonal29BundledUnitPackedRow01
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12Orthogonal29BundledUnitPacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalUnitGuard ⟨n % 84, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12Orthogonal29BundledTail.unitCost ⟨n % 84, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12Orthogonal29BundledMatrix.toQuadraticForm' (1 * n) := by
  exact
    represents_scaled_initial (C := candidate12Orthogonal29BundledUnitPackedCoeff) (s :=
      1) (P := 84) (by decide) candidate12Orthogonal29BundledTail.unitCost
      nineteenNaturalUnitGuard candidate12Orthogonal29BundledUnitPackedOffset (v :=
      candidate12Orthogonal29BundledUnitPackedV) (target :=
      candidate12Orthogonal29BundledUnitPackedN) (edge :=
      candidate12Orthogonal29BundledUnitPackedE) (step :=
      candidate12Orthogonal29BundledUnitPackedS) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) candidate12Orthogonal29BundledUnitPackedCover n hn
      hg hb

open BitPlane

private def candidate12Orthogonal29BundledMultiplePackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -3, -1, -4, 1⟩

/-- Chunk 0 of the table `candidate12Orthogonal29BundledMultiplePackedV`. -/
private def candidate12Orthogonal29BundledMultiplePackedVChunk0 : Signed :=
  ⟨[freelyPackedNat%[
      0x52f8dca7,
      0x20200060c39f9685cf6079eefce8cf36bcad90a129ff6e5e62c1345a70445174,
      0xa96d386d339e82ca691021b799c13b541100c12ac471a42861849101fb33a183
    ],
        freelyPackedNat%[
            0xb4aaca3,
            0xa8184120f162c9139ae0045c15bdf08329e3088d05ff804f09c8a3a1a89f7660,
            0x8b1c8a052a1c651dfd6191c8c9190254304aa84ae362b628a58ea91215b445a2
          ],
        freelyPackedNat%[
            0x3030a81a,
            0x177dd55e9fc0f916b2f07082f38ab3b38e829fb180582a0f344bd6619cccd2e5,
            0x170c79413dc8a30aa1ea4bcba4f2e21ecb28624a9c92abda29389dbb9b2ae0ac
          ],
        freelyPackedNat%[
            0x30a33947,
            0x0dc44df95ffcb8183430bc06ee0347d0ec05c68c11417cda1aeedad55e596008,
            0x034882380441abcfcf7f4c21b95fa902e0724b3a8c1778916a990983579d2a28
          ],
        freelyPackedNat%[
            0x5b108804,
            0x234d02b79395759ed30a62ed97035752c3e35ed8ae85baa8035f5b6516c216e9,
            0x782070010c08af978e0d8fee6040b400500f355e3504b570cef7777f1bffc440
          ],
        freelyPackedNat%[
            0x2f836941,
            0xb254137e91324ab11c940755735312e65ebfd58f2f72455d6b41654a2a408048,
            0x800420814c0b9f56c6d00fdfddafdb4cf747c700211a0650cdbb5e94a4080000
          ],
        freelyPackedNat%[
            0x6088edb2,
            0x8751e37612725ab0141004cdf5d15557dfeed755dab4df77639abebfd59d77b5,
            0x777b8bfcb3b57000d171fc00002020029e2f7f0aa6d839ac66c253c200040080
          ],
        freelyPackedNat%[
            0x3f7368d3,
            0xaa1782ba7d1fff87e5fc7caa8cbeec9d51110e1220c492221c5c4080820b2040,
            0x040050004e4284489000080a00009004fdd131781b08f604682b6fa004080000
          ],
        freelyPackedNat%[
            0x8003,
            0xadbb01c000000020000201100000002020000a57810100000055000000000000,
            0x08000000000340000000b000000000000a11b714fce75010e3de0ff800000100
          ],
        freelyPackedNat%[
            0x13,
            0xa3e47400000000000000000000000000000001a0000000001fa0000000000000,
            0x000000000000000001fa000000000004f4ef3a0020021010e7f5b00000000000
          ],
        freelyPackedNat%[
            0x2c,
            0x0000000000000000000000000000000000000000000000000000000000000000,
            0x00000000000000000000000000000006bff6cd2fdffdafea0000000000000000
          ]],
      [freelyPackedNat%[
          0x2000000000008000000000200800,
          0x0080040200000000000000000000008000000000000000000000000000001010
        ],
        freelyPackedNat%[
            0x40000000000000000000002000000000008000000000000802,
            0x0080000000000020000000000200000100000000000000001000000000000010
          ],
        freelyPackedNat%[
            0x40000,
            0x0000000000000000000000000000000000000000000000000000000000200802,
            0x008000020000002000000000000000a100000080000000001000000000000010
          ],
        freelyPackedNat%[
            0x4000000000000040000100000000000000002000000000008000000000000000,
            0x008000020000000000000000000000a000000080000000000000000000001000
          ],
        freelyPackedNat%[
            0x200,
            0x0000000000000040000100000000000000000000000000000000000000200800,
            0x0000000200000020000000000000000100000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x200,
            0x4000000000000000000100000000000000000000000000008000000000000800,
            0x0000040000000000000000000000000100000000000000000000000000000000
          ],
        0x20000000000000000000000000000000000000080000000001000000000000000,
        0x80000000000000000000000000, 0x80000000001000000000000000]⟩

/-- Chunk 1 of the table `candidate12Orthogonal29BundledMultiplePackedV`. -/
private def candidate12Orthogonal29BundledMultiplePackedVChunk1 : Signed :=
  ⟨[freelyPackedNat%[
        0x5c7780,
        0x00000000d28410013a0008c500400201ac01a000002220800000000020a40950,
        0x008410040048349008000010849c30100000000000000000000000004e000094
      ],
        freelyPackedNat%[
            0x4045281,
            0x4280400041e102491a4080801040008300012089107200001058400020068054,
            0x100414820808208069498410071000970011068c8000d01501200a4808000890
          ],
        freelyPackedNat%[
            0x41e2011,
            0x0601ca05d281124112020084110002002e01008800224000804841002102814c,
            0x10000402884000a101ccc4012204203642091454000248110d00404248ea0080
          ],
        freelyPackedNat%[
            0x4084790,
            0x1c014a01416300492a450080004102002c018009506a0008001041002100804c,
            0x10802480000834b149054000069020204001045c8000081015200a0904480a90
          ],
        freelyPackedNat%[
            0x84e5681,
            0x46038200d12010081a020204110002810005208800020800104800002116091a,
            0x10803082004010810988e01022000032421002c4000250151420484240001080
          ],
        freelyPackedNat%[
            0x541190,
            0x1292880511a00040000580414040028080000028514200081042810020028000,
            0x10841400004000206105e00002000006020114148200d00114004a4c00000000
          ],
        freelyPackedNat%[
            0x81e5410,
            0x1e418a01028010410a008200000000000000000000082080804a000020220000,
            0x00000080000010000104c40002000001020110d0000218000900404200080080
          ],
        freelyPackedNat%[
            0x200,
            0x4c4102048040000800050000000000000000200044000000000a800000000802,
            0x1000000008002000008040000000200340080664020250051020080400000000
          ],
        freelyPackedNat%[
            0x10,
            0x0c12880000000000000000000000000000000008000000000000000000000000,
            0x0000000000000000000500000000000042180078000200100400400000000000
          ],
        freelyPackedNat%[
            0x5000000000000000000000000000000000000000000000000000000000000000,
            0x0000000000000000000000000000000240091250000040051800000000000000
          ],
        0x100000080000000000000000000000000],
      [freelyPackedNat%[
          0x72a00840,
          0x000000000c188d008518701a88bc6d28518040000084143520001acfd4480680,
          0xe119813860b3ca0e100001ec086108480000000000000000000000001111e540
        ],
        freelyPackedNat%[
            0x53200822,
            0xa10825a00c08811080b8610806b48c00518052540885807700843c0d02405020,
            0x2811821166a5020686220882180148483cc2a802796c2668a09481209001c542
          ],
        freelyPackedNat%[
            0x32210860,
            0x2008307a2810042441b07420ae0c491450ca0452a0811363690008c9ce482680,
            0xc449013150328a4894120940402189409cc0210341492588604ca4200105c140
          ],
        freelyPackedNat%[
            0x1a00844,
            0x000805fa2810a892c08020380c127c3c500a5a428a0503150a8124a8d6492401,
            0x884102391313cb48021201cc0822c100bda20003211c23c86244a19080108500
          ],
        freelyPackedNat%[
            0x2800002,
            0xa00c00380010cc100490653a2818011850505e42808495220ea41e26c0416021,
            0x852a020874a4420a921210201820c040bda060006dd527a88008241010002100
          ],
        freelyPackedNat%[
            0x13a00824,
            0xa020042a2c184080000000080e08a00410000e14808115402f213a2442484600,
            0xe05301014400004890101000006004008900c00215710620c01c24a000000000
          ],
        freelyPackedNat%[
            0x1020002c,
            0x200404d22408a410403804082600116040480c0000040220008000508a000000,
            0x0c0000004201404880220000002000001d80a0013d14240a8240b49000000100
          ],
        freelyPackedNat%[
            0x6080000c,
            0x8100002008000030008020000082000040100e40208000000181000000000000,
            0x010040000401000000100000000000008804890339d404202214a01000040000
          ],
        freelyPackedNat%[
            0x28,
            0x0004010000000000000000000000000000000e54000000000400000000000000,
            0x000000000000000000200000000000003c628803780122286280850000000000
          ],
        freelyPackedNat%[
            0x8000000000000000000000000000000000000000000000000000000000000,
            0x000000000000000000000000000000002824810361100100800a000000000000
          ],
        0x1006000000000000000000000000000]⟩

/-- Chunk 2 of the table `candidate12Orthogonal29BundledMultiplePackedV`. -/
private def candidate12Orthogonal29BundledMultiplePackedVChunk2 : Signed :=
  ⟨[freelyPackedNat%[
        0x82008,
        0x8010041100400040000000010040000060008400000000001500800300000060,
        0x02000000000000000200000200040000000000400a00080004020000000c0000
      ],
        freelyPackedNat%[
            0x8,
            0x0030001100000001000000400000000060000408008000000500800000401000,
            0x02000000000000000400000040000000000800400200080004020800000c0000
          ],
        freelyPackedNat%[
            0x20000000000000000000000000000000000020000000000000000000001000,
            0x0000000000000000000000000000000001008000000000000000000000000000
          ],
        freelyPackedNat%[
            0x40000000000000000000000000000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]],
      [freelyPackedNat%[
          0x29568640,
          0x4a0cc10aff277b32a1991d12c3373ed985715a549f4a99af08284fa48f9f079f,
          0x5416ebb4ec6d6cb5b8639a5106aa4e3968e73881318e535092382472a7e146e5
        ],
        freelyPackedNat%[
            0x32840200,
            0x420841000334149050a8203262004899848e125411118000c0085050c2026110,
            0x110863911c126b500063890c0a71490128c32880310c52508030006000007002
          ],
        freelyPackedNat%[
            0x6000700,
            0x0000000000000800004400080000000000002000401000080000080000000000,
            0x000004020001f8000040400c1020000000042000000000000004020000000000
          ],
        freelyPackedNat%[
            0x1000000,
            0x000000001c000000100000000000000000000000000800000000000000000000,
            0x0000000000606800a00000201000008000000000000000000000000008000000
          ],
        freelyPackedNat%[
            0x200,
            0x0000000000000000000000002000000000000000000000008000000000000000,
            0x0010040000018000400000200010008000000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x300,
            0x0000000000000000000000000000000000000000000000000000000000000000,
            0x0000000200030000400000000020000000000000000000000000000000000000
          ],
        0x0, 0x8000000000000000000000000000000000000000000000000000]⟩

private def candidate12Orthogonal29BundledMultiplePackedV : BitPlane.Vector :=
  ⟨candidate12Orthogonal29BundledMultiplePackedVChunk0,
   candidate12Orthogonal29BundledMultiplePackedVChunk1,
   candidate12Orthogonal29BundledMultiplePackedVChunk2,
    ⟨[],
      [freelyPackedNat%[
          0x7efbfcff,
          0xffffffffe3ffffffefffffffdffffffffffbfffffff7ff777fffffffffffffff,
          0xffef9bfdff9c07ff1fffffd3efcfff7ffffffffffffffffffffffffff7ffefff
        ]]⟩⟩

private def candidate12Orthogonal29BundledMultiplePackedN : Words :=
  [freelyPackedNat%[
      0x73f8fcc0,
      0x00000000c39f9f01af1879dfe8fc6f39fda5f00009ee3c3fa0001ecff4ec0ff4,
      0xe18dfd3e609c069ef80001d39ccd3ad8000000000000000000000000f731f5d5
    ],
    freelyPackedNat%[
        0x3f1ff3ff,
        0xffffffff3de363fe5fe7bfe0ff1f97fe03fe3ffffff9dfcbfffff5313fd3f0ef,
        0xde72ffeb9f67fffde7fffe3f7fbbc7a7ffffffffffffffffffffffffaeff5e3b
      ],
    freelyPackedNat%[
        0x16725955,
        0x555555556b513695136d654a4b724352d75515555ab2b2a92aaaad5b6aaaaa25,
        0x4aabd6a75a3152a54aaaab56aa9694caaaaaaaaaaaaaaaaaaaaaaaaa8a9ac75a
      ],
    freelyPackedNat%[
        0x187c9da6,
        0x666666619061c725ec7607b25c7c6c5b605e16666cc2fc36933337868b50b13e,
        0x0cea9d3563d66437713332e8fb18e6e4cccccccccccccccccccccccccb7c946c
      ],
    freelyPackedNat%[
        0x7729bb6d,
        0x2d2d2d2c88d44eaed5cd2a94f2295a0f569742d2dc5796d2a96966546d65da79,
        0x644eaa7856c6d311d569695952f15255a5a5a5a5a5a5a5a5a5a5a5a5e09512dd
      ],
    freelyPackedNat%[
        0x72e388dc,
        0xe31ce31c4433425f93c361ac0e18b9c74bd0ce31c3de4e8e98e70de617a3c4e8,
        0x438de1d45141cf1cc918e7949d45f5039c639c639c639c639c639c6356dd481e
      ],
    freelyPackedNat%[
        0xec484fc,
        0x1f03e0fc3ff43e025ee7565d28dc8ef9460981f038381a45c7e0f6ec044c72fc,
        0x1e297ae6d0a8386edcf81e90d47ac9e87c1f83e07c1f83e07c1f83e07f4d9210
      ],
    freelyPackedNat%[
        0x1a71d996,
        0xaa554aae48c62baaab92636a446d4c6beab4eaa55b4490d12ab546786d996b4a,
        0x6ac1cd8715b2ad3970ad54e51a5c6e7556aad54aa9552ab556aad54a63961c98
      ],
    freelyPackedNat%[
        0x6c5911d8,
        0xcc6673308c9c4cf2cdc4325371aae9b3f338bcc66a6138a5d339878f8a1d838f,
        0x92f1f1f81940ce3e80ce6705e05fb07e6733198cce66333998cce67383e81ee0
      ],
    freelyPackedNat%[
        0x270c4b8a,
        0x5ad2d69279b5c6540a9566f4faa2b56952d1e5ad2f3b4d24096b4770adeb2bb2,
        0x17fe517fa4425b88505ad3f0027f6f82d296b4a5a52d696b4a5a52d607fbe180
      ],
    freelyPackedNat%[
        0x501f34b9,
        0xc631ce76e617a2cff0935810ff42fa2133ee239ceefee027f8e73800aff4d402,
        0x0fffae000c423ff72fc63000027fdffe318e739c631ce718c639ce31f8080180
      ],
    freelyPackedNat%[
        0x288d55d2,
        0x94a56b5b8945b7a904025b678490bb4bdd1105294abb6dfa0d4a40800df6d7bf,
        0xf50050804600abb7af6b5bf5ffa09004a52b5ad6b5a94a5294ad6b5a040c0100
      ],
    freelyPackedNat%[
        0x5760c089,
        0xb26cd9369957ed66fb6e81108492ffdeceeed364d18100221b26c080affdfffd,
        0xf2ffaf7fbdbe60008126c8000220b0059366c9b26c9b26c9b264d93604040080
      ],
    freelyPackedNat%[
        0x7fff3f78,
        0x71e3c70966a80020000601108492ffffbfffff1c3e7effdde71e3f7f50000000,
        0x100000000c01e000811e38000220b0038f1e3871e3871e3871e3c70e040c0180
      ],
    freelyPackedNat%[
        0x7fffffc7,
        0xf01fc0ffffffffdffff9feef7b6d0000000000fc0000000000fe000000000000,
        0x100000000c03e0008101f8000220b00780fe07f01f80fe07f01fc0fe040c0180
      ],
    freelyPackedNat%[
        0x2892aa95,
        0x5aaa955289524aa9049524888492449551112556a54492220aab4080a2092842,
        0x050050804642b448d1aaac0a00002002d554aaa5552aab555aaa955400080100
      ],
    freelyPackedNat%[
        0xc019,
        0x9ccce66410001030000601100000002060000998c18100001333800000020000,
        0x180000000800c0000033300000000004e667333999cccc666333199800000000
      ],
    freelyPackedNat%[
        0x1e,
        0x1f0f078000000000000000000000000000000e1f000000001c3c000000000000,
        0x000000000003000001c3c00000000000f8783c3e1e0f0f8783c3e1e000000000
      ],
    freelyPackedNat%[
        0x1f,
        0xe00ff80000000000000000000000000000000fe0000000001fc0000000000000,
        0x000000000000000001fc000000000007007fc03fe00ff007fc03fe0000000000
      ],
    freelyPackedNat%[
        0x1f,
        0xfff0000000000000000000000000000000000000000000000000000000000000,
        0x00000000000000000000000000000007ff80003ffff00007fffc000000000000
      ],
    freelyPackedNat%[
        0x20,
        0x0000000000000000000000000000000000000000000000000000000000000000,
        0x000000000000000000000000000000000000003ffffffff80000000000000000
      ],
    0x7ffffffc0000000000000000000000000]

private def candidate12Orthogonal29BundledMultiplePackedE : ℕ :=
  freelyPackedNat%[
      0x1449755f,
      0xfffffffb4ca92d5c824b92cc4249225ab88897fff2e2c9110fffe04051059421,
      0x0e8028402721fa2468fffe0501105803ffffffffffffffffffffffff020600c0
    ]

private def candidate12Orthogonal29BundledMultiplePackedS : List Bool :=
  [false, false, true, false, true, true, true, false, false, true, true, false, true,
    true, true]

/-- Chunk 0 of the table `candidate12Orthogonal29BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal29BundledMultiplePackedOffsetChunk0 (r : Fin 1596) : ℕ :=
  if r.val < 199 then
        (if r.val < 99 then
          (if r.val < 49 then
            (if r.val < 24 then
              (#[0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 6, 9, 9, 9, 10, 10, 10, 11,
                      12] :
                    Array (ℕ)).getD
                r.val 0
            else
              (#[12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 20, 20, 20, 21, 21, 21, 21,
                      22, 22, 22, 22, 22, 23, 23] :
                    Array (ℕ)).getD
                (r.val - 24) 0)
          else
            (if r.val < 74 then
              (#[23, 23, 24, 25, 25, 27, 27, 27, 27, 27, 28, 29, 29, 29, 29, 29, 29, 30,
                      30, 31, 31, 32, 131, 132, 132] :
                    Array (ℕ)).getD
                (r.val - 49) 0
            else
              (#[132, 132, 133, 133, 133, 134, 135, 135, 135, 135, 135, 135, 136, 137,
                      137, 137, 138, 139, 142, 142, 142, 144, 144, 144, 145] :
                    Array (ℕ)).getD
                (r.val - 74) 0))
        else
          (if r.val < 149 then
            (if r.val < 124 then
              (#[146, 146, 146, 146, 146, 147, 147, 148, 150, 151, 151, 152, 154, 154,
                      154, 155, 155, 155, 155, 156, 156, 156, 156, 157, 158] :
                    Array (ℕ)).getD
                (r.val - 99) 0
            else
              (#[158, 158, 158, 159, 160, 160, 162, 164, 164, 164, 164, 164, 164, 164,
                      164, 164, 164, 164, 165, 166, 167, 167, 167, 167, 168] :
                    Array (ℕ)).getD
                (r.val - 124) 0)
          else
            (if r.val < 174 then
              (#[168, 168, 168, 169, 169, 169, 185, 185, 185, 185, 185, 185, 185, 185,
                      186, 186, 186, 186, 187, 189, 189, 192, 193, 193, 193] :
                    Array (ℕ)).getD
                (r.val - 149) 0
            else
              (#[193, 193, 193, 193, 193, 193, 194, 194, 196, 196, 196, 196, 197, 199,
                      199, 199, 200, 200, 200, 200, 200, 200, 200, 200, 200] :
                    Array (ℕ)).getD
                (r.val - 174) 0)))
      else
        (if r.val < 299 then
          (if r.val < 249 then
            (if r.val < 224 then
              (#[201, 201, 201, 201, 201, 201, 201, 203, 203, 203, 203, 203, 203, 203,
                      203, 203, 210, 210, 210, 211, 211, 212, 212, 212, 212] :
                    Array (ℕ)).getD
                (r.val - 199) 0
            else
              (#[213, 213, 213, 215, 216, 216, 216, 216, 216, 216, 216, 216, 216, 216,
                      216, 220, 220, 220, 220, 221, 223, 223, 223, 224, 224] :
                    Array (ℕ)).getD
                (r.val - 224) 0)
          else
            (if r.val < 274 then
              (#[224, 224, 225, 225, 225, 226, 226, 227, 227, 228, 228, 229, 229, 230,
                      232, 232, 232, 233, 233, 233, 233, 233, 233, 233, 233] :
                    Array (ℕ)).getD
                (r.val - 249) 0
            else
              (#[233, 234, 234, 234, 235, 235, 235, 235, 237, 237, 237, 237, 237, 237,
                      237, 237, 239, 239, 239, 239, 240, 240, 241, 241, 241] :
                    Array (ℕ)).getD
                (r.val - 274) 0))
        else
          (if r.val < 349 then
            (if r.val < 324 then
              (#[242, 243, 243, 243, 243, 244, 244, 244, 244, 244, 244, 244, 245, 245,
                      245, 245, 246, 246, 246, 246, 247, 249, 249, 249, 253] :
                    Array (ℕ)).getD
                (r.val - 299) 0
            else
              (#[253, 253, 253, 253, 253, 253, 253, 253, 254, 254, 255, 255, 255, 255,
                      256, 258, 258, 258, 259, 259, 259, 259, 259, 259, 259] :
                    Array (ℕ)).getD
                (r.val - 324) 0)
          else
            (if r.val < 374 then
              (#[259, 259, 260, 260, 260, 260, 260, 261, 261, 263, 263, 263, 263, 263,
                      263, 263, 263, 263, 263, 263, 263, 264, 264, 265, 265] :
                    Array (ℕ)).getD
                (r.val - 349) 0
            else
              (#[265, 265, 266, 266, 266, 266, 268, 268, 268, 270, 270, 270, 270, 270,
                      270, 270, 270, 271, 271, 271, 271, 274, 276, 276, 276] :
                    Array (ℕ)).getD
                (r.val - 374) 0)))

/-- Chunk 1 of the table `candidate12Orthogonal29BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal29BundledMultiplePackedOffsetChunk1 (r : Fin 1596) : ℕ :=
  if r.val < 598 then
        (if r.val < 498 then
          (if r.val < 448 then
            (if r.val < 423 then
              (#[277, 277, 277, 277, 277, 277, 277, 277, 277, 278, 278, 279, 279, 279,
                      279, 280, 282, 282, 282, 283, 283, 283, 283, 283] :
                    Array (ℕ)).getD
                (r.val - 399) 0
            else
              (#[283, 283, 283, 283, 284, 284, 284, 284, 284, 284, 284, 286, 286, 286,
                      286, 286, 286, 288, 288, 288, 288, 288, 288, 289, 289] :
                    Array (ℕ)).getD
                (r.val - 423) 0)
          else
            (if r.val < 473 then
              (#[290, 290, 290, 290, 291, 291, 291, 291, 292, 292, 292, 292, 292, 292,
                      292, 292, 292, 292, 292, 293, 293, 293, 293, 294, 296] :
                    Array (ℕ)).getD
                (r.val - 448) 0
            else
              (#[296, 296, 297, 297, 297, 297, 297, 297, 297, 297, 297, 298, 298, 299,
                      299, 300, 300, 301, 317, 317, 317, 318, 318, 318, 318] :
                    Array (ℕ)).getD
                (r.val - 473) 0))
        else
          (if r.val < 548 then
            (if r.val < 523 then
              (#[318, 318, 318, 318, 318, 319, 319, 319, 320, 320, 320, 320, 322, 322,
                      322, 322, 322, 322, 322, 322, 322, 322, 322, 322, 322] :
                    Array (ℕ)).getD
                (r.val - 498) 0
            else
              (#[322, 322, 322, 322, 322, 322, 322, 322, 322, 323, 323, 323, 323, 323,
                      323, 323, 323, 323, 323, 324, 324, 324, 324, 324, 324] :
                    Array (ℕ)).getD
                (r.val - 523) 0)
          else
            (if r.val < 573 then
              (#[326, 326, 326, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327,
                      327, 328, 328, 328, 328, 330, 330, 330, 331, 331, 331] :
                    Array (ℕ)).getD
                (r.val - 548) 0
            else
              (#[331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 333,
                      333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 333] :
                    Array (ℕ)).getD
                (r.val - 573) 0)))
      else
        (if r.val < 698 then
          (if r.val < 648 then
            (if r.val < 623 then
              (#[333, 333, 333, 333, 333, 333, 333, 333, 333, 333, 334, 334, 334, 334,
                      334, 334, 334, 334, 334, 334, 334, 334, 334, 334, 334] :
                    Array (ℕ)).getD
                (r.val - 598) 0
            else
              (#[337, 339, 339, 340, 341, 341, 341, 341, 341, 341, 341, 341, 341, 341,
                      341, 345, 345, 345, 345, 345, 347, 347, 347, 348, 348] :
                    Array (ℕ)).getD
                (r.val - 623) 0)
          else
            (if r.val < 673 then
              (#[348, 348, 348, 348, 348, 348, 348, 348, 348, 348, 348, 364, 364, 364,
                      366, 366, 366, 366, 366, 366, 366, 366, 366, 366, 366] :
                    Array (ℕ)).getD
                (r.val - 648) 0
            else
              (#[366, 366, 366, 366, 366, 366, 366, 366, 366, 366, 366, 367, 367, 367,
                      367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] :
                    Array (ℕ)).getD
                (r.val - 673) 0))
        else
          (if r.val < 748 then
            (if r.val < 723 then
              (#[367, 367, 369, 369, 369, 370, 370, 370, 370, 370, 370, 370, 371, 371,
                      371, 371, 371, 371, 371, 371, 371, 373, 373, 373, 374] :
                    Array (ℕ)).getD
                (r.val - 698) 0
            else
              (#[374, 374, 374, 374, 374, 374, 374, 374, 375, 375, 375, 375, 375, 375,
                      375, 377, 377, 377, 377, 377, 377, 377, 377, 377, 377] :
                    Array (ℕ)).getD
                (r.val - 723) 0)
          else
            (if r.val < 773 then
              (#[377, 377, 377, 377, 377, 377, 377, 378, 378, 378, 378, 378, 379, 379,
                      379, 379, 383, 383, 383, 383, 383, 383, 383, 383, 383] :
                    Array (ℕ)).getD
                (r.val - 748) 0
            else
              (#[383, 383, 383, 385, 385, 385, 387, 387, 387, 387, 387, 387, 387, 387,
                      387, 387, 387, 387, 387, 387, 387, 390, 392, 392, 392] :
                    Array (ℕ)).getD
                (r.val - 773) 0)))

/-- Chunk 2 of the table `candidate12Orthogonal29BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal29BundledMultiplePackedOffsetChunk2 (r : Fin 1596) : ℕ :=
  if r.val < 997 then
        (if r.val < 897 then
          (if r.val < 847 then
            (if r.val < 822 then
              (#[393, 393, 393, 393, 393, 393, 393, 393, 393, 393, 393, 393, 393, 393,
                      393, 393, 395, 395, 395, 395, 395, 395, 395, 395] :
                    Array (ℕ)).getD
                (r.val - 798) 0
            else
              (#[395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395,
                      396, 396, 396, 397, 397, 397, 397, 397, 397, 397, 397] :
                    Array (ℕ)).getD
                (r.val - 822) 0)
          else
            (if r.val < 872 then
              (#[397, 397, 397, 397, 397, 399, 399, 399, 400, 400, 400, 400, 400, 400,
                      400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 402] :
                    Array (ℕ)).getD
                (r.val - 847) 0
            else
              (#[402, 402, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403, 403,
                      403, 403, 403, 403, 405, 405, 405, 405, 405, 405, 405] :
                    Array (ℕ)).getD
                (r.val - 872) 0))
        else
          (if r.val < 947 then
            (if r.val < 922 then
              (#[405, 405, 405, 405, 405, 405, 405, 405, 405, 405, 405, 405, 405, 405,
                      405, 406, 406, 406, 406, 406, 406, 406, 406, 406, 406] :
                    Array (ℕ)).getD
                (r.val - 897) 0
            else
              (#[406, 406, 406, 406, 406, 406, 408, 408, 408, 409, 409, 409, 409, 409,
                      409, 409, 409, 409, 409, 409, 409, 409, 409, 409, 409] :
                    Array (ℕ)).getD
                (r.val - 922) 0)
          else
            (if r.val < 972 then
              (#[411, 411, 411, 412, 412, 412, 412, 412, 412, 412, 412, 412, 413, 413,
                      413, 414, 414, 414, 414, 416, 416, 416, 416, 416, 416] :
                    Array (ℕ)).getD
                (r.val - 947) 0
            else
              (#[416, 416, 416, 416, 416, 416, 416, 416, 416, 416, 416, 416, 416, 416,
                      416, 416, 417, 417, 417, 417, 418, 418, 418, 418, 418] :
                    Array (ℕ)).getD
                (r.val - 972) 0)))
      else
        (if r.val < 1097 then
          (if r.val < 1047 then
            (if r.val < 1022 then
              (#[418, 418, 418, 418, 418, 418, 418, 421, 421, 421, 422, 422, 422, 422,
                      422, 422, 422, 422, 422, 422, 422, 422, 422, 422, 422] :
                    Array (ℕ)).getD
                (r.val - 997) 0
            else
              (#[425, 427, 427, 427, 428, 428, 428, 428, 428, 428, 428, 428, 428, 428,
                      428, 428, 428, 428, 428, 428, 430, 430, 430, 430, 430] :
                    Array (ℕ)).getD
                (r.val - 1022) 0)
          else
            (if r.val < 1072 then
              (#[430, 430, 430, 430, 430, 430, 430, 430, 430, 430, 430, 430, 430, 430,
                      430, 430, 430, 431, 431, 431, 431, 431, 431, 431, 431] :
                    Array (ℕ)).getD
                (r.val - 1047) 0
            else
              (#[431, 431, 431, 431, 431, 431, 431, 435, 437, 437, 437, 438, 438, 438,
                      438, 438, 438, 438, 438, 438, 438, 438, 438, 438, 438] :
                    Array (ℕ)).getD
                (r.val - 1072) 0))
        else
          (if r.val < 1147 then
            (if r.val < 1122 then
              (#[438, 438, 440, 440, 440, 441, 441, 441, 441, 441, 441, 441, 441, 441,
                      441, 441, 441, 441, 441, 441, 441, 443, 443, 443, 443] :
                    Array (ℕ)).getD
                (r.val - 1097) 0
            else
              (#[443, 443, 443, 443, 443, 443, 443, 443, 444, 444, 444, 444, 444, 444,
                      444, 444, 444, 445, 446, 446, 446, 446, 446, 446, 446] :
                    Array (ℕ)).getD
                (r.val - 1122) 0)
          else
            (if r.val < 1172 then
              (#[446, 446, 446, 446, 447, 447, 447, 447, 447, 449, 449, 449, 450, 450,
                      450, 450, 454, 454, 454, 454, 454, 454, 454, 454, 454] :
                    Array (ℕ)).getD
                (r.val - 1147) 0
            else
              (#[454, 454, 454, 456, 456, 456, 456, 456, 456, 456, 456, 456, 456, 456,
                      456, 456, 456, 456, 456, 456, 456, 456, 458, 458, 458] :
                    Array (ℕ)).getD
                (r.val - 1172) 0)))

/-- Chunk 3 of the table `candidate12Orthogonal29BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal29BundledMultiplePackedOffsetChunk3 (r : Fin 1596) : ℕ :=
  if r.val < 1396 then
        (if r.val < 1296 then
          (if r.val < 1246 then
            (if r.val < 1221 then
              (#[458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458,
                      458, 458, 458, 458, 458, 458, 458, 458, 458, 458] :
                    Array (ℕ)).getD
                (r.val - 1197) 0
            else
              (#[458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 461, 461, 461,
                      461, 461, 461, 461, 461, 461, 461, 461, 461, 461, 461] :
                    Array (ℕ)).getD
                (r.val - 1221) 0)
          else
            (if r.val < 1271 then
              (#[461, 461, 461, 461, 461, 463, 463, 463, 463, 463, 463, 463, 463, 463,
                      463, 463, 463, 463, 463, 463, 463, 463, 464, 464, 466] :
                    Array (ℕ)).getD
                (r.val - 1246) 0
            else
              (#[466, 466, 466, 466, 466, 466, 466, 466, 466, 466, 466, 466, 466, 466,
                      466, 466, 466, 466, 466, 466, 466, 467, 467, 467, 467] :
                    Array (ℕ)).getD
                (r.val - 1271) 0))
        else
          (if r.val < 1346 then
            (if r.val < 1321 then
              (#[467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 469, 469,
                      469, 469, 469, 469, 469, 469, 469, 469, 469, 469, 469] :
                    Array (ℕ)).getD
                (r.val - 1296) 0
            else
              (#[469, 469, 469, 469, 469, 469, 471, 471, 471, 471, 471, 471, 471, 471,
                      471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471] :
                    Array (ℕ)).getD
                (r.val - 1321) 0)
          else
            (if r.val < 1371 then
              (#[473, 473, 473, 473, 473, 473, 474, 474, 474, 474, 474, 474, 474, 474,
                      474, 474, 474, 474, 474, 474, 474, 477, 477, 477, 477] :
                    Array (ℕ)).getD
                (r.val - 1346) 0
            else
              (#[477, 477, 477, 477, 477, 477, 477, 477, 478, 478, 478, 478, 478, 480,
                      480, 480, 480, 480, 480, 480, 480, 480, 480, 480, 480] :
                    Array (ℕ)).getD
                (r.val - 1371) 0)))
      else
        (if r.val < 1496 then
          (if r.val < 1446 then
            (if r.val < 1421 then
              (#[480, 480, 480, 480, 480, 480, 480, 483, 483, 483, 483, 483, 483, 483,
                      483, 483, 483, 483, 483, 518, 518, 518, 518, 518, 518] :
                    Array (ℕ)).getD
                (r.val - 1396) 0
            else
              (#[518, 520, 520, 520, 520, 520, 520, 520, 520, 520, 520, 520, 520, 520,
                      520, 520, 520, 520, 520, 520, 520, 520, 520, 520, 520] :
                    Array (ℕ)).getD
                (r.val - 1421) 0)
          else
            (if r.val < 1471 then
              (#[520, 520, 520, 520, 520, 522, 522, 522, 522, 522, 522, 522, 522, 522,
                      524, 524, 524, 524, 524, 524, 524, 524, 524, 524, 524] :
                    Array (ℕ)).getD
                (r.val - 1446) 0
            else
              (#[524, 524, 524, 524, 524, 524, 524, 528, 530, 530, 530, 530, 530, 530,
                      530, 530, 531, 531, 531, 531, 531, 531, 531, 531, 531] :
                    Array (ℕ)).getD
                (r.val - 1471) 0))
        else
          (if r.val < 1546 then
            (if r.val < 1521 then
              (#[531, 531, 533, 533, 533, 533, 533, 533, 533, 533, 533, 533, 533, 533,
                      533, 533, 533, 533, 533, 533, 533, 533, 533, 533, 534] :
                    Array (ℕ)).getD
                (r.val - 1496) 0
            else
              (#[534, 534, 534, 534, 534, 534, 534, 534, 534, 534, 534, 534, 534, 534,
                      534, 536, 536, 537, 537, 537, 537, 537, 537, 537, 537] :
                    Array (ℕ)).getD
                (r.val - 1521) 0)
          else
            (if r.val < 1571 then
              (#[537, 537, 537, 537, 538, 538, 538, 538, 538, 540, 540, 540, 540, 540,
                      540, 540, 540, 540, 540, 540, 540, 540, 540, 540, 540] :
                    Array (ℕ)).getD
                (r.val - 1546) 0
            else
              (#[540, 540, 540, 542, 542, 542, 542, 542, 542, 543, 543, 543, 543, 543,
                      543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543] :
                    Array (ℕ)).getD
                (r.val - 1571) 0)))

private def candidate12Orthogonal29BundledMultiplePackedOffset (r : Fin 1596) : ℕ :=
  (if r.val < 798 then
    (if r.val < 399 then candidate12Orthogonal29BundledMultiplePackedOffsetChunk0 r else
      candidate12Orthogonal29BundledMultiplePackedOffsetChunk1 r) else
    (if r.val < 1197 then candidate12Orthogonal29BundledMultiplePackedOffsetChunk2 r else
      candidate12Orthogonal29BundledMultiplePackedOffsetChunk3 r))

private def candidate12Orthogonal29BundledMultiplePackedRow (r : Fin 1596) : Prop :=
  nineteenNaturalMultipleGuard r = true →
    rangeCheck 19 1596 (candidate12Orthogonal29BundledTail.multipleCost r) r.val
        (candidate12Orthogonal29BundledMultiplePackedOffset r)
        candidate12Orthogonal29BundledMultiplePackedE
        candidate12Orthogonal29BundledMultiplePackedN =
      true

private instance (r : Fin 1596) :
    Decidable (candidate12Orthogonal29BundledMultiplePackedRow r) := by
  unfold candidate12Orthogonal29BundledMultiplePackedRow; infer_instance

private theorem candidate12Orthogonal29BundledMultiplePackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow02 :
    ∀ t : Fin 64,
      ∀ h : 128 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨128 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow03 :
    ∀ t : Fin 64,
      ∀ h : 192 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨192 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow04 :
    ∀ t : Fin 64,
      ∀ h : 256 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨256 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow05 :
    ∀ t : Fin 64,
      ∀ h : 320 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨320 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow06 :
    ∀ t : Fin 64,
      ∀ h : 384 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨384 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow07 :
    ∀ t : Fin 64,
      ∀ h : 448 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨448 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow08 :
    ∀ t : Fin 64,
      ∀ h : 512 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨512 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow09 :
    ∀ t : Fin 64,
      ∀ h : 576 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨576 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow10 :
    ∀ t : Fin 64,
      ∀ h : 640 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨640 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow11 :
    ∀ t : Fin 64,
      ∀ h : 704 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨704 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow12 :
    ∀ t : Fin 64,
      ∀ h : 768 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨768 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow13 :
    ∀ t : Fin 64,
      ∀ h : 832 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨832 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow14 :
    ∀ t : Fin 64,
      ∀ h : 896 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨896 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow15 :
    ∀ t : Fin 64,
      ∀ h : 960 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨960 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow16 :
    ∀ t : Fin 64,
      ∀ h : 1024 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨1024 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow17 :
    ∀ t : Fin 64,
      ∀ h : 1088 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨1088 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow18 :
    ∀ t : Fin 64,
      ∀ h : 1152 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨1152 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow19 :
    ∀ t : Fin 64,
      ∀ h : 1216 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨1216 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow20 :
    ∀ t : Fin 64,
      ∀ h : 1280 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨1280 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow21 :
    ∀ t : Fin 64,
      ∀ h : 1344 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨1344 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow22 :
    ∀ t : Fin 64,
      ∀ h : 1408 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨1408 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow23 :
    ∀ t : Fin 64,
      ∀ h : 1472 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨1472 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedRow24 :
    ∀ t : Fin 64,
      ∀ h : 1536 + t.val < 1596,
        candidate12Orthogonal29BundledMultiplePackedRow ⟨1536 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal29BundledMultiplePackedCover (r : Fin 1596) :
    candidate12Orthogonal29BundledMultiplePackedRow r :=
  by
  let b : Fin 25 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 25,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 1596,
          candidate12Orthogonal29BundledMultiplePackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12Orthogonal29BundledMultiplePackedRow00
    · exact candidate12Orthogonal29BundledMultiplePackedRow01
    · exact candidate12Orthogonal29BundledMultiplePackedRow02
    · exact candidate12Orthogonal29BundledMultiplePackedRow03
    · exact candidate12Orthogonal29BundledMultiplePackedRow04
    · exact candidate12Orthogonal29BundledMultiplePackedRow05
    · exact candidate12Orthogonal29BundledMultiplePackedRow06
    · exact candidate12Orthogonal29BundledMultiplePackedRow07
    · exact candidate12Orthogonal29BundledMultiplePackedRow08
    · exact candidate12Orthogonal29BundledMultiplePackedRow09
    · exact candidate12Orthogonal29BundledMultiplePackedRow10
    · exact candidate12Orthogonal29BundledMultiplePackedRow11
    · exact candidate12Orthogonal29BundledMultiplePackedRow12
    · exact candidate12Orthogonal29BundledMultiplePackedRow13
    · exact candidate12Orthogonal29BundledMultiplePackedRow14
    · exact candidate12Orthogonal29BundledMultiplePackedRow15
    · exact candidate12Orthogonal29BundledMultiplePackedRow16
    · exact candidate12Orthogonal29BundledMultiplePackedRow17
    · exact candidate12Orthogonal29BundledMultiplePackedRow18
    · exact candidate12Orthogonal29BundledMultiplePackedRow19
    · exact candidate12Orthogonal29BundledMultiplePackedRow20
    · exact candidate12Orthogonal29BundledMultiplePackedRow21
    · exact candidate12Orthogonal29BundledMultiplePackedRow22
    · exact candidate12Orthogonal29BundledMultiplePackedRow23
    · exact candidate12Orthogonal29BundledMultiplePackedRow24
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12Orthogonal29BundledMultiplePacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalMultipleGuard ⟨n % 1596, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12Orthogonal29BundledTail.multipleCost
          ⟨n % 1596, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12Orthogonal29BundledMatrix.toQuadraticForm' (19 * n) := by
  exact
    represents_scaled_initial (C := candidate12Orthogonal29BundledMultiplePackedCoeff)
      (s := 19) (P := 1596) (by decide) candidate12Orthogonal29BundledTail.multipleCost
      nineteenNaturalMultipleGuard candidate12Orthogonal29BundledMultiplePackedOffset
      (v := candidate12Orthogonal29BundledMultiplePackedV) (target :=
      candidate12Orthogonal29BundledMultiplePackedN) (edge :=
      candidate12Orthogonal29BundledMultiplePackedE) (step :=
      candidate12Orthogonal29BundledMultiplePackedS) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
      candidate12Orthogonal29BundledMultiplePackedCover n hn hg hb

theorem candidate12Orthogonal29Bundled_universal :
    Universal candidate12Orthogonal29BundledMatrix.toQuadraticForm' :=
  candidate12Orthogonal29BundledTail.universal_of_represented_initials
    candidate12Orthogonal29BundledUnitPacked_initial
    candidate12Orthogonal29BundledMultiplePacked_initial

theorem candidate12Orthogonal29Bundled_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate12Orthogonal29BundledMatrix.toQuadraticForm') :
    Universal Q := by
  apply universal_of_comp f
  rw [hf]
  exact candidate12Orthogonal29Bundled_universal

end Freely290
