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

/-! # Candidate 12 orthogonal 05 bundled

Finite checks and representation data for escalation candidate 12.
-/

@[expose] public section
namespace Freely290

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 05 bundled matrix. -/
def candidate12Orthogonal05BundledMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -5], ![0, 2, -1, -3], ![0, 0, 3, 3], ![0, 0, 0, 10]]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 05 bundled unit masks.
-/
def candidate12Orthogonal05BundledUnitMasks : List ShiftMaskRow :=
  [⟨0, 0xaeeeeee6eeeea6ee6eaee⟩, ⟨1, 0x400000080000480080400⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 05 bundled unit. -/
def candidate12Orthogonal05BundledUnit (r : Fin 84) : ℕ :=
  ShiftMaskRow.select candidate12Orthogonal05BundledUnitMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 05 bundled multiple masks.
-/
def candidate12Orthogonal05BundledMultipleMasks : List ShiftMaskRow :=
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
          0x60080c02008020,
          0x200c060000802008060200c060080402008060200e060080c02008420202c060,
          0x080c22008060200c2600c0c020080602004060080c02000060200c0600808220,
          0x0806020080600c0c020080602004020480c02008460202c06008480200806020,
          0x0c260080c02008060200c060080c02000460202c060000c02008060200826008,
          0x0402008060200e020480c02000020200c060084c020080602008060080c02008,
          0x060200c020480c02008060200c060004c22008060200c0600c04020080602006
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x8a000000022800,
          0x440008a000444022800460008a200040002800440008a000000022800440008e,
          0x000040020800040008a200040022800440008a00004002a800440008e0004440,
          0x22800040008a000040022800440008a000040022800400008800004402080044,
          0x0008a000040022800440008a00004002a800440008a000040020800460008a00,
          0x0040002800440008a00000002a8004000088000040022800440008a200040022,
          0x800440008a000040022800400008c000040022800060008a0000400028004400
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x800000040200044,
          0x0000800000000200000004080000080020000400008000000402000440000000,
          0x0000002000040000800000000200004000880000000020000400000000000002,
          0x0000400008000002002000040008840000000200004000080200000020000400,
          0x0080000000020020400008000000002000040000800000000204000000080000,
          0x0a00200004000084000004020004400008020000002000040040800000200200,
          0x2040000840000000200004000000200000020400000008000008002002040008
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x2,
          0x0000000080000000004000000000000000000000004000000000000000000800,
          0x0000000000000000000000000000000000040000000000000000008000000000,
          0x0000000000000000000000000000000000000000000000000000000000200000,
          0x0000000000000000000000000000000000020000000080000002004000400000,
          0x0000000000000000000000000000004000000000000000000004000000000000,
          0x0000000400000000000002040080008000000000400000000000000000000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x2000040000,
          0x8000000002000044000800000000200004000080000000020000400008000000,
          0x0020000400008040000002000040000800000000200000000080000000020000,
          0x4000080040000020000400008000000002000040000800000000200004000080,
          0x0000000200004000000000000020000000008000000002000040000800000000,
          0x2000040000800000000200000000080000000020000400008000000002000040,
          0x0000000000002000040000800000000200004000080000000020000400000000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x2000000000000000000000000000000,
          0x0000000000004000000000000000000000000000000004000000000000000000,
          0x0000040000000000000000000000000000000000000000000000040000000000,
          0x0000000000000000080000000000000400000000000000000000000000000000,
          0x0000020000000000000000004000000000000000000000000000000000000000,
          0x0008000000000000000000000000000000000000040000000000000200008000
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x20000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000040000000000000000000,
          3 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 05 bundled multiple. -/
def candidate12Orthogonal05BundledMultiple (r : Fin 1596) : ℕ :=
  ShiftMaskRow.select candidate12Orthogonal05BundledMultipleMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 05 bundled tail. -/
def candidate12Orthogonal05BundledTail :
    NineteenMultipleNaturalTailCertificate candidate12Orthogonal05BundledMatrix
    where
  coefficient := 281
  change := ![![1, 0, 0, 91], ![0, 1, 0, 5], ![0, 0, 1, -3], ![0, 0, 0, 38]]
  change_checked := by decide +kernel
  unitRows := candidate12Orthogonal05BundledUnit
  multipleRows := candidate12Orthogonal05BundledMultiple
  unit_checked :=
    nineteenMaskUnitBlock 281 candidate12Orthogonal05BundledUnitMasks (by decide +kernel)
      (by decide +kernel)
  multiple_checked :=
    nineteenMaskMultipleBlock 281 candidate12Orthogonal05BundledMultipleMasks
      (by decide +kernel) (by decide +kernel)

open BitPlane

private def candidate12Orthogonal05BundledUnitPackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -5, -1, -3, 3⟩

private def candidate12Orthogonal05BundledUnitPackedV : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[
      0x381a0000801102883dc7163b7cbfc9c4,
      0x80084480e020142bafb22d40beedefbf7df4dfd96f113d646000000920827120
    ],
        freelyPackedNat%[
            0x2549031ff6f44c5e00a7c12283595d9c,
            0x576272970abd854fb273a4ca3714021ba483125af221ad90b1865220195a5a52
          ],
        freelyPackedNat%[
            0x38d20f964c601fd728bb292113aadb8f,
            0x26a6c5475f05ea589a3667b983e928b8547f5e41815196e0a9328540edc12962
          ],
        freelyPackedNat%[
            0x350c1c2c0fd2cd07189398dc81c0130a,
            0xa90dd7615f90eedcae937b8a1dfcee5cb0941d3002a43f8ed30214a9219c5614
          ],
        freelyPackedNat%[
            0x3109af7ff41446e8009fa9de70045e50,
            0x2aa9dbd22842e7a0a9b0ee21c03dedc0989717bfff00bb7041608709d2007560
          ],
        freelyPackedNat%[
            0x310d37f9fb831000289eafefefeba000,
            0x23afdff7e335100088b1bfbbfdc210008c1757aef8f50000c1e20fa8fbff8000
          ],
        freelyPackedNat%[
            0x8d24000000000001560400000000000,
            0xd440000000000000544c0000000000006168a000000000003e1c600000000000
          ]],
      [freelyPackedNat%[
          0x4200000000000020,
          0x0000000000000000000000040000000002000000000a40000000000000000001
        ],
        freelyPackedNat%[
            0x820000000000000000000,
            0x0000000800000000000000040000000000000000000040000000000600000000
          ],
        freelyPackedNat%[
            0x200000000800000000000000000000,
            0x0010000000000000000000040000000002000000000800000000001200000008
          ],
        freelyPackedNat%[
            0x2200000000800000200000000000020,
            0x0000000000000000000000040000000002000000000a40000000000400000000
          ],
        freelyPackedNat%[
            0x2000000000000000000000000000000,
            0x0000000800000000000000000000000002000000000000000001000000000000
          ],
        freelyPackedNat%[
            0x4000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]]⟩,
    ⟨[freelyPackedNat%[
        0x3625894782e9e5d48000000000000000,
        0x3bf6282d5ca8c85900000000000000000000000000000000458191f60c20a898
      ],
        freelyPackedNat%[
            0x58b430249c0c46642840010680058,
            0x129600054888c0008140004a0024400c929300d200081400448111940c20a818
          ],
        freelyPackedNat%[
            0x36018b000229a1904c00a030103400c0,
            0x311408055420c0508a300862022c06b05216080902920c040581111604002010
          ],
        freelyPackedNat%[
            0x34050846006841104880341000100080,
            0x2912282c14880000ab22000e022c43200803409504026400008100000c200008
          ],
        freelyPackedNat%[
            0x22408060028a0000a00043014140020,
            0x03a600001c88080000000100020100008a00401106024000408000a004000880
          ],
        freelyPackedNat%[
            0x6208000000000006200100000000000,
            0x0810200800000000230200440000000014800840000000000001905600000000
          ]],
      [freelyPackedNat%[
          0x9da74b87d161a2b0000080001000000,
          0xc409d7d2a35733a600004000000000000000000000000001ba7e6e09f3df5766
        ],
        freelyPackedNat%[
            0x824904c141009002049028b001400,
            0x400040d0001001821401c080b990000020408100d12180d122484400024b5403
          ],
        freelyPackedNat%[
            0x958541051141001012c424d03800702,
            0x0001c302820232824481728060101041000021206060000aa86e2e00a2984222
          ],
        freelyPackedNat%[
            0x150349031140800103c0a442302c204,
            0xc0090710200300245481d011e0d280022068b500c86583781072080030040044
          ],
        freelyPackedNat%[
            0x520418211608200001484802814500,
            0x00000250021221001004020169128000000800003040808092086009e1415700
          ],
        freelyPackedNat%[
            0x908308004000000011d030188000000,
            0x44081480804000004081d49000000000000000000100000088620a0000000000
          ]]⟩,
    ⟨[],
      [freelyPackedNat%[
          0x3e4fcb96daef967b4fae1f6c26cbe5b,
          0x6db71a5907df6b04df4db2bbd13e5d69bc1fa4e6daf5b69a9c7bfbb6df6d86de
        ],
        freelyPackedNat%[
            0x25dfd92fb34bcef63d6db2dd66b7e3ed,
            0x96df36876beff26d6dbe9dad877bfeb2d93cfeab3c96dbaefdb73b9cfdb6cb7c
          ],
        freelyPackedNat%[
            0xc29004214900100c301040328035084,
            0xa0016924b02000f2002006402e80a20403414a104520404023c0044200021000
          ],
        freelyPackedNat%[
            0x80022000000000010000800,
            0x0001803000000000100000003800000000800140000800000008804100402000
          ],
        freelyPackedNat%[
            0x4000004000000000000000,
            0x0000000000000000000000000000000000000000000800000000000100000000
          ],
        0x2000000000000000000000000000000]⟩,
    ⟨[],
      [freelyPackedNat%[
          0x10000200000000080000080001000000,
          0x0000000000000400000040000000010000000000000000010000000000000001
        ]]⟩⟩

private def candidate12Orthogonal05BundledUnitPackedN : Words :=
  [freelyPackedNat%[
      0x7fffffffffffffff,
      0x0000000000000000ffffffffffffffffffffffffffffffff0000000000000000
    ],
    freelyPackedNat%[
        0x3fffffffffffffffffffffffffffffff,
        0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      ],
    freelyPackedNat%[
        0x15555555555555555555555555555555,
        0xaaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
      ],
    freelyPackedNat%[
        0x26666666666666666666666666666666,
        0xcccccccccccccccc9999999999999999cccccccccccccccc3333333333333333
      ],
    freelyPackedNat%[
        0x12d2d2d2d2d2d2d2ad2d2d2d2d2d2d2d,
        0x5a5a5a5a5a5a5a5a4b4b4b4b4b4b4b4ba5a5a5a5a5a5a5a59696969696969696
      ],
    freelyPackedNat%[
        0x249b649b649b649b3649b649b649b649,
        0x6c936c936c936c936d926d926d926d92c936c936c936c936db24db24db24db24
      ],
    freelyPackedNat%[
        0x12492db6d2492db692db6d2492db6d24,
        0xda4925b6da4925b6db4924b6db4924b65b6da4925b6da492496db692496db692
      ],
    freelyPackedNat%[
        0x249249249b6db6db5b6db649249249b6,
        0x936db6db6c924924926db6db6d924924924936db6db6c924924924db6db6db24
      ],
    freelyPackedNat%[
        0x71c71c71c71c71c1c71c78e38e38e38,
        0x1c71c71c70e38e381c71c71c71e38e381c71c71c71c70e381c71c71c71c71c38
      ],
    freelyPackedNat%[
        0x7e07e07e07e07e01f81f80fc0fc0fc0,
        0x1f81f81f80fc0fc01f81f81f81fc0fc01f81f81f81f80fc01f81f81f81f81fc0
      ],
    freelyPackedNat%[
        0x38007ff8007ff8006001fff000fff000,
        0xe001ffe000fff000e001ffe001fff000e001ffe001fff000e001ffe001ffe000
      ],
    freelyPackedNat%[
        0x7fffff8000000001ffffff000000,
        0x0001ffffff0000000001fffffe0000000001fffffe0000000001fffffe000000
      ],
    freelyPackedNat%[
        0x3fff8000000000007ffe000000000000,
        0xfffe000000000000fffe000000000000fffe000000000000fffe000000000000
      ]]

private def candidate12Orthogonal05BundledUnitPackedE : ℕ :=
  freelyPackedNat%[
      0x1fffffffffffffffbfffffffffffffff,
      0x7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff
    ]

private def candidate12Orthogonal05BundledUnitPackedS : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate12Orthogonal05BundledUnitPackedOffset (r : Fin 84) : ℕ :=
  (if r.val < 42 then
    (if r.val < 21 then
      (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 64, 64, 64, 64, 64, 64, 64, 64, 128] :
            Array (ℕ)).getD
        r.val 0
    else
      (#[128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 192, 192, 192, 256, 256,
              256, 256, 256, 256, 256] :
            Array (ℕ)).getD
        (r.val - 21) 0)
  else
    (if r.val < 63 then
      (#[256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 319, 319,
              319, 319, 319, 319, 319] :
            Array (ℕ)).getD
        (r.val - 42) 0
    else
      (#[319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319,
              319, 319, 319, 319, 382] :
            Array (ℕ)).getD
        (r.val - 63) 0))

private def candidate12Orthogonal05BundledUnitPackedRow (r : Fin 84) : Prop :=
  nineteenNaturalUnitGuard r = true →
    rangeCheck 1 84 (candidate12Orthogonal05BundledTail.unitCost r) r.val
        (candidate12Orthogonal05BundledUnitPackedOffset r)
        candidate12Orthogonal05BundledUnitPackedE
        candidate12Orthogonal05BundledUnitPackedN =
      true

private instance (r : Fin 84) :
    Decidable (candidate12Orthogonal05BundledUnitPackedRow r) := by
  unfold candidate12Orthogonal05BundledUnitPackedRow; infer_instance

private theorem candidate12Orthogonal05BundledUnitPackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 84, candidate12Orthogonal05BundledUnitPackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledUnitPackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 84,
        candidate12Orthogonal05BundledUnitPackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledUnitPackedCover (r : Fin 84) :
    candidate12Orthogonal05BundledUnitPackedRow r :=
  by
  let b : Fin 2 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 2,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 84,
          candidate12Orthogonal05BundledUnitPackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12Orthogonal05BundledUnitPackedRow00
    · exact candidate12Orthogonal05BundledUnitPackedRow01
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12Orthogonal05BundledUnitPacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalUnitGuard ⟨n % 84, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12Orthogonal05BundledTail.unitCost ⟨n % 84, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12Orthogonal05BundledMatrix.toQuadraticForm' (1 * n) := by
  exact
    represents_scaled_initial (C := candidate12Orthogonal05BundledUnitPackedCoeff) (s :=
      1) (P := 84) (by decide) candidate12Orthogonal05BundledTail.unitCost
      nineteenNaturalUnitGuard candidate12Orthogonal05BundledUnitPackedOffset (v :=
      candidate12Orthogonal05BundledUnitPackedV) (target :=
      candidate12Orthogonal05BundledUnitPackedN) (edge :=
      candidate12Orthogonal05BundledUnitPackedE) (step :=
      candidate12Orthogonal05BundledUnitPackedS) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) candidate12Orthogonal05BundledUnitPackedCover n hn
      hg hb

open BitPlane

private def candidate12Orthogonal05BundledMultiplePackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -5, -1, -3, 3⟩

/-- Chunk 0 of the table `candidate12Orthogonal05BundledMultiplePackedV`. -/
private def candidate12Orthogonal05BundledMultiplePackedVChunk0 : Signed :=
  ⟨[freelyPackedNat%[
      0x59c200143a6de02313bed0440217d327202c714b021b642e3b52e8c9,
      0x2f4252254a25b22f1c30ca95d46a24b5f6ba314b12e43dc73695cd369201ea49,
      0xe2a06ac6822c9cb3c449826140845179966419a0b8a434fdb224accd404af67a
    ],
        freelyPackedNat%[
            0x1498f4434c321e87b39e6b0476e9bbda74d97396e34926cee238ce0cd,
            0xb7a0d63d6b315a2edef90c9919942ef21f1d3d9b454df95474a70b3805877ac8,
            0x0390f6c279084e06cc6ce6036504b833c7edd31ac6a90f0522310165a802b6ee
          ],
        freelyPackedNat%[
            0x113aa8e23667d78d3d1bfcbee94c5a6a483e9b945aea6a8b2433a5984,
            0xf8449692da961d76727f9755312230f0342edc9e02bfb19080e010d23dd77528,
            0xd224a80f285b8936a74bd789e7e6371283abc785c35ba48cc11d9f2568400188
          ],
        freelyPackedNat%[
            0x1a8b66bb23fc826aec7998c50256d62f8985b38c02097e6e039bd067,
            0x2258e2063289409c44a3d870a510b670810eed81fc4dd227c25b70873396b175,
            0x632c300a385966a4c61b86584efe56677574698dd739d7dddbd42dc4ba8114d0
          ],
        freelyPackedNat%[
            0x1585dc61b884d62c338552beed4cdd4512dcc0c89f96f0a5e06f04324,
            0x1a424e44e69e084a56c7beac441b988f298601bd5a681c098428d8e6b92b6d15,
            0xb9e44f1120c5f0a643590430496f4636031d993e24a40da14195bbeed122f500
          ],
        freelyPackedNat%[
            0x53ff88fff58db0301ea3ea5a88ba6b8c239e744070a9420d1a8a3180,
            0xae720ec52f1b470434777d18e27b88af09bd703a338472f9400bed0825016843,
            0x44ac07000254f2a7874a9ae14dde1d73466df73fffbafa7bf8083803b308b708
          ],
        freelyPackedNat%[
            0x929a06a3a6ada08828a3316308d11096e5def0e8f0ea6a912ac291ac,
            0xdb30af95bd1d179216bfbe3da0eb3ebf601bae5463fb67ebb69157df9a7fc73e,
            0x3256fcdf9d684d0aa82721178281700b600405120502084880001a051f003000
          ],
        freelyPackedNat%[
            0x108ece24ff7483873cf3d308556a19ca56811390f0ad450e1cd1508c3,
            0x84ac3019c922e045488802215c1021304b043780906305041256625121540828,
            0x4510908462005888c112a05800c0180a2044018000600c64c080100180088308
          ],
        freelyPackedNat%[
            0xa30305300010ca0030c20233e01e61188241c0200101801e30206020,
            0x0040c061f0047818820000c01a0081c002000007040c080000a700a00201f003,
            0x88060601808020030005400001006000108000180180010d000020062c003400
          ],
        freelyPackedNat%[
            0x200000000000000000000000000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]],
      [freelyPackedNat%[
          0x4001000000000000000000000000000000000000000000000000000,
          0x0000000000400000010000020000000000000000000000000800000000000000,
          0x0001002000000040008000001000008008000000000000000402400000040000
        ],
        freelyPackedNat%[
            0x4001000000004000000040001000000000000100000010000000410,
            0x0001000000400000000000020000400000400000000000000900000040000000,
            0x0000002000000000000000000000000008000000000000000000400000100800
          ],
        freelyPackedNat%[
            0x4040000000001000000000000000000010000000410,
            0x0001000000000000010000000000000000000000000000000100000000000000,
            0x0001000000000000008000001000000000000000000000000400401000000000
          ],
        freelyPackedNat%[
            0x4000000000001000000000000000000100000000000000000000400,
            0x0001000000000000000000000000400000400000000000000800000040000000,
            0x0000002000000000008000000000008000000000000000000400400000040000
          ],
        freelyPackedNat%[
            0x200000000000001000000000000000000000000000010,
            0x0000000000000000010000020000000000000000000000000000000000000000,
            0x0000002000000000008000001000008000000000000000000000400000000800
          ],
        freelyPackedNat%[
            0x4001000000000040000000001000000100000100000000000000400,
            0x0000000000400000000000000000000000000000000000000900000000000000,
            0x0001000000000040000000000000000000000000000000000000400000000800
          ],
        freelyPackedNat%[
            0x5000000040001000000000000100000010000000010,
            0x0000000000000000000000000000000000400000000000000000000000000000,
            0x0001000000000000000000000000000008000000000000000000401000000800
          ]]⟩

/-- Chunk 1 of the table `candidate12Orthogonal05BundledMultiplePackedV`. -/
private def candidate12Orthogonal05BundledMultiplePackedVChunk1 : Signed :=
  ⟨[freelyPackedNat%[
        0x10130680f349207cc000d2d083bd44040d084a610f54181c4e0a85710,
        0x503125c404980700a07c2180616450002141c6b299188008c1c800c044a08880,
        0x0200034066734321da1e18882618d204610202470441640a00c180b079300854
      ],
        freelyPackedNat%[
            0x100a0780e2e42000c0009e80003d84000d080a250f00025c8a0800118,
            0x7e0000440ec00204015c00927544004099e1b006904c800060c000c0c0018800,
            0x06000140663203414a96922024105141ec02004000414c8226f1800040502a5c
          ],
        freelyPackedNat%[
            0x14080400a1e03074c000d8d00395000401084a45060512540c008d500,
            0x403124000ec80720017021561544046021b0246001540001c8404840a0a98c80,
            0x0601036044105261009c928900181b842422000500402082227088b029702a08
          ],
        freelyPackedNat%[
            0x1192028000af005840000040019d500025025a040e0132644a028d200,
            0x621304000ac00702a860400061041020b5f173d09240100c51080800a0288080,
            0x040000606461d261c61290802080ca850d22400600010c8a0003480910502200
          ],
        freelyPackedNat%[
            0x1180050000423070800098c080bc100000085a4122143270c0080c310,
            0x580120000a4003248858600290601400306041b8024c00094080c0c004818880,
            0x000000204012d21194c012a914901b4461420204084004080262080128040200
          ],
        freelyPackedNat%[
            0x100038020a93000c0001440029c802405000a240d402a1800000d400,
            0x501000c00e100406004000044400052018a0f5ee0050100660c8084004800080,
            0x04000120601340505012080832008081a0020040004000020080080010000000
          ],
        freelyPackedNat%[
            0x4010080b0c22030000006c00295c024250200610450005c800201610,
            0x0431000004d004202900418200044440840001108a0080094900804040018000,
            0x00010000405050000000000102000000600200020440008a0000000011002200
          ],
        freelyPackedNat%[
            0x440010000820018c0000850811000200002000108000010000180018,
            0x2002010000000000010060000500400011c006000000000e0040800000800000,
            0x0001010000000000000680000200000048000004000000820000001030000000
          ],
        freelyPackedNat%[
            0x4000000000000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000400000000800
          ]],
      [freelyPackedNat%[
          0xa24187c0c1006830ee3002b7c420bc910f5250a508ac580118042867,
          0x808c4819810230d8468310280a91821a400c0800242324300412310f19464122,
          0x015eb09d1100200c20206516896300280211ac3823ba8100800813040683c183
        ],
        freelyPackedNat%[
            0xa24e07d0c0003803ec521283c40030892352180800a8183003040880,
            0x01889a22202230c850001429000b8a1842020000248045d00002363611467075,
            0xe8be9014890c200e0021044481672022120c3598931c8274010c1000068bd401
          ],
        freelyPackedNat%[
            0x3060000085800a9e002c5442290982f02092c080810311a460086,
            0x0080483b202638d91201042908982a94000c000020202800063622101b544214,
            0x40dc409580840888010101448824003a00098408210a1244500c330004099420
          ],
        freelyPackedNat%[
            0x800f86d0c008a021a2f0022704029d012c40408102a000110b0100c6,
            0x8088483b012060011403180000128a8e0208080020230c900636252100565323,
            0x88ea040a9000200c0100215288272430109081a8602a0140d1003506860195a0
          ],
        freelyPackedNat%[
            0x24001e0c10c280134c01204002284290240182900a8402210020004,
            0x00ccc0303024405952819021009a00854004000000034e20061331040a56330b,
            0x40a88884808c0c8001016404014220121000088852a290144904340086880000
          ],
        freelyPackedNat%[
            0x220d80a0000c4820c58002448020ac040d0a50a808844800054020c1,
            0x01c050120105e00012020a010018880242040000202200800421362c09044222,
            0x68ec040819840804002144404020000a00902088010601014000100086080400
          ],
        freelyPackedNat%[
            0x800303f0000488015912004244001020240a40880028180002460004,
            0x8100481080020080020082000290020042060801400100100212220003400040,
            0xc004108100000082010040400040200210800088000201000000100000001100
          ],
        freelyPackedNat%[
            0x8000820000004800a040100000000100014000200080000000000020,
            0x0040002000030040400010000800800000000000000200000001000003000003,
            0x0102000100000000000100100101000000000410008001408000020002001000
          ],
        freelyPackedNat%[
            0x100000000280000000000000000000001000000000,
            0x0000000000000000000000000000000000000000000000000004000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]]⟩

/-- Chunk 2 of the table `candidate12Orthogonal05BundledMultiplePackedV`. -/
private def candidate12Orthogonal05BundledMultiplePackedVChunk2 : Signed :=
  ⟨[freelyPackedNat%[
        0x2200000000410000000000000008000200000000000000092000002,
        0x0000822180010009000082022400200000000140000040400031041000000010,
        0xe02048000008000000108040c000100800041100080400120000200000000000
      ],
        freelyPackedNat%[
            0x20812000000a100000040200008008000000800000000080080010,
            0x1000000180010800008100022400000001000140400000300001000100000004,
            0x0400500000000004001040008000100000a14310080001020100000080000000
          ],
        freelyPackedNat%[
            0x1000000000008000000040200000000000004200000000000000000,
            0x0000000000000800000000000000000000000000000020080000000000020000,
            0x0000080000000000000080000000000000200200000000000000000000000000
          ]],
      [freelyPackedNat%[
          0x541e100d1a694003d116d07c000023300329c108060ec42141509048,
          0x294661820464e5b011004824102a040ddea2302a8a941187364cc82482000261,
          0x0a8121e485649d10250108bc188809d69c00008081d234e092264c080040366a
        ],
        freelyPackedNat%[
            0x104010210c10000020105000011c008820881c0440a44081100260004,
            0x041520120004c042000210088012040000000004124000808804402000002022,
            0x080804000020a0800004001108000800601004a8440300008000000009342408
          ],
        freelyPackedNat%[
            0x2008000000010000800004000010000000400000000000000,
            0x0000000000100000000000090000000400000000000010020000000000000000,
            0x0000000002000040008000100800000000000028100200000020000000080000
          ],
        freelyPackedNat%[
            0xc000000000000c000000000001000038000000000000000000000,
            0x000000000000008000000000000000001c001000000000000000000000000000,
            0x00000000000000000000001c0800000280000800100000000400800000000000
          ],
        freelyPackedNat%[
            0x2c00000000000000000002000010000000000000000020000,
            0x0000000000000000000000000000000000000000100000000800000000000000,
            0x00000000010000c0010000000000000100000800000100000400000000000000
          ],
        freelyPackedNat%[
            0x8000000000000000005000000000000000000000000000,
            0x0000000000000080000000010000000000000000000000000000000000000000,
            0x0000000002000000008000100000000100000000000200000000000000080000
          ]]⟩

private def candidate12Orthogonal05BundledMultiplePackedV : BitPlane.Vector :=
  ⟨candidate12Orthogonal05BundledMultiplePackedVChunk0,
   candidate12Orthogonal05BundledMultiplePackedVChunk1,
   candidate12Orthogonal05BundledMultiplePackedVChunk2,
    ⟨[],
      [freelyPackedNat%[
          0x1fff3fffc3f7fffff3fffffffffff87fffc7ffffffbfbfffffffdffff,
          0xffffffffffffff7ffffffffe7fffffffe3ffffffe7ffefffe7ffffffffffffff,
          0xfffffffffcff7f3ffe7fffe3f7fffffc7ffff7dfeffcfffffbff7ffffff3ffff
        ]]⟩⟩

private def candidate12Orthogonal05BundledMultiplePackedN : Words :=
  [freelyPackedNat%[
      0x1f40fffc00f7f0fdf3d03ffc3fde007e0fc7a07bcfbe21de003fe873c,
      0xf9fb0e7801ff8061f3cffb0f9f9ff6079fe7ffd8278f91fffb07fcf9cfe603c3,
      0xe1ffd839f01ffedc1fa7f56277f383d3fd17b7df9e0cd1f016ef7f383ffd3fad
    ],
    freelyPackedNat%[
        0xfffc07fff0bdffe0fffc07fffe1ffbff03fffd4307fffa1ffc7ffec3,
        0x06fffd87fe1fffffec30fffde061fffd7c1847ffff707e1f9ffffb0637fffebc,
        0x1e1ffff60fe1fdfff5f80e9ddbeffebf83e86e3f7ffbbe0ffd1afcffffafc073
      ],
    freelyPackedNat%[
        0x55596d296a955aabaaaa92d556b55694aaaaab55ab49554aa914aa55,
        0x93d6ab555552aaaaa555d6aad55452ab2aaaeab2aaa5554ad1aaa9aa9d4caa59,
        0x55554d5356ab2a7952d2a95742a8d59555ad536aaca964aaa6a8d68d55696aba
      ],
    freelyPackedNat%[
        0x9d8269f183d89cec323724d99939e4f83730cdd8dd986b8c8ca5b0a7,
        0xd29bca1a67db3253358b6434e6429b32533a4cdb34c9a9d31acb3d316988ccad,
        0x982669859cc94c4d9b63327b94c966e599ce9d8cf93186c3370ce769a64d8cdc
      ],
    freelyPackedNat%[
        0xbb652494a6f64a659466aa4b4b6b29b59a9259b5554f2ca5e52f6b92,
        0xbece5d352c8e97498ca5aa69ad0b469429689d8e8ad4a56949596c6b635ba4d8,
        0xbb52e35d4abda638bd3168a891bf531f4b455285556f13a6925e529c928465b5
      ],
    freelyPackedNat%[
        0x17b30e44c6e0cc9c37115a1f8c5071f93718e3cb126cd0a7c1da09db3,
        0x463ecc8b1dfe70269fb11eec1c9dc18ae4f08479b9cc329738c0eb1d5b279e4b,
        0x9689e713327fe3146b30ef19cc6d32a345cb87bc9b145e6e68154edbb1a21c3e
      ],
    freelyPackedNat%[
        0x100e3c443e13fc7e1cef398443ce083b10bfdfef0e824fde3bf22828d,
        0xc8fdc98303a1f11f93ac021603c5c7837c09fbe7a0bc01a09c381cfcf30780b8,
        0x6e5fff07061a9c33f2afec65e80b0cf33ec8e79cd707ae1e0f27bd478fccfc20
      ],
    freelyPackedNat%[
        0x56896956baa8656a95a92d56ab552ac55d2b5099b148b35529f45316,
        0x54a99151aad525cb26c9aba6cae96b2c494d2ab52d56cb3ab152aeaea24ad71d,
        0x4b72b59a58b3575542d54e370d4c5735a892fd291da5cb54b346558ad507a938
      ],
    freelyPackedNat%[
        0x64c249e4ccce864de6cdce1b3279b32792339f21c0713d860e0763d8,
        0x5f4ee19dccfe39ecc4f1b3390cf173cf918e0cc629e703ccbe64cf30ff8d181e,
        0x7c7b39e39fc398967d018fd80e7067ca301b0031e1c5fc68c37865f32607f1c0
      ],
    freelyPackedNat%[
        0x126751c91aad8a2faaf509a896b34eeb2416cb029bec17eb2d82fac88,
        0xfba2a0cf5a1515bbb189ee6145ee275fb4b41a6d442d06fa12d5ad6e215ab7ca,
        0xc5695486bdac489d3eeb50490d3ed0096859fb5404a7fad5bc002fe952f0ab08
      ],
    freelyPackedNat%[
        0x11a031bcc593861e760c3b9c4e50c61af3ce070197e3f018e381f9f47,
        0x006261bcc7ecf21883899d1ebc00e73fec7bc60304630ff9edcb90e020df8ff6,
        0x328713867f7fc7630000c0590cffcff4e720010c0467f63c7fffe0070e00a708
      ],
    freelyPackedNat%[
        0xa0898ad55defba9488612ad6b7b6ced4a130a011bebfbf34efe850a8,
        0xa43040ad6aeedbb336fe52a1491043afb6bbeb6a69b5f50d529522b1028ad7d4,
        0xbaea7afca250688a411560100ebe97f6b7bdfa69feba04a940804a15ab080a00
      ],
    freelyPackedNat%[
        0x19e7766330418698c982099ce6f6dde739cee6ff68180809218183098,
        0xa412219f27fdb7f77e77cd9ea4efd9601180210104630d0b52b36291225e4ffe,
        0x77feee7b9d2fa7753eecdfb6f18030021084010404620c64c0805a1499089908
      ],
    freelyPackedNat%[
        0x17dfcf9ccf3c71863471c4001e11c42108061e0308181818e383870b8,
        0xa472e1ff1ffb8feffdffbf7fe3ff3f1fec7fd8f8fb90f2f8ad8f1d8ede21c002,
        0x00060601800060030003c010038070027084011c05e20de3c0803a1387088708
      ],
    freelyPackedNat%[
        0x1fffffffffffff7fffffffffc1ee3bdef7f9e1fcf7e7e7e61c7c78f47,
        0x5b8d1e030000000000000000000001000000000000000008008700800201c002,
        0x00060601800060030007c010038070027084011c05e20defc0807a17bf08bf08
      ],
    freelyPackedNat%[
        0xa28a952aaa28aa94a8a2952aa9555294a151502841414155282850a8,
        0xa452a152551554544a8852a15510a450494412929225050d52d5a2d12355682b,
        0x451494852250488a4115605902c1580b58c605960140094a800050052a002a00
      ],
    freelyPackedNat%[
        0xc30306330c30c31830c3263331866318c26060308181818630306030,
        0x0060c06398061818830060c00600c060118023030446080e00e1c0e003807003,
        0x88070701c080700380018000030060006000001801800183000060060c000c00
      ],
    freelyPackedNat%[
        0xc0000000003c0180000000180000000001800000000,
        0x00000003e0006000000000001800018002000404000800000006000000018000,
        0x00000000000000000006000000000000000000000000000c0000000030003000
      ]]

private def candidate12Orthogonal05BundledMultiplePackedE : ℕ :=
  freelyPackedNat%[
      0x71c5cb9dd71c77ce5c71db9dfcefb9ce71b8f81c60e0e0ef9c1c385c,
      0x523970b9fe8bbe2e65c43970af8872f82de21bcbcb378687a97bf17891eafc15,
      0xe68bcbc2f1683c45e08bf02c81e0bc05bc6302cf02f106f7e0403d0bdf845f84
    ]

private def candidate12Orthogonal05BundledMultiplePackedS : List Bool :=
  [false, false, true, false, true, true, true, false, false, true, true, false, true,
    true, true]

/-- Chunk 0 of the table `candidate12Orthogonal05BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal05BundledMultiplePackedOffsetChunk0 (r : Fin 1596) : ℕ :=
  if r.val < 199 then
        (if r.val < 99 then
          (if r.val < 49 then
            (if r.val < 24 then
              (#[0, 0, 1, 2, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 6, 7, 14, 14, 14, 16, 16, 16,
                      17, 18] :
                    Array (ℕ)).getD
                r.val 0
            else
              (#[18, 18, 20, 20, 21, 21, 22, 22, 23, 23, 30, 35, 35, 35, 37, 37, 37, 37,
                      38, 38, 38, 38, 38, 39, 39] :
                    Array (ℕ)).getD
                (r.val - 24) 0)
          else
            (if r.val < 74 then
              (#[39, 39, 40, 42, 42, 47, 47, 47, 47, 47, 48, 49, 49, 49, 49, 49, 49, 50,
                      50, 51, 51, 52, 53, 54, 54] :
                    Array (ℕ)).getD
                (r.val - 49) 0
            else
              (#[54, 54, 56, 56, 56, 57, 58, 58, 58, 58, 58, 58, 59, 60, 60, 60, 61, 68,
                      73, 73, 73, 76, 76, 76, 77] :
                    Array (ℕ)).getD
                (r.val - 74) 0))
        else
          (if r.val < 149 then
            (if r.val < 124 then
              (#[78, 78, 78, 78, 78, 79, 79, 80, 82, 83, 83, 84, 89, 89, 89, 91, 91, 91,
                      91, 92, 92, 92, 92, 93, 94] :
                    Array (ℕ)).getD
                (r.val - 99) 0
            else
              (#[94, 94, 94, 95, 96, 96, 101, 102, 102, 102, 102, 102, 105, 105, 105, 105,
                      105, 105, 107, 108, 109, 109, 110, 111, 112] :
                    Array (ℕ)).getD
                (r.val - 124) 0)
          else
            (if r.val < 174 then
              (#[112, 112, 112, 115, 115, 115, 116, 117, 117, 117, 117, 117, 117, 117,
                      120, 120, 120, 121, 122, 127, 127, 130, 132, 132, 132] :
                    Array (ℕ)).getD
                (r.val - 149) 0
            else
              (#[133, 134, 134, 134, 134, 134, 135, 135, 136, 136, 137, 137, 138, 143,
                      143, 143, 145, 145, 145, 145, 146, 146, 146, 146, 146] :
                    Array (ℕ)).getD
                (r.val - 174) 0)))
      else
        (if r.val < 299 then
          (if r.val < 249 then
            (if r.val < 224 then
              (#[147, 147, 147, 147, 148, 149, 149, 154, 154, 154, 154, 154, 154, 155,
                      155, 155, 156, 156, 156, 157, 157, 158, 158, 159, 161] :
                    Array (ℕ)).getD
                (r.val - 199) 0
            else
              (#[162, 162, 162, 165, 167, 167, 167, 168, 169, 169, 169, 169, 169, 169,
                      169, 170, 170, 170, 171, 172, 179, 179, 179, 181, 181] :
                    Array (ℕ)).getD
                (r.val - 224) 0)
          else
            (if r.val < 274 then
              (#[181, 182, 183, 183, 183, 185, 185, 186, 186, 187, 187, 188, 188, 189,
                      194, 194, 194, 196, 196, 196, 196, 197, 197, 197, 197] :
                    Array (ℕ)).getD
                (r.val - 249) 0
            else
              (#[197, 198, 198, 198, 200, 201, 202, 202, 207, 207, 207, 207, 207, 207,
                      207, 207, 208, 208, 208, 208, 209, 209, 210, 210, 210] :
                    Array (ℕ)).getD
                (r.val - 274) 0))
        else
          (if r.val < 349 then
            (if r.val < 324 then
              (#[210, 211, 211, 211, 211, 213, 213, 213, 216, 216, 216, 216, 218, 218,
                      218, 218, 219, 219, 219, 219, 220, 225, 225, 225, 227] :
                    Array (ℕ)).getD
                (r.val - 299) 0
            else
              (#[227, 227, 227, 227, 227, 227, 227, 227, 228, 228, 229, 229, 229, 229,
                      230, 235, 235, 235, 237, 237, 237, 237, 237, 237, 237] :
                    Array (ℕ)).getD
                (r.val - 324) 0)
          else
            (if r.val < 374 then
              (#[237, 237, 238, 238, 238, 238, 238, 238, 238, 243, 243, 243, 243, 243,
                      243, 243, 243, 243, 243, 243, 243, 245, 245, 246, 246] :
                    Array (ℕ)).getD
                (r.val - 349) 0
            else
              (#[246, 246, 247, 247, 247, 247, 249, 249, 249, 249, 249, 249, 249, 249,
                      249, 249, 249, 252, 252, 252, 252, 253, 258, 258, 258] :
                    Array (ℕ)).getD
                (r.val - 374) 0)))

/-- Chunk 1 of the table `candidate12Orthogonal05BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal05BundledMultiplePackedOffsetChunk1 (r : Fin 1596) : ℕ :=
  if r.val < 598 then
        (if r.val < 498 then
          (if r.val < 448 then
            (if r.val < 423 then
              (#[260, 260, 260, 260, 262, 262, 262, 262, 262, 263, 263, 264, 264, 265,
                      265, 266, 273, 273, 273, 275, 275, 275, 275, 275] :
                    Array (ℕ)).getD
                (r.val - 399) 0
            else
              (#[275, 275, 275, 275, 277, 277, 277, 277, 277, 277, 277, 282, 282, 282,
                      282, 282, 282, 282, 282, 282, 282, 282, 282, 283, 283] :
                    Array (ℕ)).getD
                (r.val - 423) 0)
          else
            (if r.val < 473 then
              (#[284, 284, 284, 286, 287, 287, 287, 287, 289, 289, 289, 289, 289, 289,
                      289, 289, 289, 289, 289, 290, 290, 290, 290, 291, 296] :
                    Array (ℕ)).getD
                (r.val - 448) 0
            else
              (#[296, 296, 298, 298, 298, 298, 298, 298, 298, 298, 298, 299, 299, 300,
                      300, 300, 300, 307, 312, 312, 312, 314, 314, 314, 314] :
                    Array (ℕ)).getD
                (r.val - 473) 0))
        else
          (if r.val < 548 then
            (if r.val < 523 then
              (#[314, 314, 314, 314, 314, 315, 315, 315, 317, 317, 319, 319, 324, 324,
                      324, 324, 324, 324, 324, 324, 324, 324, 324, 324, 325] :
                    Array (ℕ)).getD
                (r.val - 498) 0
            else
              (#[325, 326, 326, 326, 326, 327, 327, 327, 327, 329, 329, 329, 332, 332,
                      332, 332, 332, 332, 332, 333, 334, 334, 334, 334, 335] :
                    Array (ℕ)).getD
                (r.val - 523) 0)
          else
            (if r.val < 573 then
              (#[340, 340, 340, 343, 343, 343, 343, 343, 343, 343, 343, 343, 344, 344,
                      347, 349, 349, 349, 350, 355, 355, 355, 357, 357, 357] :
                    Array (ℕ)).getD
                (r.val - 548) 0
            else
              (#[357, 357, 357, 357, 357, 357, 358, 358, 358, 358, 358, 358, 358, 363,
                      363, 363, 363, 363, 363, 366, 366, 366, 366, 366, 366] :
                    Array (ℕ)).getD
                (r.val - 573) 0)))
      else
        (if r.val < 698 then
          (if r.val < 648 then
            (if r.val < 623 then
              (#[367, 367, 368, 368, 368, 368, 369, 369, 369, 369, 371, 371, 371, 371,
                      371, 371, 371, 371, 371, 371, 371, 372, 372, 372, 372] :
                    Array (ℕ)).getD
                (r.val - 598) 0
            else
              (#[373, 378, 378, 381, 383, 383, 383, 383, 383, 383, 383, 383, 383, 384,
                      384, 385, 385, 386, 386, 387, 393, 393, 393, 395, 395] :
                    Array (ℕ)).getD
                (r.val - 623) 0)
          else
            (if r.val < 673 then
              (#[395, 395, 395, 395, 395, 395, 395, 396, 396, 396, 396, 396, 396, 396,
                      400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400] :
                    Array (ℕ)).getD
                (r.val - 648) 0
            else
              (#[400, 401, 401, 402, 402, 402, 402, 403, 403, 403, 403, 405, 405, 405,
                      405, 405, 405, 405, 405, 405, 405, 405, 406, 406, 406] :
                    Array (ℕ)).getD
                (r.val - 673) 0))
        else
          (if r.val < 748 then
            (if r.val < 723 then
              (#[406, 407, 413, 413, 413, 415, 415, 415, 415, 415, 415, 415, 417, 417,
                      418, 418, 419, 419, 419, 419, 420, 424, 424, 424, 426] :
                    Array (ℕ)).getD
                (r.val - 698) 0
            else
              (#[426, 426, 426, 426, 426, 426, 426, 426, 427, 427, 427, 427, 427, 427,
                      427, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431] :
                    Array (ℕ)).getD
                (r.val - 723) 0)
          else
            (if r.val < 773 then
              (#[431, 431, 432, 432, 433, 433, 433, 433, 434, 434, 434, 434, 436, 436,
                      436, 436, 436, 436, 436, 436, 436, 436, 436, 437, 437] :
                    Array (ℕ)).getD
                (r.val - 748) 0
            else
              (#[437, 437, 438, 442, 442, 442, 444, 444, 444, 444, 444, 444, 444, 444,
                      444, 445, 445, 448, 448, 448, 448, 449, 453, 453, 453] :
                    Array (ℕ)).getD
                (r.val - 773) 0)))

/-- Chunk 2 of the table `candidate12Orthogonal05BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal05BundledMultiplePackedOffsetChunk2 (r : Fin 1596) : ℕ :=
  if r.val < 997 then
        (if r.val < 897 then
          (if r.val < 847 then
            (if r.val < 822 then
              (#[455, 455, 455, 455, 455, 456, 456, 456, 456, 457, 457, 457, 457, 463,
                      463, 463, 467, 467, 467, 467, 467, 467, 467, 467] :
                    Array (ℕ)).getD
                (r.val - 798) 0
            else
              (#[467, 467, 467, 467, 469, 469, 470, 470, 470, 470, 471, 471, 471, 471,
                      473, 473, 473, 473, 473, 473, 473, 473, 473, 473, 473] :
                    Array (ℕ)).getD
                (r.val - 822) 0)
          else
            (if r.val < 872 then
              (#[482, 482, 482, 482, 483, 487, 487, 487, 489, 489, 489, 489, 489, 489,
                      489, 489, 489, 490, 490, 491, 491, 491, 491, 492, 496] :
                    Array (ℕ)).getD
                (r.val - 847) 0
            else
              (#[496, 496, 498, 498, 498, 498, 498, 498, 498, 498, 498, 499, 499, 499,
                      499, 499, 499, 499, 503, 503, 503, 503, 503, 503, 503] :
                    Array (ℕ)).getD
                (r.val - 872) 0))
        else
          (if r.val < 947 then
            (if r.val < 922 then
              (#[503, 503, 503, 503, 503, 504, 504, 505, 505, 505, 507, 508, 508, 508,
                      508, 510, 510, 510, 510, 512, 512, 512, 512, 512, 512] :
                    Array (ℕ)).getD
                (r.val - 897) 0
            else
              (#[512, 513, 513, 513, 513, 514, 518, 518, 518, 520, 520, 520, 520, 520,
                      520, 520, 520, 520, 521, 521, 522, 522, 522, 522, 523] :
                    Array (ℕ)).getD
                (r.val - 922) 0)
          else
            (if r.val < 972 then
              (#[527, 527, 527, 528, 528, 528, 528, 528, 528, 528, 528, 528, 529, 529,
                      529, 530, 530, 530, 530, 534, 534, 534, 534, 534, 534] :
                    Array (ℕ)).getD
                (r.val - 947) 0
            else
              (#[534, 534, 534, 534, 534, 534, 535, 535, 536, 536, 536, 536, 537, 537,
                      537, 537, 538, 538, 538, 542, 542, 542, 542, 542, 542] :
                    Array (ℕ)).getD
                (r.val - 972) 0)))
      else
        (if r.val < 1097 then
          (if r.val < 1047 then
            (if r.val < 1022 then
              (#[542, 542, 543, 543, 543, 543, 549, 553, 553, 553, 554, 554, 554, 554,
                      554, 554, 554, 554, 554, 555, 555, 556, 556, 556, 556] :
                    Array (ℕ)).getD
                (r.val - 997) 0
            else
              (#[557, 561, 561, 561, 562, 562, 562, 562, 562, 563, 563, 563, 563, 564,
                      564, 564, 564, 565, 565, 565, 569, 569, 569, 569, 569] :
                    Array (ℕ)).getD
                (r.val - 1022) 0)
          else
            (if r.val < 1072 then
              (#[569, 569, 569, 569, 569, 569, 569, 570, 571, 572, 572, 572, 572, 573,
                      573, 573, 573, 576, 576, 576, 576, 576, 576, 576, 576] :
                    Array (ℕ)).getD
                (r.val - 1047) 0
            else
              (#[576, 576, 576, 577, 577, 577, 577, 578, 582, 582, 582, 583, 583, 583,
                      583, 583, 583, 583, 583, 583, 584, 584, 585, 585, 586] :
                    Array (ℕ)).getD
                (r.val - 1072) 0))
        else
          (if r.val < 1147 then
            (if r.val < 1122 then
              (#[586, 587, 593, 593, 593, 594, 594, 594, 594, 594, 594, 594, 594, 594,
                      595, 595, 595, 595, 595, 595, 595, 599, 599, 599, 599] :
                    Array (ℕ)).getD
                (r.val - 1097) 0
            else
              (#[599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599, 599,
                      599, 599, 599, 602, 603, 603, 603, 603, 604, 604, 604] :
                    Array (ℕ)).getD
                (r.val - 1122) 0)
          else
            (if r.val < 1172 then
              (#[604, 604, 604, 604, 604, 604, 604, 604, 604, 608, 608, 608, 609, 609,
                      609, 609, 609, 609, 609, 609, 609, 609, 609, 609, 609] :
                    Array (ℕ)).getD
                (r.val - 1147) 0
            else
              (#[609, 609, 609, 613, 613, 613, 614, 614, 614, 614, 614, 614, 614, 614,
                      614, 614, 614, 614, 614, 614, 614, 614, 618, 618, 618] :
                    Array (ℕ)).getD
                (r.val - 1172) 0)))

/-- Chunk 3 of the table `candidate12Orthogonal05BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal05BundledMultiplePackedOffsetChunk3 (r : Fin 1596) : ℕ :=
  if r.val < 1396 then
        (if r.val < 1296 then
          (if r.val < 1246 then
            (if r.val < 1221 then
              (#[618, 618, 618, 618, 618, 618, 618, 618, 618, 618, 618, 618, 618, 618,
                      618, 618, 618, 618, 618, 619, 619, 619, 619, 619] :
                    Array (ℕ)).getD
                (r.val - 1197) 0
            else
              (#[619, 619, 623, 623, 623, 623, 623, 623, 623, 623, 629, 633, 633, 633,
                      634, 634, 634, 634, 634, 634, 634, 634, 634, 634, 634] :
                    Array (ℕ)).getD
                (r.val - 1221) 0)
          else
            (if r.val < 1271 then
              (#[642, 642, 642, 642, 642, 646, 646, 646, 647, 647, 647, 647, 647, 647,
                      647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 651] :
                    Array (ℕ)).getD
                (r.val - 1246) 0
            else
              (#[651, 651, 651, 651, 651, 651, 651, 651, 651, 651, 651, 651, 651, 651,
                      651, 651, 651, 651, 651, 651, 651, 654, 654, 654, 654] :
                    Array (ℕ)).getD
                (r.val - 1271) 0))
        else
          (if r.val < 1346 then
            (if r.val < 1321 then
              (#[654, 654, 654, 654, 654, 654, 654, 654, 654, 654, 654, 654, 658, 658,
                      658, 659, 659, 659, 659, 660, 660, 660, 660, 660, 660] :
                    Array (ℕ)).getD
                (r.val - 1296) 0
            else
              (#[660, 660, 660, 660, 660, 660, 664, 664, 664, 665, 665, 665, 665, 665,
                      665, 665, 665, 665, 666, 666, 666, 666, 666, 666, 666] :
                    Array (ℕ)).getD
                (r.val - 1321) 0)
          else
            (if r.val < 1371 then
              (#[670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670,
                      670, 670, 670, 670, 670, 670, 670, 672, 673, 673, 673] :
                    Array (ℕ)).getD
                (r.val - 1346) 0
            else
              (#[673, 673, 673, 673, 673, 673, 673, 673, 673, 673, 673, 673, 673, 677,
                      677, 677, 678, 678, 678, 678, 678, 678, 678, 678, 678] :
                    Array (ℕ)).getD
                (r.val - 1371) 0)))
      else
        (if r.val < 1496 then
          (if r.val < 1446 then
            (if r.val < 1421 then
              (#[678, 678, 678, 678, 678, 678, 684, 688, 688, 688, 689, 689, 689, 689,
                      689, 689, 689, 689, 689, 689, 689, 689, 689, 689, 690] :
                    Array (ℕ)).getD
                (r.val - 1396) 0
            else
              (#[690, 694, 694, 694, 694, 694, 694, 694, 694, 694, 694, 694, 694, 694,
                      694, 694, 694, 694, 694, 694, 694, 694, 694, 695, 695] :
                    Array (ℕ)).getD
                (r.val - 1421) 0)
          else
            (if r.val < 1471 then
              (#[695, 695, 695, 695, 695, 696, 696, 696, 696, 696, 696, 696, 696, 696,
                      700, 700, 700, 702, 702, 702, 702, 702, 702, 702, 702] :
                    Array (ℕ)).getD
                (r.val - 1446) 0
            else
              (#[702, 702, 702, 702, 706, 706, 706, 706, 710, 710, 710, 711, 711, 711,
                      711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711] :
                    Array (ℕ)).getD
                (r.val - 1471) 0))
        else
          (if r.val < 1546 then
            (if r.val < 1521 then
              (#[711, 711, 715, 715, 715, 715, 715, 715, 717, 717, 717, 717, 717, 717,
                      717, 717, 717, 717, 717, 717, 717, 717, 717, 717, 718] :
                    Array (ℕ)).getD
                (r.val - 1496) 0
            else
              (#[718, 718, 718, 718, 718, 718, 718, 718, 718, 718, 718, 718, 718, 718,
                      718, 722, 722, 724, 725, 725, 725, 725, 726, 726, 726] :
                    Array (ℕ)).getD
                (r.val - 1521) 0)
          else
            (if r.val < 1571 then
              (#[726, 726, 726, 726, 726, 726, 726, 726, 726, 730, 730, 730, 731, 731,
                      731, 731, 731, 731, 731, 731, 731, 732, 732, 732, 732] :
                    Array (ℕ)).getD
                (r.val - 1546) 0
            else
              (#[732, 732, 732, 736, 736, 736, 736, 736, 736, 736, 736, 736, 736, 736,
                      736, 736, 736, 736, 736, 736, 736, 736, 736, 736, 736] :
                    Array (ℕ)).getD
                (r.val - 1571) 0)))

private def candidate12Orthogonal05BundledMultiplePackedOffset (r : Fin 1596) : ℕ :=
  (if r.val < 798 then
    (if r.val < 399 then candidate12Orthogonal05BundledMultiplePackedOffsetChunk0 r else
      candidate12Orthogonal05BundledMultiplePackedOffsetChunk1 r) else
    (if r.val < 1197 then candidate12Orthogonal05BundledMultiplePackedOffsetChunk2 r else
      candidate12Orthogonal05BundledMultiplePackedOffsetChunk3 r))

private def candidate12Orthogonal05BundledMultiplePackedRow (r : Fin 1596) : Prop :=
  nineteenNaturalMultipleGuard r = true →
    rangeCheck 19 1596 (candidate12Orthogonal05BundledTail.multipleCost r) r.val
        (candidate12Orthogonal05BundledMultiplePackedOffset r)
        candidate12Orthogonal05BundledMultiplePackedE
        candidate12Orthogonal05BundledMultiplePackedN =
      true

private instance (r : Fin 1596) :
    Decidable (candidate12Orthogonal05BundledMultiplePackedRow r) := by
  unfold candidate12Orthogonal05BundledMultiplePackedRow; infer_instance

private theorem candidate12Orthogonal05BundledMultiplePackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow02 :
    ∀ t : Fin 64,
      ∀ h : 128 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨128 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow03 :
    ∀ t : Fin 64,
      ∀ h : 192 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨192 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow04 :
    ∀ t : Fin 64,
      ∀ h : 256 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨256 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow05 :
    ∀ t : Fin 64,
      ∀ h : 320 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨320 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow06 :
    ∀ t : Fin 64,
      ∀ h : 384 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨384 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow07 :
    ∀ t : Fin 64,
      ∀ h : 448 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨448 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow08 :
    ∀ t : Fin 64,
      ∀ h : 512 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨512 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow09 :
    ∀ t : Fin 64,
      ∀ h : 576 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨576 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow10 :
    ∀ t : Fin 64,
      ∀ h : 640 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨640 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow11 :
    ∀ t : Fin 64,
      ∀ h : 704 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨704 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow12 :
    ∀ t : Fin 64,
      ∀ h : 768 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨768 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow13 :
    ∀ t : Fin 64,
      ∀ h : 832 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨832 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow14 :
    ∀ t : Fin 64,
      ∀ h : 896 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨896 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow15 :
    ∀ t : Fin 64,
      ∀ h : 960 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨960 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow16 :
    ∀ t : Fin 64,
      ∀ h : 1024 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨1024 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow17 :
    ∀ t : Fin 64,
      ∀ h : 1088 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨1088 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow18 :
    ∀ t : Fin 64,
      ∀ h : 1152 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨1152 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow19 :
    ∀ t : Fin 64,
      ∀ h : 1216 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨1216 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow20 :
    ∀ t : Fin 64,
      ∀ h : 1280 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨1280 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow21 :
    ∀ t : Fin 64,
      ∀ h : 1344 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨1344 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow22 :
    ∀ t : Fin 64,
      ∀ h : 1408 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨1408 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow23 :
    ∀ t : Fin 64,
      ∀ h : 1472 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨1472 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedRow24 :
    ∀ t : Fin 64,
      ∀ h : 1536 + t.val < 1596,
        candidate12Orthogonal05BundledMultiplePackedRow ⟨1536 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal05BundledMultiplePackedCover (r : Fin 1596) :
    candidate12Orthogonal05BundledMultiplePackedRow r :=
  by
  let b : Fin 25 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 25,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 1596,
          candidate12Orthogonal05BundledMultiplePackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12Orthogonal05BundledMultiplePackedRow00
    · exact candidate12Orthogonal05BundledMultiplePackedRow01
    · exact candidate12Orthogonal05BundledMultiplePackedRow02
    · exact candidate12Orthogonal05BundledMultiplePackedRow03
    · exact candidate12Orthogonal05BundledMultiplePackedRow04
    · exact candidate12Orthogonal05BundledMultiplePackedRow05
    · exact candidate12Orthogonal05BundledMultiplePackedRow06
    · exact candidate12Orthogonal05BundledMultiplePackedRow07
    · exact candidate12Orthogonal05BundledMultiplePackedRow08
    · exact candidate12Orthogonal05BundledMultiplePackedRow09
    · exact candidate12Orthogonal05BundledMultiplePackedRow10
    · exact candidate12Orthogonal05BundledMultiplePackedRow11
    · exact candidate12Orthogonal05BundledMultiplePackedRow12
    · exact candidate12Orthogonal05BundledMultiplePackedRow13
    · exact candidate12Orthogonal05BundledMultiplePackedRow14
    · exact candidate12Orthogonal05BundledMultiplePackedRow15
    · exact candidate12Orthogonal05BundledMultiplePackedRow16
    · exact candidate12Orthogonal05BundledMultiplePackedRow17
    · exact candidate12Orthogonal05BundledMultiplePackedRow18
    · exact candidate12Orthogonal05BundledMultiplePackedRow19
    · exact candidate12Orthogonal05BundledMultiplePackedRow20
    · exact candidate12Orthogonal05BundledMultiplePackedRow21
    · exact candidate12Orthogonal05BundledMultiplePackedRow22
    · exact candidate12Orthogonal05BundledMultiplePackedRow23
    · exact candidate12Orthogonal05BundledMultiplePackedRow24
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12Orthogonal05BundledMultiplePacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalMultipleGuard ⟨n % 1596, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12Orthogonal05BundledTail.multipleCost
          ⟨n % 1596, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12Orthogonal05BundledMatrix.toQuadraticForm' (19 * n) := by
  exact
    represents_scaled_initial (C := candidate12Orthogonal05BundledMultiplePackedCoeff)
      (s := 19) (P := 1596) (by decide) candidate12Orthogonal05BundledTail.multipleCost
      nineteenNaturalMultipleGuard candidate12Orthogonal05BundledMultiplePackedOffset
      (v := candidate12Orthogonal05BundledMultiplePackedV) (target :=
      candidate12Orthogonal05BundledMultiplePackedN) (edge :=
      candidate12Orthogonal05BundledMultiplePackedE) (step :=
      candidate12Orthogonal05BundledMultiplePackedS) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
      candidate12Orthogonal05BundledMultiplePackedCover n hn hg hb

theorem candidate12Orthogonal05Bundled_universal :
    Universal candidate12Orthogonal05BundledMatrix.toQuadraticForm' :=
  candidate12Orthogonal05BundledTail.universal_of_represented_initials
    candidate12Orthogonal05BundledUnitPacked_initial
    candidate12Orthogonal05BundledMultiplePacked_initial

theorem candidate12Orthogonal05Bundled_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate12Orthogonal05BundledMatrix.toQuadraticForm') :
    Universal Q := by
  apply universal_of_comp f
  rw [hf]
  exact candidate12Orthogonal05Bundled_universal

end Freely290
