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

/-! # Candidate 12 orthogonal 04 bundled

Finite checks and representation data for escalation candidate 12.
-/

@[expose] public section
namespace Freely290

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 04 bundled matrix. -/
def candidate12Orthogonal04BundledMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -5], ![0, 2, -1, -3], ![0, 0, 3, 1], ![0, 0, 0, 10]]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 04 bundled unit masks.
-/
def candidate12Orthogonal04BundledUnitMasks : List ShiftMaskRow :=
  [⟨0, 0xaeeeeee6eeeea6ee6eaee⟩, ⟨1, 0x400000080000480080400⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 04 bundled unit. -/
def candidate12Orthogonal04BundledUnit (r : Fin 84) : ℕ :=
  ShiftMaskRow.select candidate12Orthogonal04BundledUnitMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 04 bundled multiple masks.
-/
def candidate12Orthogonal04BundledMultipleMasks : List ShiftMaskRow :=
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
          0xa002042042040,
          0x840800a002046002800844800a202042042840840800a002042042040842000a,
          0x002042042840804820a202042042840840800a002042042840040000a0020460,
          0x02840840800a002042042840840800a402042042840842800200600600284080,
          0x0820a002042042a40840800a002042042840042800a002042042800800820a00,
          0x2042042840840800a4020420420400408002006002042840844800a202042042,
          0xa40840800a4020420428408400002006002042800840800a002042042a408408
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x40080c00008020,
          0x2004060080c0000806020040600808000080202002060080c00008400200c020,
          0x080c2000802000040600c08000080202004060080c00008000200c060080c200,
          0x0802000040600c0c000080202000060080c000084202004020080c0000802020,
          0x04060080c000080202000040080c000084202004020080c00008060200406008,
          0x0c000080202006060080c000080202004060080c000080202004060080800008,
          0x0202004040080c00008000200c060080c2000802000040600c0c000080202006
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x20802,
          0x4000080000000064000400008000000002000040044800000000208204000080,
          0x0000000200004000080000000020000400048000000002002080000800000000,
          0x6000040000800002000200004004080000000020000400008000004006000040,
          0x0008000000002000040040000000000200028000080000000020000400008000,
          0x0200020000400008000000002080080000800000400200004000080000200020,
          0x0004000000000000020022400008000004002400040000800000000200004000
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x80000000000000,
          0x0000000000000000000020000000040000000000000000000000000000000004,
          0x0000000000000400000000000000000000000000000000000040000040000000,
          0x0000000000000000000000000000000000000000000000000800000000000000,
          0x0000000000000000000000a00000000000004000000000000000000060000000,
          0x0000000000000000000000000000040000080000000000000000000000400000,
          0x00000000a0000000000000000000c00000000000002000000000000000000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x800000000200000,
          0x0000800000000200004000080000000020000400008000000002000040000800,
          0x0000002000040000800000000200004000000000000020000000008000000002,
          0x0000400008000000002000040000800000000200000000080000000020000400,
          0x0080000000020000400000000000002000040000800000000204004000080000,
          0x0000200004000000000000020000400008000000002000040000800000000200,
          0x0040000c00000000200004000080000000020000400008000000002000040000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x4,
          0x0000000000000000000000000000000000000000000000000000000000000040,
          0x0000000000002000000000000000000000080000000000000400000000000000,
          0x0000020000000000000000000000000000000000004000004000000000000000,
          0x0000000000000000000008000000000000000000040000000000000000000000,
          0x0000000000000080000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000004020000000000000000000000
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x20000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000400000000000000000000000000000000000000000,
          4 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨14,
      freelyPackedNat%[
          0x4,
          3 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 04 bundled multiple. -/
def candidate12Orthogonal04BundledMultiple (r : Fin 1596) : ℕ :=
  ShiftMaskRow.select candidate12Orthogonal04BundledMultipleMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 04 bundled tail. -/
def candidate12Orthogonal04BundledTail :
    NineteenMultipleNaturalTailCertificate candidate12Orthogonal04BundledMatrix
    where
  coefficient := 265
  change := ![![1, 0, 0, 97], ![0, 1, 0, 7], ![0, 0, 1, 11], ![0, 0, 0, 38]]
  change_checked := by decide +kernel
  unitRows := candidate12Orthogonal04BundledUnit
  multipleRows := candidate12Orthogonal04BundledMultiple
  unit_checked :=
    nineteenMaskUnitBlock 265 candidate12Orthogonal04BundledUnitMasks (by decide +kernel)
      (by decide +kernel)
  multiple_checked :=
    nineteenMaskMultipleBlock 265 candidate12Orthogonal04BundledMultipleMasks
      (by decide +kernel) (by decide +kernel)

open BitPlane

private def candidate12Orthogonal04BundledUnitPackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -5, -1, -3, 1⟩

private def candidate12Orthogonal04BundledUnitPackedV : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[
      0x34000100220500dc7163b7cbf,
      0xc9c40084480e020142bfb22d40beedefbfdf4dfd96f113d65000000920827120
    ],
        freelyPackedNat%[
            0x292063fede898bc0a7c1228259,
            0x5d9c76272970abd814f273a4ca3714031b483125af221ad901865220195a5a52
          ],
        freelyPackedNat%[
            0x1a41b2c98c03fae8bb212112aa,
            0xdb8f6a6c5475f05ea58a3667b983e929b847f5e41815196e09328540edc12962
          ],
        freelyPackedNat%[
            0x2183c581fa59a0e89398dc80c0,
            0x130a90dd7615f90eedce937b8a1dfcee5c0941d3002a43f8e30214a9219c5614
          ],
        freelyPackedNat%[
            0x2135effe8288dd009fa1de7004,
            0x5e50aa9dbd22842e7a09b0ee21c03dedc089717bfff00bb701608709d2007560
          ],
        freelyPackedNat%[
            0x21a6ff3f706200089eafefeeeb,
            0xa0003afdff7e33510008b1bfbbfdc21000c1757aef8f500001e20fa8fbff8000
          ],
        freelyPackedNat%[
            0x1a480000000000056040000000,
            0x000044000000000000044c000000000000168a00000000000e1c600000000000
          ]],
      [freelyPackedNat%[
          0x20000000100,
          0x00200000000000000000000004000000002000000000a4000000000000000000
        ],
        freelyPackedNat%[
            0x10400000000000000,
            0x0000000000800000000000000400000000000000000004000000000600000001
          ],
        freelyPackedNat%[
            0x4000000010000000000000000,
            0x0000010000000000000000000400000000200000000080000000001200000008
          ],
        freelyPackedNat%[
            0x44000000010000020000000000,
            0x00200000000000000000000004000000002000000000a4000000000400000000
          ],
        freelyPackedNat%[
            0x40000000000000000000000100,
            0x0000000000800000000000000000000000200000000000000001000000000000
          ]]⟩,
    ⟨[freelyPackedNat%[
        0x44b128f05d3cba900000000000,
        0x0000bf6282d5ca8c85900000000000000000000000000000058191f60c20a898
      ],
        freelyPackedNat%[
            0xb12860493818864284001168,
            0x005829600054888c000140004a0024400c29300d20008140048111940c20a818
          ],
        freelyPackedNat%[
            0x403120004534320c00a0301034,
            0x00c011408055420c050a300862022c06b0216080902920c04581111604002010
          ],
        freelyPackedNat%[
            0xa108c00d0822088034100010,
            0x0080912282c14880000b22000e022c422080340950402640008100000c200008
          ],
        freelyPackedNat%[
            0x448100c00514000a0004301414,
            0x00203a600001c880800000010002010000a0040110602400008000a004000880
          ],
        freelyPackedNat%[
            0x44100000000000020010000100,
            0x0000810200800000000302004400000000480084000000000001905600000000
          ]],
      [freelyPackedNat%[
          0x3b4e970fa2c344600008000000,
          0x0000409d7d2a35737a6000400000000000000000000000000a7e6e09f3df5766
        ],
        freelyPackedNat%[
            0x104d209828200202049028a00,
            0x140000040d000100182401c080b99001000408100d12180d12484400024b5403
          ],
        freelyPackedNat%[
            0x2b0a820a228200212c424d0280,
            0x0702001c3028202328248172806010104100021206060000a86e2e00a2984222
          ],
        freelyPackedNat%[
            0x2a069206228101003c0a442202,
            0xc204009071020030024481d011e0d28002068b500c8658378072080030040044
          ],
        freelyPackedNat%[
            0xa40830422c104000140480281,
            0x45000000250021225000040201691280000080000304080802086009e1415700
          ],
        freelyPackedNat%[
            0x21061000800000011d0b018800,
            0x0000408148080400000081d490000000000000000010000008620a0000000000
          ]]⟩,
    ⟨[],
      [freelyPackedNat%[
          0x7c9fd72db5df2cf4fae1f6c36c,
          0xbe5bdb71a5907df6f04f4db2bbd13e5d69c1fa4e6daf5b69bc7bfbb6df6d86df
        ],
        freelyPackedNat%[
            0x3bfb25f66979dfcd6dbadd66b7,
            0xe3ed6df36876beff26ddbe9dad877bffb293cfeab3c96dbaedb73b9cfdb6cb7c
          ],
        freelyPackedNat%[
            0x5200842920020130104032803,
            0x50840016924b02000f202006402e80a2043414a10452040403c0044200021000
          ],
        freelyPackedNat%[
            0x1000440000000001000,
            0x0800001803000000000000000038000000080014000080000008804100402000
          ],
        freelyPackedNat%[
            0x80000000000000000,
            0x0000000000000000000000000000000000000000000080000000000100000000
          ],
        0x200000000000000000000000000000]⟩,
    ⟨[],
      [freelyPackedNat%[
          0x4000000001000008000100,
          0x0000000000000000400000400000000100000000000000001000000000000001
        ]]⟩⟩

private def candidate12Orthogonal04BundledUnitPackedN : Words :=
  [freelyPackedNat%[
      0xfffffffffff,
      0xffff000000000000000ffffffffffffffffffffffffffffff000000000000000
    ],
    freelyPackedNat%[
        0x7fffffffffffffffffffffffff,
        0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      ],
    freelyPackedNat%[
        0x2aaaaaaaaaaaaaa55555555555,
        0x5555aaaaaaaaaaaaaaa555555555555555aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
      ],
    freelyPackedNat%[
        0x4cccccccccccccc66666666666,
        0x6666ccccccccccccccc999999999999999ccccccccccccccc333333333333333
      ],
    freelyPackedNat%[
        0x5a5a5a5a5a5a5a5d2d2d2d2d2d,
        0x2d2da5a5a5a5a5a5a5ab4b4b4b4b4b4b4b5a5a5a5a5a5a5a5696969696969696
      ],
    freelyPackedNat%[
        0x136c936c936c936649b649b649,
        0xb649c936c936c936c93d926d926d926d92936c936c936c936b24db24db24db24
      ],
    freelyPackedNat%[
        0x4925b6da4925b6d2db6d2492db,
        0x6d24a4925b6da4925b6b4924b6db4924b6b6da4925b6da49296db692496db692
      ],
    freelyPackedNat%[
        0x124924936db6db6b6db6492492,
        0x49b636db6db6c92492426db6db6d92492424936db6db6c92424924db6db6db24
      ],
    freelyPackedNat%[
        0x638e38e38e38e38c71c78e38e3,
        0x8e38c71c71c70e38e38c71c71c71e38e38c71c71c71c70e38c71c71c71c71c38
      ],
    freelyPackedNat%[
        0x7c0fc0fc0fc0fc0f81f80fc0fc,
        0x0fc0f81f81f80fc0fc0f81f81f81fc0fc0f81f81f81f80fc0f81f81f81f81fc0
      ],
    freelyPackedNat%[
        0xfff000fff000001fff000ff,
        0xf000001ffe000fff000001ffe001fff000001ffe001fff000001ffe001ffe000
      ],
    freelyPackedNat%[
        0xffffff000000001ffffff00,
        0x0000001ffffff000000001fffffe000000001fffffe000000001fffffe000000
      ],
    freelyPackedNat%[
        0x7ff000000000000ffe00000000,
        0x0000ffe000000000000ffe000000000000ffe000000000000ffe000000000000
      ]]

private def candidate12Orthogonal04BundledUnitPackedE : ℕ :=
  freelyPackedNat%[
      0x3ffffffffffffff7ffffffffff,
      0xffff7ffffffffffffff7ffffffffffffff7ffffffffffffff7ffffffffffffff
    ]

private def candidate12Orthogonal04BundledUnitPackedS : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate12Orthogonal04BundledUnitPackedOffset (r : Fin 84) : ℕ :=
  (if r.val < 42 then
    (if r.val < 21 then
      (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 60, 60, 60, 60, 60, 60, 60, 60, 120] :
            Array (ℕ)).getD
        r.val 0
    else
      (#[120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 120, 180, 180, 180, 240, 240,
              240, 240, 240, 240, 240] :
            Array (ℕ)).getD
        (r.val - 21) 0)
  else
    (if r.val < 63 then
      (#[240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 240, 300, 300,
              300, 300, 300, 300, 300] :
            Array (ℕ)).getD
        (r.val - 42) 0
    else
      (#[300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300, 300,
              300, 300, 300, 300, 359] :
            Array (ℕ)).getD
        (r.val - 63) 0))

private def candidate12Orthogonal04BundledUnitPackedRow (r : Fin 84) : Prop :=
  nineteenNaturalUnitGuard r = true →
    rangeCheck 1 84 (candidate12Orthogonal04BundledTail.unitCost r) r.val
        (candidate12Orthogonal04BundledUnitPackedOffset r)
        candidate12Orthogonal04BundledUnitPackedE
        candidate12Orthogonal04BundledUnitPackedN =
      true

private instance (r : Fin 84) :
    Decidable (candidate12Orthogonal04BundledUnitPackedRow r) := by
  unfold candidate12Orthogonal04BundledUnitPackedRow; infer_instance

private theorem candidate12Orthogonal04BundledUnitPackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 84, candidate12Orthogonal04BundledUnitPackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledUnitPackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 84,
        candidate12Orthogonal04BundledUnitPackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledUnitPackedCover (r : Fin 84) :
    candidate12Orthogonal04BundledUnitPackedRow r :=
  by
  let b : Fin 2 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 2,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 84,
          candidate12Orthogonal04BundledUnitPackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12Orthogonal04BundledUnitPackedRow00
    · exact candidate12Orthogonal04BundledUnitPackedRow01
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12Orthogonal04BundledUnitPacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalUnitGuard ⟨n % 84, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12Orthogonal04BundledTail.unitCost ⟨n % 84, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12Orthogonal04BundledMatrix.toQuadraticForm' (1 * n) := by
  exact
    represents_scaled_initial (C := candidate12Orthogonal04BundledUnitPackedCoeff) (s :=
      1) (P := 84) (by decide) candidate12Orthogonal04BundledTail.unitCost
      nineteenNaturalUnitGuard candidate12Orthogonal04BundledUnitPackedOffset (v :=
      candidate12Orthogonal04BundledUnitPackedV) (target :=
      candidate12Orthogonal04BundledUnitPackedN) (edge :=
      candidate12Orthogonal04BundledUnitPackedE) (step :=
      candidate12Orthogonal04BundledUnitPackedS) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) candidate12Orthogonal04BundledUnitPackedCover n hn
      hg hb

open BitPlane

private def candidate12Orthogonal04BundledMultiplePackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -5, -1, -3, 1⟩

/-- Chunk 0 of the table `candidate12Orthogonal04BundledMultiplePackedV`. -/
private def candidate12Orthogonal04BundledMultiplePackedVChunk0 : Signed :=
  ⟨[freelyPackedNat%[
      0x36c456103b354f5e1c7fe054081fe1be9a3717356302e44cb2c31,
      0x6151ceab503f7364ef40237850bc32f93fd7a7382ca0913631453cda93d2792d,
      0xd26348f68154036465898063e012010fb7f4a2cedf62928cd95b11c518670993
    ],
        freelyPackedNat%[
            0x3854efbe19fad39fe44fb9471b98adf7015bee6c463b93cdb6c99,
            0x3f75a0b7daf442ec6a9e5bffb44bb24bfec5467d71cdbe4c67ea9714bab94531,
            0x11bfa7b86e25fdff8599da51c2e61a0a53f42a48493fc6af748f16e8e6724efe
          ],
        freelyPackedNat%[
            0x3cff38131040659cc57e71bf1f7561f292c1cf55dde7068ce8f36,
            0xbb89424e3136c26fdcfce5f3d39c306dd6552958249c319e2420fb1c3470612d,
            0xcf09f81d4817dfb48c1d6d506ab44b9cbda5f61e009dcfe1d43f24a329411ee0
          ],
        freelyPackedNat%[
            0x34f888024b870d5951561c8b9c9641381d3fce34401b43252f823,
            0x745e166d5e682706ffd3813d53fdc1cee0e6e9311a6e37f13bcc90c828a0e028,
            0x9dcc49c84d179bc6a70490b238837d1257492a2b89e9069b62775d62b21a3cb8
          ],
        freelyPackedNat%[
            0x1afd52ac6c23b39248417b9eb6709485ace840437e8d7e6d03300,
            0x11dc57df5bfe3765f4c7170885ef563c5217324fd32ef82e7c1096c430d8605f,
            0x51f50b11b46301c4a3059092f2815ad7e99cc0dbd718405341c70b23fb754b40
          ],
        freelyPackedNat%[
            0x37e055ff3b5c7e753c88e6e591c5acd021125c696e0ce4a9c732d,
            0x09a0c30fd5bbb6acacc693b24b2fe3e3be40d468c879b74b52bcb85f05459a08,
            0x05089888164307862a059432c0a32655eddde2ef57fbd9dce69b2a9c00101e40
          ],
        freelyPackedNat%[
            0x2aa0a32212281ad51450a72fb046e0d752845624d44f07e9917b4,
            0x28d8d3cad5af272fb7fec32f8707b636ded55b158bd5dfed67ed29938faf7737,
            0x98d7e471eb12fd3840984b073460828008402113001048d14121060005101400
          ],
        freelyPackedNat%[
            0xf013f3c75ce9761fd9f39561f75b16b9ce4a54689d058d0bc856,
            0xee132413224c4050d18207cfe4a8050508810601520a180270d10740a2020240,
            0x093ac14213434640a20012073a3002c80108111a010600384410000003000640
          ],
        freelyPackedNat%[
            0x20a640c3083060860060c43820820c7c631a18780001810400008,
            0x1060181c0870818103f9f907f8401018012208060420e0100102400010301c00,
            0xc0000204040400010c006000400001000e002800001800c180c0180004001800
          ],
        freelyPackedNat%[
            0x3fffce00000000000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]],
      [freelyPackedNat%[
          0x200000000000200000000800000000200000,
          0x0000000000000800000000000000000000000080000000000000002040000080,
          0x0000000000880000106200000000000000020000200020000000800000008000
        ],
        freelyPackedNat%[
            0x40000000000000800000000000000,
            0x0000000000000000000000000000000000000080000000008000000040000000,
            0x0000000000000000000000000108000000020000000000000000000000000000
          ],
        freelyPackedNat%[
            0x200000040000000000000000000000200000,
            0x0000000000000800000000000000080000000000000000008000000000000000,
            0x0000000000000000002200080000000000020000200000000000800000800000
          ],
        freelyPackedNat%[
            0x800000000200000000000200000000800000000200000,
            0x0000000000000000000000000000000000000000000000008000000040000080,
            0x0000000000800000004200000000000000000000000000000000800000008000
          ],
        freelyPackedNat%[
            0x200000000800000000000000,
            0x0000000000000000000000000000080000000080000000000000000000000000,
            0x0000000000080000000200080100000000020000000020000000000000000000
          ],
        freelyPackedNat%[
            0x200000,
            0x0000000000000000000000000000000000000080000000000000000040000080,
            0x0000000000000000100000080100000000000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x800000000000000000000000000000000000000200000,
            0x0000000000000000000000000000080000000000000000000000000000000000,
            0x0000000000000000000000080000000000000000000000000000000000800000
          ]]⟩

/-- Chunk 1 of the table `candidate12Orthogonal04BundledMultiplePackedV`. -/
private def candidate12Orthogonal04BundledMultiplePackedVChunk1 : Signed :=
  ⟨[freelyPackedNat%[
        0x119a101c480010000000881530000304200c010156802014d280,
        0x000c0010cf0a000a81442001000088034028000001118008f8018004200a8200,
        0x250014084a20048a4a8404880b0c3aa0000014100000c52ca4a04413c1900408
      ],
        freelyPackedNat%[
            0x1c00081d021004940110080400d50301200c2b0150e404e0d2c1,
            0x210c0c23cf0b04208b5824060000a082002c008041114020d013000c02480200,
            0x0130040050c8048210660418030631093062141008a0a588b146c42340020400
          ],
        freelyPackedNat%[
            0x288a301c0a8400a820200854028001102014024644c04d544201,
            0x218088240a1a10008126221f002a8801a9ac2020013000004400042060821a94,
            0x0208142812000096504204c00a0a3b02a01106102800518c28a1412100b40000
          ],
        freelyPackedNat%[
            0x98a5800401000a00100024010452a142810084b506047e0e041,
            0x00080c170d000808803c070e10088802480800a02101400890039004a0480810,
            0x26081082028c008e98040448030c1aab20430400080014003986110040120400
          ],
        freelyPackedNat%[
            0x140a2c0c0090042020300a75004000140854035664e462b45200,
            0x008448a00c10080a824a231b02182001491400a0011090086480000820008b20,
            0x0208002010ec00020823040088023b8a00000410080000009da2448001108000
          ],
        freelyPackedNat%[
            0x492180848000088210000551080280100000809022420e04000,
            0x00088083880900020014040c002000010c1000204000c0002090940c00488300,
            0x0620108802ac0600902000c00a0c03a830621410200020a021c1108001100000
          ],
        freelyPackedNat%[
            0x1008820004004048020000a000004030000002912220008e42081,
            0x01040420020018004a580504101008800418200020000028c800002040081980,
            0x0010040200000600000000000200020020000400000040002100108000000000
          ],
        freelyPackedNat%[
            0x10888300900100000000000001050200000500003000000b08000,
            0x200000000400000002220310000008002c000080001000200000040020000000,
            0x2020040000000000004000000100000000001000000000200122040000800000
          ],
        freelyPackedNat%[
            0x500000000000000000000000080000000000000000000000000,
            0x0000000000000000000402180000000000000000000000000000000000000000,
            0x0000000000000000000000080000000000000000000000000000000000000000
          ]],
      [freelyPackedNat%[
          0x8220812005432a001807710a4100c4aa4282800089108002090e,
          0x9420114820a48080208010a0e041451010004854140e0ec102280b000c100443,
          0x08844b11240010010010080474a1c44007840963931d080200000a0816082b06
        ],
        freelyPackedNat%[
            0x2658280a4682b0016c10082c02a004ad001d480081b800a041e,
            0x4e033348302403d1040180602501172c10039f5886802617034c20011d352008,
            0xd8400810250210000508aa00443044544f0c4061405f0212001820040e482b33
          ],
        freelyPackedNat%[
            0x24045812010682101084525004d00906847800480801090090522,
            0x500231400004c0c4148050206085141c0202c50514ca0c0103002ad20c114403,
            0x8006424024031040211058036421c0000400a1864111084342100848000120c4
          ],
        freelyPackedNat%[
            0x2804180a0256be34288c6758acc0804e244228420080a00020806,
            0x0a30010030e04094348088c04045417c004341141c8201d30068488001142441,
            0x888328540011d9610418c9007001c4104688288a161f08030010004024006250
          ],
        freelyPackedNat%[
            0x802400003522c041824c65800820d002020210808008800b083e,
            0x54431000202042551000d86029c450480201d24f8a080a02020c20d00c016002,
            0x88066a5400012840211860200460000006800182c15c08424010204018081240
          ],
        freelyPackedNat%[
            0x2004180c02002c3411688000a8d28008011200000080310010418,
            0x086010480000010104011880a880041c120258050a080303010048c001000003,
            0x1040ea05001020600100c225400044440200012c000e0a010000000002001800
          ],
        freelyPackedNat%[
            0x200208022a02a8101984661000800d0228003d400001200090538,
            0x804013000080a18000814000c080544002028558008c00860000024010300008,
            0xc002000401014040240000042000004009000802001a08400010000006000800
          ],
        freelyPackedNat%[
            0x80400000010002018200300a8020802000000000800010010010,
            0x0000000000204040008110000080010002000400140200000000220008000440,
            0x00008100000201000000000670300000040020010004000100000a0006000000
          ],
        freelyPackedNat%[
            0x200000000000000000000000000000001800000000000000000,
            0x0000000000000000000180000000000000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]]⟩

/-- Chunk 2 of the table `candidate12Orthogonal04BundledMultiplePackedV`. -/
private def candidate12Orthogonal04BundledMultiplePackedVChunk2 : Signed :=
  ⟨[freelyPackedNat%[
        0x100200008400001000000000000080000000000000000810,
        0x040000000000004000000000000000400c000000040000000080000000000008,
        0x0000000080000000000000000000000004000004010000008000000000000010
      ],
        freelyPackedNat%[
            0x20100040000400000000020002000080000240000000040050,
            0x0000000000000000000186180000000004000001000000000080000000000200,
            0x08a0000004000000000000040000008000000010001800008000000000000000
          ],
        freelyPackedNat%[
            0x1000000000000000000000000000000000,
            0x0000000100000000000000000000000008000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]],
      [freelyPackedNat%[
          0x36c454f81a14c619ff7e787bc92fd3db133717c3a220f41eb2501,
          0x5bd3cef4806d7d34949e38a5afbc12b793d3a7ac69a0ed760c2edceb93fd39b5,
          0xd25f48f639d8037585e8d9339c13191ffbb3e2c96ea23a702f5f11c438471eeb
        ],
        freelyPackedNat%[
            0x8090c1740dc000604c0a704c2840c122440c900489c2bc00c12a,
            0xe10490823780a20d480041001003ec08607c580892540480f27001385c00ac45,
            0x2100be0c0267e8882b1020c851d9966200881a0010030d037000661a4474e004
          ],
        freelyPackedNat%[
            0x20300010010201000400000054140024800800180023000101200,
            0x0028004800120080036800424000000000400052002010000000102400004002,
            0x04000005000010005002020010210000000000011044880c0082000082000000
          ],
        freelyPackedNat%[
            0x8000100000100000080000000000040000042000000100,
            0x0000004000000000000000000000000000000010600000000000200000002080,
            0x0000000000000000000000001c01000000200002804000000000800100000000
          ],
        freelyPackedNat%[
            0x4100000000000000000000000000000040000000120,
            0x0000000000000000000000000000000000000000000000007000200040000000,
            0x0000000000000000300000002000000000400002800004000000800000000000
          ],
        freelyPackedNat%[
            0x80000000000080000000000000000000000000000,
            0x0000004000000000000000000000000000000000000000000000400000000000,
            0x0000000000000000000200003000000000400000000008000001000000000000
          ],
        freelyPackedNat%[
            0x40000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000,
            0x0000000000000000000000004000000000000000000000000000000000000000
          ]]⟩

private def candidate12Orthogonal04BundledMultiplePackedV : BitPlane.Vector :=
  ⟨candidate12Orthogonal04BundledMultiplePackedVChunk0,
   candidate12Orthogonal04BundledMultiplePackedVChunk1,
   candidate12Orthogonal04BundledMultiplePackedVChunk2,
    ⟨[],
      [freelyPackedNat%[
          0x3ffffff7ffbe7ffffeffffff3fffffffffffbfffff9dffffffedf,
          0xffffffbfffffffffffffffffffffffffffffffef9fffffff87ff8fff3fffdfff,
          0xffffffffffffffffcffdffff83feffffff9ffffc6fbff3fffffc7ffeffff7fff
        ]]⟩⟩

private def candidate12Orthogonal04BundledMultiplePackedN : Words :=
  [freelyPackedNat%[
      0x3ffffc0bfe81fcf81eff07c03e0fcf807c1fbf813e9bee0fdf6bf,
      0xc17ddfa02f81f9ee0400000000fddfe04ffbefe878bf03bf820477eeffc0bfee,
      0xffc317efc7f817ee3f7e84af83bee7efb072bfbc6c7f730209fbdfdecfdfa095
    ],
    freelyPackedNat%[
        0xfffbfc1fff83ffe17df83ffffff07fffe05ffec1e7fbffe0d7f,
        0x7f833f7ff07f07fbffffffffff033fbff0079fdfe7c0fe7f7ffff819ff7fe019,
        0xfc7cf8183feff819ffebfbd07c7b5ffd7fef4063dbffeefff7ffa035bffaff7b
      ],
    freelyPackedNat%[
        0x2955515154ead552aa56ad6a54a5555556b56aab9559495a9554a,
        0xd5aad5154ad544b6b6aaaaaaab5ad494aaaa95bacad655a92d49552996d6cad6,
        0xa4aaa52a32dadad69a27512556a852bb1adb6b5574aa2554a352ca51a57635da
      ],
    freelyPackedNat%[
        0x3299926646b11d6cace03e0ca4d999661f19ad321a6f907cf8592,
        0xda4b87e603e694d924cccccccd6c7906f330a93b0b24670db791e1b5db24f363,
        0xc90c3e4b5c9b649d1335e64998f290ddece24d8586ecc6993398ec99de44a6ec
      ],
    freelyPackedNat%[
        0x29b4452eedaacb2dda5592a5afab7452c94b7a698ab8b0d5b53a8,
        0xcade4ded59524e4f6da5a5a5a4da34f269559b46de92d3646cb4a36c7612492e,
        0x58996d26ca592db286f8d114ca527e4615c61b4f4a5a3c4a914a45bc22c88ddd
      ],
    freelyPackedNat%[
        0x2473c311e35a43ec27cb7e235f88f3ce40e7671884f38623ad9c7,
        0xfb439d5c97b02836fb9c639c62cbad9058cba829b932cc5f1997988ef2cd6773,
        0x35b8f48e9e408be24194b3ec3a49d9cd4c5246835479913a76c61caab1da5c5e
      ],
    freelyPackedNat%[
        0x1c0fcf043e79c41b9f47099f3d9830c1bbdf4106bc819a1063dfe,
        0xb8c4e3c38f70f21a1c7c1f83e03b3c31b83c3727e071c18380740788f143e0fb,
        0xf07b0c76f9d7878400e68b83867d17d1fc5c41e346471e05f9c5fc4fd01c8350
      ],
    freelyPackedNat%[
        0x2a5595a54bac96aaf46aaaea97229a9551758ad41752deaa95d14,
        0x93e86a7505db535eb2a9552ab5a35704dd51754d52199729a8b92d4ba629eac7,
        0x576e413b8d12bd43554751cad4919a9656e894f5996a57a95b69698ce570ea18
      ],
    freelyPackedNat%[
        0x309919c593f09bcb27f334f3d83cece61e661318181d1cc3261f8,
        0xdc8f6c79e9e362633f3199ccc6c387d8e1a24976045e19f1cec249f3f84e6cfb,
        0x684f763b09e4b605a9f861f31b21e317a700e71a1f8c17ce647271f0f980f3e0
      ],
    freelyPackedNat%[
        0x15b4bf588829ceaecc2c65e9497a552d4d0d0834b7a15fb94c1eb,
        0x08df8474f428c33c9294b4a5acabed15db6e8bfaad8a49d420512cbcaa659a43,
        0xd69ac579e345fab8abbfac094911fea02d48d2f6e11a5fa6db2e9480fb6f1640
      ],
    freelyPackedNat%[
        0xf7380c387e64269e3e0e3e7c7060c633cfcf80c8fff21871c1e7,
        0xc7401c73f3e73d0192738c639c6be2f2072207f9fbc5c63061d36bff65a00643,
        0x3fc53c800743f9fe580060073b31fe7fdcb7301201065f9e3f1df37f07000e40
      ],
    freelyPackedNat%[
        0x2a5a21610bf6efb5143042f557bb59b5d2890c2817bfbf3a77e14,
        0x2810087af5cbbfbf3ca5294ad7bc150525b3057aadd597e5cf7db5408a0a0b03,
        0x56d5bebdedfd4540a240320a5221fcb7d6b7dae4ffebe828a4511a8005901400
      ],
    freelyPackedNat%[
        0x25c99cdf781022630c1021d3cf76fbecce64fb9b700080890c00c,
        0x18300469f3a77f7f6d9364d9b397f2f2d36efc060430b01020d363409a1a1943,
        0x3fcf7dfbfcbcbcbe59bfedf6b6ee018002000812010648986533168004901240
      ],
    freelyPackedNat%[
        0x1fc77c3ce7cf9d18e38f1830010e081c421c1878300181871c01c,
        0x38701c67ff9ffefefc70e3c78f7fefeff0ddf3f9fbcf8fcf9e2c98bf45c5f8bc,
        0x00000400040404000800600e722003800e003812011e4879e4f30e8003900e40
      ],
    freelyPackedNat%[
        0x3f3fffffffffffffffffffcffef1f783bde3e787cffe7e70e3fe3,
        0xc78fe38000000000000fe03f8000000000000000000080000000000000001800,
        0x00000400040404000800600e722003800e003812011e48f9e5f31e8007901e40
      ],
    freelyPackedNat%[
        0x2aaaa2a2942952a51450a52aa94aaa5552951454a841414a94014,
        0x285014150a54414151554aaad4a815152a910a85522a282a51512540aa2a0d40,
        0xa92a414211414140a240320b5b3002c82b482d1b0014005140a2140005001400
      ],
    freelyPackedNat%[
        0x30ccc0c3183060c61860c60c31830c66630618183001818318018,
        0x306018060c1881818266733318c0181803220c06043030306182460030300e00,
        0xc0308604060606010c00400c600003000c0030000018006180c0180006001800
      ],
    freelyPackedNat%[
        0xf003000000000000000030000c0078001800600000000c00000,
        0x0000001800600000038783c3e00000000c0000000000c0000000000000001000,
        0x0000000000000000000000000000000000000000000000800100000000000000
      ],
    freelyPackedNat%[
        0x3f803fc0000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000
      ],
    freelyPackedNat%[
        0x3fffc000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000
      ]]

private def candidate12Orthogonal04BundledMultiplePackedE : ℕ :=
  freelyPackedNat%[
      0x1d7f71f1ce1cb9738e38739f5ce7d73fb9cf8e3e5c20e0e7ce00e,
      0x1c380e0f873e60e0e9fffffffe740e8e97d98743ab1d7c1d38e9b3a05d1d0fa0,
      0x749d63a30ba3a3a0d7203907bd9801e417a41e8d808f247cf2f98f4003c80f20
    ]

private def candidate12Orthogonal04BundledMultiplePackedS : List Bool :=
  [false, false, true, false, true, true, true, false, false, true, true, false, true,
    true, true]

/-- Chunk 0 of the table `candidate12Orthogonal04BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal04BundledMultiplePackedOffsetChunk0 (r : Fin 1596) : ℕ :=
  if r.val < 199 then
        (if r.val < 99 then
          (if r.val < 49 then
            (if r.val < 24 then
              (#[0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 7, 8, 8, 8, 13, 13, 13, 14,
                      15] :
                    Array (ℕ)).getD
                r.val 0
            else
              (#[15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 21, 22, 22, 22, 27, 27, 27, 27,
                      28, 28, 28, 28, 28, 29, 29] :
                    Array (ℕ)).getD
                (r.val - 24) 0)
          else
            (if r.val < 74 then
              (#[29, 29, 30, 31, 31, 32, 32, 32, 32, 32, 33, 34, 34, 34, 34, 34, 34, 35,
                      35, 36, 36, 37, 38, 40, 40] :
                    Array (ℕ)).getD
                (r.val - 49) 0
            else
              (#[40, 40, 45, 45, 45, 46, 47, 47, 47, 47, 47, 47, 50, 51, 51, 51, 57, 59,
                      60, 60, 60, 65, 65, 65, 66] :
                    Array (ℕ)).getD
                (r.val - 74) 0))
        else
          (if r.val < 149 then
            (if r.val < 124 then
              (#[72, 72, 72, 72, 72, 73, 73, 74, 76, 77, 77, 79, 80, 80, 80, 85, 85, 85,
                      85, 86, 86, 86, 86, 87, 89] :
                    Array (ℕ)).getD
                (r.val - 99) 0
            else
              (#[89, 89, 89, 90, 91, 91, 92, 93, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94,
                      95, 98, 101, 101, 102, 103, 105] :
                    Array (ℕ)).getD
                (r.val - 124) 0)
          else
            (if r.val < 174 then
              (#[105, 105, 105, 110, 110, 110, 111, 112, 112, 112, 112, 112, 112, 112,
                      113, 113, 113, 114, 116, 117, 117, 119, 124, 124, 124] :
                    Array (ℕ)).getD
                (r.val - 149) 0
            else
              (#[126, 127, 127, 127, 127, 127, 128, 128, 129, 129, 130, 130, 132, 133,
                      133, 133, 138, 138, 138, 138, 139, 139, 139, 139, 139] :
                    Array (ℕ)).getD
                (r.val - 174) 0)))
      else
        (if r.val < 299 then
          (if r.val < 249 then
            (if r.val < 224 then
              (#[140, 140, 140, 140, 141, 142, 142, 143, 143, 143, 143, 143, 143, 144,
                      144, 144, 145, 145, 145, 146, 146, 147, 147, 150, 151] :
                    Array (ℕ)).getD
                (r.val - 199) 0
            else
              (#[154, 154, 154, 159, 164, 164, 164, 165, 166, 166, 166, 166, 166, 166,
                      166, 167, 167, 167, 168, 170, 171, 171, 171, 175, 175] :
                    Array (ℕ)).getD
                (r.val - 224) 0)
          else
            (if r.val < 274 then
              (#[175, 176, 177, 177, 177, 178, 178, 179, 179, 180, 180, 181, 181, 183,
                      184, 184, 184, 188, 188, 188, 188, 188, 188, 188, 188] :
                    Array (ℕ)).getD
                (r.val - 249) 0
            else
              (#[188, 188, 188, 188, 190, 193, 194, 194, 194, 194, 194, 194, 194, 194,
                      195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 196] :
                    Array (ℕ)).getD
                (r.val - 274) 0))
        else
          (if r.val < 349 then
            (if r.val < 324 then
              (#[197, 199, 199, 199, 199, 203, 203, 203, 204, 204, 204, 204, 204, 204,
                      204, 204, 204, 204, 204, 205, 207, 207, 207, 207, 211] :
                    Array (ℕ)).getD
                (r.val - 299) 0
            else
              (#[211, 211, 212, 212, 212, 212, 212, 212, 212, 212, 212, 212, 213, 213,
                      215, 215, 215, 215, 219, 219, 219, 219, 219, 219, 219] :
                    Array (ℕ)).getD
                (r.val - 324) 0)
          else
            (if r.val < 374 then
              (#[219, 219, 221, 221, 221, 221, 222, 223, 223, 223, 223, 223, 223, 223,
                      223, 224, 224, 224, 224, 224, 224, 224, 224, 227, 227] :
                    Array (ℕ)).getD
                (r.val - 349) 0
            else
              (#[228, 229, 231, 231, 231, 231, 235, 235, 235, 236, 236, 236, 236, 236,
                      236, 236, 236, 236, 236, 236, 237, 240, 242, 242, 242] :
                    Array (ℕ)).getD
                (r.val - 374) 0)))

/-- Chunk 1 of the table `candidate12Orthogonal04BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal04BundledMultiplePackedOffsetChunk1 (r : Fin 1596) : ℕ :=
  if r.val < 598 then
        (if r.val < 498 then
          (if r.val < 448 then
            (if r.val < 423 then
              (#[246, 246, 246, 247, 247, 247, 247, 247, 247, 249, 249, 249, 249, 250,
                      250, 252, 252, 252, 252, 256, 256, 256, 256, 256] :
                    Array (ℕ)).getD
                (r.val - 399) 0
            else
              (#[256, 256, 256, 256, 256, 256, 256, 256, 257, 258, 258, 258, 258, 258,
                      258, 258, 258, 259, 259, 259, 259, 259, 259, 259, 259] :
                    Array (ℕ)).getD
                (r.val - 423) 0)
          else
            (if r.val < 473 then
              (#[259, 259, 260, 261, 263, 263, 263, 263, 269, 269, 270, 271, 271, 271,
                      271, 271, 271, 271, 271, 271, 271, 271, 272, 274, 274] :
                    Array (ℕ)).getD
                (r.val - 448) 0
            else
              (#[274, 274, 278, 278, 278, 279, 279, 279, 279, 279, 279, 279, 279, 279,
                      279, 280, 280, 282, 282, 282, 282, 286, 286, 286, 286] :
                    Array (ℕ)).getD
                (r.val - 473) 0))
        else
          (if r.val < 548 then
            (if r.val < 523 then
              (#[286, 286, 286, 286, 286, 286, 286, 286, 288, 289, 290, 290, 290, 290,
                      290, 290, 290, 290, 291, 291, 291, 291, 291, 291, 291] :
                    Array (ℕ)).getD
                (r.val - 498) 0
            else
              (#[291, 291, 291, 292, 293, 295, 295, 295, 295, 299, 299, 299, 300, 300,
                      300, 300, 300, 300, 300, 303, 306, 306, 306, 307, 309] :
                    Array (ℕ)).getD
                (r.val - 523) 0)
          else
            (if r.val < 573 then
              (#[309, 309, 309, 313, 313, 313, 314, 315, 315, 315, 315, 315, 315, 315,
                      315, 319, 320, 320, 322, 322, 322, 322, 326, 326, 326] :
                    Array (ℕ)).getD
                (r.val - 548) 0
            else
              (#[326, 326, 326, 326, 326, 326, 326, 326, 326, 326, 327, 328, 328, 328,
                      328, 328, 328, 328, 328, 329, 329, 329, 329, 329, 329] :
                    Array (ℕ)).getD
                (r.val - 573) 0)))
      else
        (if r.val < 698 then
          (if r.val < 648 then
            (if r.val < 623 then
              (#[329, 329, 329, 329, 330, 336, 338, 338, 338, 338, 342, 342, 342, 343,
                      343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 344] :
                    Array (ℕ)).getD
                (r.val - 598) 0
            else
              (#[347, 349, 349, 351, 355, 355, 355, 356, 356, 356, 356, 356, 357, 357,
                      357, 357, 357, 358, 358, 360, 360, 360, 360, 364, 364] :
                    Array (ℕ)).getD
                (r.val - 623) 0)
          else
            (if r.val < 673 then
              (#[364, 364, 364, 364, 364, 364, 364, 364, 364, 364, 364, 365, 366, 366,
                      366, 366, 366, 366, 366, 366, 367, 367, 367, 367, 367] :
                    Array (ℕ)).getD
                (r.val - 648) 0
            else
              (#[367, 367, 367, 367, 367, 370, 371, 374, 374, 374, 374, 380, 380, 380,
                      382, 382, 382, 382, 382, 382, 382, 382, 382, 382, 382] :
                    Array (ℕ)).getD
                (r.val - 673) 0))
        else
          (if r.val < 748 then
            (if r.val < 723 then
              (#[383, 385, 385, 385, 385, 389, 389, 389, 390, 390, 390, 390, 390, 390,
                      390, 390, 390, 390, 391, 391, 393, 393, 393, 393, 397] :
                    Array (ℕ)).getD
                (r.val - 698) 0
            else
              (#[397, 397, 397, 397, 397, 397, 397, 397, 397, 397, 397, 397, 398, 399,
                      399, 399, 399, 399, 399, 399, 399, 400, 400, 400, 400] :
                    Array (ℕ)).getD
                (r.val - 723) 0)
          else
            (if r.val < 773 then
              (#[400, 400, 400, 400, 400, 400, 401, 402, 404, 404, 404, 404, 408, 408,
                      408, 409, 409, 409, 409, 409, 409, 409, 409, 442, 442] :
                    Array (ℕ)).getD
                (r.val - 748) 0
            else
              (#[442, 443, 445, 445, 445, 445, 449, 449, 449, 450, 450, 450, 450, 450,
                      450, 450, 450, 450, 450, 451, 451, 452, 453, 453, 453] :
                    Array (ℕ)).getD
                (r.val - 773) 0)))

/-- Chunk 2 of the table `candidate12Orthogonal04BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal04BundledMultiplePackedOffsetChunk2 (r : Fin 1596) : ℕ :=
  if r.val < 997 then
        (if r.val < 897 then
          (if r.val < 847 then
            (if r.val < 822 then
              (#[457, 457, 457, 457, 457, 457, 457, 457, 457, 458, 458, 458, 458, 459,
                      460, 460, 460, 460, 460, 460, 460, 460, 461, 461] :
                    Array (ℕ)).getD
                (r.val - 798) 0
            else
              (#[461, 461, 461, 461, 461, 461, 464, 464, 465, 471, 472, 472, 472, 472,
                      476, 476, 476, 477, 477, 477, 477, 477, 477, 477, 477] :
                    Array (ℕ)).getD
                (r.val - 822) 0)
          else
            (if r.val < 872 then
              (#[477, 477, 477, 478, 479, 479, 479, 479, 485, 485, 485, 486, 486, 486,
                      486, 486, 487, 487, 487, 487, 487, 488, 488, 489, 489] :
                    Array (ℕ)).getD
                (r.val - 847) 0
            else
              (#[489, 489, 493, 493, 493, 493, 493, 493, 493, 493, 493, 493, 493, 493,
                      493, 494, 495, 495, 495, 495, 495, 495, 495, 495, 496] :
                    Array (ℕ)).getD
                (r.val - 872) 0))
        else
          (if r.val < 947 then
            (if r.val < 922 then
              (#[496, 496, 496, 496, 496, 496, 496, 496, 496, 497, 498, 499, 499, 499,
                      499, 503, 503, 503, 504, 504, 504, 504, 504, 504, 504] :
                    Array (ℕ)).getD
                (r.val - 897) 0
            else
              (#[504, 504, 504, 504, 505, 506, 506, 506, 506, 510, 510, 510, 511, 511,
                      511, 511, 511, 511, 511, 511, 511, 511, 512, 512, 513] :
                    Array (ℕ)).getD
                (r.val - 922) 0)
          else
            (if r.val < 972 then
              (#[513, 513, 513, 517, 517, 517, 517, 517, 517, 517, 517, 517, 517, 517,
                      517, 518, 519, 520, 520, 520, 520, 520, 520, 520, 521] :
                    Array (ℕ)).getD
                (r.val - 947) 0
            else
              (#[522, 522, 522, 522, 522, 522, 522, 522, 522, 522, 523, 524, 525, 525,
                      525, 525, 529, 529, 529, 530, 530, 530, 530, 530, 530] :
                    Array (ℕ)).getD
                (r.val - 972) 0)))
      else
        (if r.val < 1097 then
          (if r.val < 1047 then
            (if r.val < 1022 then
              (#[530, 530, 530, 530, 530, 536, 537, 537, 537, 537, 541, 541, 541, 542,
                      542, 542, 542, 542, 542, 542, 542, 542, 542, 543, 543] :
                    Array (ℕ)).getD
                (r.val - 997) 0
            else
              (#[544, 545, 545, 545, 549, 549, 549, 549, 549, 549, 549, 549, 550, 550,
                      550, 550, 550, 551, 552, 552, 552, 552, 552, 552, 552] :
                    Array (ℕ)).getD
                (r.val - 1022) 0)
          else
            (if r.val < 1072 then
              (#[552, 553, 553, 553, 553, 553, 553, 553, 555, 555, 555, 556, 557, 558,
                      558, 558, 558, 562, 562, 562, 562, 562, 562, 562, 562] :
                    Array (ℕ)).getD
                (r.val - 1047) 0
            else
              (#[562, 562, 562, 562, 562, 562, 562, 564, 565, 565, 565, 571, 571, 571,
                      572, 572, 572, 572, 572, 572, 572, 572, 572, 572, 572] :
                    Array (ℕ)).getD
                (r.val - 1072) 0))
        else
          (if r.val < 1147 then
            (if r.val < 1122 then
              (#[572, 573, 573, 573, 573, 577, 577, 577, 577, 577, 577, 577, 577, 577,
                      577, 577, 577, 577, 577, 577, 577, 577, 577, 577, 577] :
                    Array (ℕ)).getD
                (r.val - 1097) 0
            else
              (#[577, 577, 577, 577, 577, 577, 577, 577, 577, 577, 577, 577, 577, 577,
                      578, 578, 578, 579, 585, 585, 585, 585, 585, 585, 585] :
                    Array (ℕ)).getD
                (r.val - 1122) 0)
          else
            (if r.val < 1172 then
              (#[585, 585, 585, 585, 585, 585, 585, 585, 586, 586, 586, 586, 590, 590,
                      590, 590, 590, 590, 590, 590, 590, 590, 590, 590, 590] :
                    Array (ℕ)).getD
                (r.val - 1147) 0
            else
              (#[590, 590, 591, 591, 591, 591, 595, 595, 595, 595, 595, 595, 595, 595,
                      595, 595, 595, 595, 595, 603, 603, 603, 603, 603, 603] :
                    Array (ℕ)).getD
                (r.val - 1172) 0)))

/-- Chunk 3 of the table `candidate12Orthogonal04BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal04BundledMultiplePackedOffsetChunk3 (r : Fin 1596) : ℕ :=
  if r.val < 1396 then
        (if r.val < 1296 then
          (if r.val < 1246 then
            (if r.val < 1221 then
              (#[603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603,
                      603, 604, 604, 604, 604, 608, 608, 608, 608, 608] :
                    Array (ℕ)).getD
                (r.val - 1197) 0
            else
              (#[608, 608, 608, 608, 608, 608, 610, 610, 610, 616, 617, 617, 617, 617,
                      621, 621, 621, 621, 621, 621, 621, 621, 621, 621, 621] :
                    Array (ℕ)).getD
                (r.val - 1221) 0)
          else
            (if r.val < 1271 then
              (#[621, 621, 621, 621, 622, 622, 622, 622, 626, 626, 626, 626, 626, 626,
                      626, 626, 626, 626, 626, 626, 626, 626, 626, 626, 626] :
                    Array (ℕ)).getD
                (r.val - 1246) 0
            else
              (#[626, 626, 626, 626, 626, 626, 626, 626, 626, 626, 626, 626, 628, 628,
                      628, 628, 634, 635, 635, 635, 635, 639, 639, 639, 639] :
                    Array (ℕ)).getD
                (r.val - 1271) 0))
        else
          (if r.val < 1346 then
            (if r.val < 1321 then
              (#[639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 640, 640, 640,
                      640, 644, 644, 644, 645, 645, 645, 645, 645, 645, 646] :
                    Array (ℕ)).getD
                (r.val - 1296) 0
            else
              (#[646, 646, 646, 646, 646, 647, 647, 647, 647, 651, 651, 651, 651, 651,
                      651, 651, 651, 651, 651, 651, 651, 651, 651, 651, 651] :
                    Array (ℕ)).getD
                (r.val - 1321) 0)
          else
            (if r.val < 1371 then
              (#[651, 651, 651, 651, 651, 651, 651, 651, 651, 651, 651, 651, 651, 651,
                      651, 651, 651, 651, 652, 652, 652, 653, 657, 657, 657] :
                    Array (ℕ)).getD
                (r.val - 1346) 0
            else
              (#[658, 658, 658, 658, 658, 658, 658, 658, 658, 658, 658, 658, 659, 659,
                      659, 659, 663, 663, 663, 663, 663, 663, 663, 663, 663] :
                    Array (ℕ)).getD
                (r.val - 1371) 0)))
      else
        (if r.val < 1496 then
          (if r.val < 1446 then
            (if r.val < 1421 then
              (#[663, 663, 663, 663, 663, 663, 664, 664, 664, 664, 668, 668, 668, 668,
                      668, 668, 668, 668, 668, 668, 668, 668, 668, 670, 670] :
                    Array (ℕ)).getD
                (r.val - 1396) 0
            else
              (#[670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670,
                      670, 670, 670, 670, 670, 671, 671, 671, 671, 675, 675] :
                    Array (ℕ)).getD
                (r.val - 1421) 0)
          else
            (if r.val < 1471 then
              (#[675, 675, 675, 675, 675, 675, 675, 675, 677, 677, 677, 677, 677, 678,
                      678, 678, 678, 682, 682, 682, 682, 682, 682, 682, 682] :
                    Array (ℕ)).getD
                (r.val - 1446) 0
            else
              (#[682, 682, 682, 682, 683, 683, 683, 684, 685, 685, 685, 689, 689, 689,
                      689, 689, 689, 689, 689, 689, 689, 689, 689, 689, 689] :
                    Array (ℕ)).getD
                (r.val - 1471) 0))
        else
          (if r.val < 1546 then
            (if r.val < 1521 then
              (#[689, 689, 689, 689, 689, 689, 689, 689, 689, 689, 689, 689, 689, 689,
                      689, 689, 689, 689, 689, 689, 690, 690, 690, 690, 694] :
                    Array (ℕ)).getD
                (r.val - 1496) 0
            else
              (#[694, 694, 694, 694, 694, 694, 694, 694, 694, 694, 694, 694, 694, 694,
                      695, 695, 695, 696, 702, 702, 702, 702, 702, 702, 702] :
                    Array (ℕ)).getD
                (r.val - 1521) 0)
          else
            (if r.val < 1571 then
              (#[702, 702, 703, 703, 703, 703, 703, 703, 704, 704, 704, 704, 708, 708,
                      708, 708, 708, 708, 708, 708, 708, 708, 708, 708, 708] :
                    Array (ℕ)).getD
                (r.val - 1546) 0
            else
              (#[708, 708, 708, 708, 708, 708, 708, 708, 708, 708, 708, 708, 708, 708,
                      708, 708, 708, 708, 708, 716, 716, 718, 718, 718, 718] :
                    Array (ℕ)).getD
                (r.val - 1571) 0)))

private def candidate12Orthogonal04BundledMultiplePackedOffset (r : Fin 1596) : ℕ :=
  (if r.val < 798 then
    (if r.val < 399 then candidate12Orthogonal04BundledMultiplePackedOffsetChunk0 r else
      candidate12Orthogonal04BundledMultiplePackedOffsetChunk1 r) else
    (if r.val < 1197 then candidate12Orthogonal04BundledMultiplePackedOffsetChunk2 r else
      candidate12Orthogonal04BundledMultiplePackedOffsetChunk3 r))

private def candidate12Orthogonal04BundledMultiplePackedRow (r : Fin 1596) : Prop :=
  nineteenNaturalMultipleGuard r = true →
    rangeCheck 19 1596 (candidate12Orthogonal04BundledTail.multipleCost r) r.val
        (candidate12Orthogonal04BundledMultiplePackedOffset r)
        candidate12Orthogonal04BundledMultiplePackedE
        candidate12Orthogonal04BundledMultiplePackedN =
      true

private instance (r : Fin 1596) :
    Decidable (candidate12Orthogonal04BundledMultiplePackedRow r) := by
  unfold candidate12Orthogonal04BundledMultiplePackedRow; infer_instance

private theorem candidate12Orthogonal04BundledMultiplePackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow02 :
    ∀ t : Fin 64,
      ∀ h : 128 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨128 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow03 :
    ∀ t : Fin 64,
      ∀ h : 192 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨192 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow04 :
    ∀ t : Fin 64,
      ∀ h : 256 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨256 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow05 :
    ∀ t : Fin 64,
      ∀ h : 320 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨320 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow06 :
    ∀ t : Fin 64,
      ∀ h : 384 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨384 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow07 :
    ∀ t : Fin 64,
      ∀ h : 448 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨448 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow08 :
    ∀ t : Fin 64,
      ∀ h : 512 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨512 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow09 :
    ∀ t : Fin 64,
      ∀ h : 576 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨576 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow10 :
    ∀ t : Fin 64,
      ∀ h : 640 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨640 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow11 :
    ∀ t : Fin 64,
      ∀ h : 704 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨704 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow12 :
    ∀ t : Fin 64,
      ∀ h : 768 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨768 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow13 :
    ∀ t : Fin 64,
      ∀ h : 832 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨832 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow14 :
    ∀ t : Fin 64,
      ∀ h : 896 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨896 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow15 :
    ∀ t : Fin 64,
      ∀ h : 960 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨960 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow16 :
    ∀ t : Fin 64,
      ∀ h : 1024 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨1024 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow17 :
    ∀ t : Fin 64,
      ∀ h : 1088 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨1088 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow18 :
    ∀ t : Fin 64,
      ∀ h : 1152 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨1152 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow19 :
    ∀ t : Fin 64,
      ∀ h : 1216 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨1216 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow20 :
    ∀ t : Fin 64,
      ∀ h : 1280 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨1280 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow21 :
    ∀ t : Fin 64,
      ∀ h : 1344 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨1344 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow22 :
    ∀ t : Fin 64,
      ∀ h : 1408 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨1408 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow23 :
    ∀ t : Fin 64,
      ∀ h : 1472 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨1472 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedRow24 :
    ∀ t : Fin 64,
      ∀ h : 1536 + t.val < 1596,
        candidate12Orthogonal04BundledMultiplePackedRow ⟨1536 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal04BundledMultiplePackedCover (r : Fin 1596) :
    candidate12Orthogonal04BundledMultiplePackedRow r :=
  by
  let b : Fin 25 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 25,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 1596,
          candidate12Orthogonal04BundledMultiplePackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12Orthogonal04BundledMultiplePackedRow00
    · exact candidate12Orthogonal04BundledMultiplePackedRow01
    · exact candidate12Orthogonal04BundledMultiplePackedRow02
    · exact candidate12Orthogonal04BundledMultiplePackedRow03
    · exact candidate12Orthogonal04BundledMultiplePackedRow04
    · exact candidate12Orthogonal04BundledMultiplePackedRow05
    · exact candidate12Orthogonal04BundledMultiplePackedRow06
    · exact candidate12Orthogonal04BundledMultiplePackedRow07
    · exact candidate12Orthogonal04BundledMultiplePackedRow08
    · exact candidate12Orthogonal04BundledMultiplePackedRow09
    · exact candidate12Orthogonal04BundledMultiplePackedRow10
    · exact candidate12Orthogonal04BundledMultiplePackedRow11
    · exact candidate12Orthogonal04BundledMultiplePackedRow12
    · exact candidate12Orthogonal04BundledMultiplePackedRow13
    · exact candidate12Orthogonal04BundledMultiplePackedRow14
    · exact candidate12Orthogonal04BundledMultiplePackedRow15
    · exact candidate12Orthogonal04BundledMultiplePackedRow16
    · exact candidate12Orthogonal04BundledMultiplePackedRow17
    · exact candidate12Orthogonal04BundledMultiplePackedRow18
    · exact candidate12Orthogonal04BundledMultiplePackedRow19
    · exact candidate12Orthogonal04BundledMultiplePackedRow20
    · exact candidate12Orthogonal04BundledMultiplePackedRow21
    · exact candidate12Orthogonal04BundledMultiplePackedRow22
    · exact candidate12Orthogonal04BundledMultiplePackedRow23
    · exact candidate12Orthogonal04BundledMultiplePackedRow24
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12Orthogonal04BundledMultiplePacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalMultipleGuard ⟨n % 1596, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12Orthogonal04BundledTail.multipleCost
          ⟨n % 1596, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12Orthogonal04BundledMatrix.toQuadraticForm' (19 * n) := by
  exact
    represents_scaled_initial (C := candidate12Orthogonal04BundledMultiplePackedCoeff)
      (s := 19) (P := 1596) (by decide) candidate12Orthogonal04BundledTail.multipleCost
      nineteenNaturalMultipleGuard candidate12Orthogonal04BundledMultiplePackedOffset
      (v := candidate12Orthogonal04BundledMultiplePackedV) (target :=
      candidate12Orthogonal04BundledMultiplePackedN) (edge :=
      candidate12Orthogonal04BundledMultiplePackedE) (step :=
      candidate12Orthogonal04BundledMultiplePackedS) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
      candidate12Orthogonal04BundledMultiplePackedCover n hn hg hb

theorem candidate12Orthogonal04Bundled_universal :
    Universal candidate12Orthogonal04BundledMatrix.toQuadraticForm' :=
  candidate12Orthogonal04BundledTail.universal_of_represented_initials
    candidate12Orthogonal04BundledUnitPacked_initial
    candidate12Orthogonal04BundledMultiplePacked_initial

theorem candidate12Orthogonal04Bundled_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate12Orthogonal04BundledMatrix.toQuadraticForm') :
    Universal Q := by
  apply universal_of_comp f
  rw [hf]
  exact candidate12Orthogonal04Bundled_universal

end Freely290
