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

/-! # Candidate 12 orthogonal family 18 bundled

Finite checks and representation data for escalation candidate 12.
-/

@[expose] public section
namespace Freely290

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal family 18 bundled matrix.
-/
def candidate12OrthogonalFamily18BundledMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -4], ![0, 2, -1, -5], ![0, 0, 3, 6], ![0, 0, 0, 10]]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal family 18 bundled unit
masks.
-/
def candidate12OrthogonalFamily18BundledUnitMasks : List ShiftMaskRow :=
  [⟨0, 0xaeeeeee6eeeea6ee6eaee⟩, ⟨1, 0x400000080000480080400⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal family 18 bundled unit.
-/
def candidate12OrthogonalFamily18BundledUnit (r : Fin 84) : ℕ :=
  ShiftMaskRow.select candidate12OrthogonalFamily18BundledUnitMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal family 18 bundled multiple
masks.
-/
def candidate12OrthogonalFamily18BundledMultipleMasks : List ShiftMaskRow :=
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
          0xa2000400022800,
          0x40000aa00044402a80046000aa20044002a80044020aa000440022c0040000ae,
          0x00046002a80004000aa24044002a00044000a200040002a80044000ae0004640,
          0x2a80044000aa04044002a80044000a200040002ac00440002a00004402a80004,
          0x000aa00044002a00044000aa00044002ac0044000aa00044002a80006000aa00,
          0x044002a00044020aa000440022800400002a00004002a80044000aa20044002a,
          0x80044000aa00044002a800440002e00006002a80046000aa04044002a8004402
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x848080800200026,
          0x040484008080020002420048400808002000202004c400808000000242004840,
          0x0808002000242000a400808002000042004c0808080000002400048400808002,
          0x0002420048400808002000002004848080800200024000484008480020002420,
          0x00a40080800200020200480008080020002620048400808002000242000a4008,
          0x0800200024200480008080020002424048400848002000242004840080800200,
          0x0242004c40080800000026200484008480020002420048400808002000042004
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x2000048000,
          0xa000000002000040000000000000200004000080000000020000480008020000,
          0x002000040000c0400000020000400008000040002000040000a0000000020000,
          0x4000080000000020000000008000000402000040000a020080002400040000c0,
          0x0000000200004020080000400020000400008020000002000040000400000000,
          0x2000000000800004000200004800080000800024000400008040000002000000,
          0x2008000000402000040000800008000240004000000000000020000402008000
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x40000000,
          0x0000000000000004000800000000000000000000000000000000000000000000,
          0x0000000000000000000000000000820000000000004000000000000000000000,
          0x0000000000000002000400200000000000000000000000000000000000000000,
          0x0400000000000080000000000000000000000000000000000004000800400000,
          0x0200040800000000000000000000000000000000000000000000000000200040,
          0x0000000000000000000000000000000000000400080000000000000000000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x2000000,
          0x0008000000002000040004800000000200004000000000000020000400008000,
          0x0000020000400008000000002000040000000000000200004000080000000020,
          0x0004000080000000020000400008000000002000040000800000000200004000,
          0x0800000000200004000080000000020000000008000000002000040000800000,
          0x0002000040000800040000200004000080000000020000400008000000002000,
          0x0400000000000002000000000800000000200004000080000000020000400008
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x40,
          0x0000000000000000000000000000000000000400080000000002000000400000,
          0x0000000000000000000000000000000000800000000020000000000000000000,
          0x0000000000000000000000040000000000000000000000000000000000000000,
          0x0000000000000000400000000000000000400000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000008000000000200040000000000000000000000000000000000000000000
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x4000000000000000000000000000000000000000000000000,
          3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000200000
        ]⟩,
    ⟨14,
      freelyPackedNat%[
          0x40000000000000000000000000000,
          3 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal family 18 bundled
multiple.
-/
def candidate12OrthogonalFamily18BundledMultiple (r : Fin 1596) : ℕ :=
  ShiftMaskRow.select candidate12OrthogonalFamily18BundledMultipleMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal family 18 bundled tail.
-/
def candidate12OrthogonalFamily18BundledTail :
    NineteenMultipleNaturalTailCertificate candidate12OrthogonalFamily18BundledMatrix
    where
  coefficient := 269
  change := ![![1, 0, 0, 49], ![0, 1, 0, 29], ![0, 0, 1, -25], ![0, 0, 0, 38]]
  change_checked := by decide +kernel
  unitRows := candidate12OrthogonalFamily18BundledUnit
  multipleRows := candidate12OrthogonalFamily18BundledMultiple
  unit_checked :=
    nineteenMaskUnitBlock 269 candidate12OrthogonalFamily18BundledUnitMasks
      (by decide +kernel) (by decide +kernel)
  multiple_checked :=
    nineteenMaskMultipleBlock 269 candidate12OrthogonalFamily18BundledMultipleMasks
      (by decide +kernel) (by decide +kernel)

open BitPlane

private def candidate12OrthogonalFamily18BundledUnitPackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -4, -1, -5, 6⟩

private def candidate12OrthogonalFamily18BundledUnitPackedV : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[
      0x68000200440a01dc7163b7dbfc,
      0x9c4004224070100a15bec9b502fbb7beffbe9bfb2de227ac8000000920827120
    ],
        freelyPackedNat%[
            0x15240c7fdbd131580a7c92282595,
            0xd9cbb1394b855ec0a7c9cf9328dc500c6c90624b5e4435b231865220195a5a52
          ],
        freelyPackedNat%[
            0x3483e5931807f7c8bb292112aad,
            0xb8f35362a3af82f72c68d99ee60fa4a2e28febc8302a32dc09328540edc12962
          ],
        freelyPackedNat%[
            0x143070b03f4b341d89398dc81c01,
            0x30a486ebb0afc8776e3a4dee2877f3bd721283a6005487f1d30214a9219c5614
          ],
        freelyPackedNat%[
            0x426bdffd0511ba009fa9de70045,
            0xe50554ede9142171d026c3b88700f7b70312e2f7ffe0176e01608709d2007560
          ],
        freelyPackedNat%[
            0x434dfe7ee0c400089eafefefeba,
            0x0001d7effbf19a880022c7feeff708400182eaf5df1ea00001e20fa8fbff8000
          ],
        freelyPackedNat%[
            0x349000000000001560400000000,
            0x000a2000000000000051300000000000002d1400000000001e1c600000000000
          ]],
      [freelyPackedNat%[
          0x200000000000,
          0x0200000000000000000000001000000000400000000148000000000000000000
        ],
        freelyPackedNat%[
            0x208000000000000000,
            0x0000000004000000000000001000000000000000000008000000000600000000
          ],
        freelyPackedNat%[
            0x80000000200000000000000000,
            0x0000080000000000000000001000000000400000000100000000001200000008
          ],
        freelyPackedNat%[
            0x880000000200000200000000000,
            0x0200000000000000000000001000000000400000000148000000000400000000
          ],
        freelyPackedNat%[
            0x800000000000000000000000000,
            0x0000000004000000000000000000000000400000000000000001000000000000
          ]]⟩,
    ⟨[freelyPackedNat%[
        0x1896251e0ba79752000000000000,
        0x000dfb1416ae54642c800000000000000000000000000000058191f60c20a898
      ],
        freelyPackedNat%[
            0x16250c09270310642840010680,
            0x05894b0002a4446000050001280091003252601a40010280048111940c20a818
          ],
        freelyPackedNat%[
            0x1806240008a68640c00a03011340,
            0x0c088a0402aa10602828c0218808b01ac242c101205241808581111604002010
          ],
        freelyPackedNat%[
            0x1014211801a10440880341000100,
            0x08048914160a4400002c88003808b10881006812a0804c80008100000c200008
          ],
        freelyPackedNat%[
            0x890201800a28000a00043014140,
            0x0201d300000e440400000004000804000140080220c04800008000a004000880
          ],
        freelyPackedNat%[
            0x1882000000000000200100000000,
            0x0004081004000000000c08011000000002900108000000000001905600000000
          ]],
      [freelyPackedNat%[
          0x769d2e1f458688c000080000000,
          0x000204ebe951ab9bd30000000000000000000000000000003a7e6e09f3df5766
        ],
        freelyPackedNat%[
            0x2092413050400402049028a001,
            0x4000002068000802c150070202e64004000810201a24301a22484400024b5402
          ],
        freelyPackedNat%[
            0x56158414450400412c424d02800,
            0x702000e18141011b411205ca01804045040004240c0c0001486e2e00a2984222
          ],
        freelyPackedNat%[
            0x540d240c450202103c0a442202c,
            0x20400483881001801252064047834a00080d16a0190cb06f1072080030040044
          ],
        freelyPackedNat%[
            0x148106084582080001404802814,
            0x50000001280109128040100805a44a00000100000608101012086009e1415700
          ],
        freelyPackedNat%[
            0x420ca001000000011d030188000,
            0x0002040a404020000002065240000000000000000020000008620a0000000000
          ]]⟩,
    ⟨[0x400000000000000000000000000000000],
      [freelyPackedNat%[
          0xf93f2e5b6bbe59f4fae9f6c26cb,
          0xe5b6db8d2c83efb7827d36caef44f971a783f49cdb5eb6d35c7bfbb6df6d86de
        ],
        freelyPackedNat%[
            0x177f64becd2f3bd9d6db2dd66b7e,
            0x3edb6f9b43b5f7f936b6fa76b61deffacb279fd56792db75ddb73b9cfdb6cb7c
          ],
        freelyPackedNat%[
            0x10a4010852400402301040328035,
            0x084000b4925810007900801900ba02881068294208a4080803c0044200021000
          ],
        freelyPackedNat%[
            0x20008800000000010000,
            0x800000c0180000000040000000e0000000100028000100000008804100402000
          ],
        freelyPackedNat%[
            0x1000000000000000000,
            0x0000000000000000000000000000000000000000000100000000000100000000
          ],
        0x400000000000000000000000000000]⟩,
    ⟨[],
      [freelyPackedNat%[
          0x80000000020000080001000,
          0x0000000000000002000001000000000400000000000000002000000000000001
        ]]⟩⟩

private def candidate12OrthogonalFamily18BundledUnitPackedN : Words :=
  [freelyPackedNat%[
      0x1ffffffffffff,
      0xfff0000000000000007fffffffffffffffffffffffffffffe000000000000000
    ],
    freelyPackedNat%[
        0x1fffffffffffffffffffffffffff,
        0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      ],
    freelyPackedNat%[
        0x1555555555555555555555555555,
        0x5555555555555555555555555555555555555555555555554aaaaaaaaaaaaaaa
      ],
    freelyPackedNat%[
        0x1999999999999998666666666666,
        0x6666666666666666666666666666666665999999999999999333333333333333
      ],
    freelyPackedNat%[
        0xb4b4b4b4b4b4b4ad2d2d2d2d2d2,
        0xd2dd2d2d2d2d2d2d2d2d2d2d2d2d2d2d2cb4b4b4b4b4b4b4b696969696969696
      ],
    freelyPackedNat%[
        0x126d926d926d926d649b649b649b,
        0x649649b649b649b649b649b649b649b64926d926d926d926db24db24db24db24
      ],
    freelyPackedNat%[
        0x924b6db4924b6db2db6d2492db6,
        0xd24d2492db6d2492db6d2492db6d2492db6db4924b6db492496db692496db692
      ],
    freelyPackedNat%[
        0x124924926db6db6db6db64924924,
        0x9b69b6db6db649249249b6db6db64924924926db6db6d924924924db6db6db24
      ],
    freelyPackedNat%[
        0x1c71c71c71c71c71c71c78e38e38,
        0xe38e38e38e3871c71c71c71c71c78e38e38e38e38e38e1c71c71c71c71c71c38
      ],
    freelyPackedNat%[
        0x1f81f81f81f81f81f81f80fc0fc0,
        0xfc0fc0fc0fc07e07e07e07e07e07f03f03f03f03f03f01f81f81f81f81f81fc0
      ],
    freelyPackedNat%[
        0x1ffe001ffe000001fff000fff,
        0x000000fff0007ff8000007ff8007ffc000003ffc003ffe000001ffe001ffe000
      ],
    freelyPackedNat%[
        0x1fffffe000000001ffffff000,
        0x000000ffffff8000000007fffff8000000003fffffc000000001fffffe000000
      ],
    freelyPackedNat%[
        0x1ffe000000000001ffe000000000,
        0x000fff0000000000007ff8000000000003ffc000000000001ffe000000000000
      ]]

private def candidate12OrthogonalFamily18BundledUnitPackedE : ℕ :=
  freelyPackedNat%[
      0xffffffffffffffeffffffffffff,
      0xfff7ffffffffffffffbffffffffffffffdffffffffffffffefffffffffffffff
    ]

private def candidate12OrthogonalFamily18BundledUnitPackedS : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate12OrthogonalFamily18BundledUnitPackedOffset (r : Fin 84) : ℕ :=
  (if r.val < 42 then
    (if r.val < 21 then
      (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 61, 61, 61, 61, 61, 61, 61, 61, 61, 122] :
            Array (ℕ)).getD
        r.val 0
    else
      (#[122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 122, 183, 183, 183, 244, 244,
              244, 244, 244, 244, 244] :
            Array (ℕ)).getD
        (r.val - 21) 0)
  else
    (if r.val < 63 then
      (#[244, 244, 244, 244, 244, 244, 244, 244, 244, 244, 244, 244, 244, 244, 305, 305,
              305, 305, 305, 305, 305] :
            Array (ℕ)).getD
        (r.val - 42) 0
    else
      (#[305, 305, 305, 305, 305, 305, 305, 305, 305, 305, 305, 305, 305, 305, 305, 305,
              305, 305, 305, 305, 365] :
            Array (ℕ)).getD
        (r.val - 63) 0))

private def candidate12OrthogonalFamily18BundledUnitPackedRow (r : Fin 84) : Prop :=
  nineteenNaturalUnitGuard r = true →
    rangeCheck 1 84 (candidate12OrthogonalFamily18BundledTail.unitCost r) r.val
        (candidate12OrthogonalFamily18BundledUnitPackedOffset r)
        candidate12OrthogonalFamily18BundledUnitPackedE
        candidate12OrthogonalFamily18BundledUnitPackedN =
      true

private instance (r : Fin 84) :
    Decidable (candidate12OrthogonalFamily18BundledUnitPackedRow r) := by
  unfold candidate12OrthogonalFamily18BundledUnitPackedRow; infer_instance

private theorem candidate12OrthogonalFamily18BundledUnitPackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 84,
        candidate12OrthogonalFamily18BundledUnitPackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledUnitPackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 84,
        candidate12OrthogonalFamily18BundledUnitPackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledUnitPackedCover (r : Fin 84) :
    candidate12OrthogonalFamily18BundledUnitPackedRow r :=
  by
  let b : Fin 2 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 2,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 84,
          candidate12OrthogonalFamily18BundledUnitPackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12OrthogonalFamily18BundledUnitPackedRow00
    · exact candidate12OrthogonalFamily18BundledUnitPackedRow01
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12OrthogonalFamily18BundledUnitPacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalUnitGuard ⟨n % 84, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12OrthogonalFamily18BundledTail.unitCost
          ⟨n % 84, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12OrthogonalFamily18BundledMatrix.toQuadraticForm' (1 * n) := by
  exact
    represents_scaled_initial (C := candidate12OrthogonalFamily18BundledUnitPackedCoeff)
      (s := 1) (P := 84) (by decide) candidate12OrthogonalFamily18BundledTail.unitCost
      nineteenNaturalUnitGuard candidate12OrthogonalFamily18BundledUnitPackedOffset (v :=
      candidate12OrthogonalFamily18BundledUnitPackedV) (target :=
      candidate12OrthogonalFamily18BundledUnitPackedN) (edge :=
      candidate12OrthogonalFamily18BundledUnitPackedE) (step :=
      candidate12OrthogonalFamily18BundledUnitPackedS) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
      candidate12OrthogonalFamily18BundledUnitPackedCover n hn hg hb

open BitPlane

private def candidate12OrthogonalFamily18BundledMultiplePackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -4, -1, -5, 6⟩

/-- Chunk 0 of the table `candidate12OrthogonalFamily18BundledMultiplePackedV`. -/
private def candidate12OrthogonalFamily18BundledMultiplePackedVChunk0 : Signed :=
  ⟨[freelyPackedNat%[
      0x98f49d81d15b01be2b65cc326200a4311b43ce7b40ad95db93595f43,
      0x8e881208ec190738cd128b354d8a2d512b94944509a4dfb065227cd5a0cea012,
      0x6fbc5974808b736a8898bf32a294aaf315bdab7fba4d0501ecc67ec9d4275b1c
    ],
        freelyPackedNat%[
            0xb0c7481dc1e2f795ce022496143cfde773cd110676fc265baa828783,
            0xde9c4ea18f80cb9dd1c24387328eda489f4961b30b1f0319558c7c53ebfbe024,
            0xd712df9314febb68cd4846df221e768902fceb54a006de8eaffa140ee1100169
          ],
        freelyPackedNat%[
            0x7372c809401384f91d8e948e266b0b5527d97b5877a8f2a65f2fd90b,
            0x46d815c589c0a30a09e213fa882c797455cfe871adbb652eef102068a551b0eb,
            0x622855b4f1266b5c180d8fef8b87ed5e2f2c1bb2e4cafd3008e5c294e1e8a33e
          ],
        freelyPackedNat%[
            0x15298b24eb3f9a04caa1ea2cf1c3719432dfaf67942882ca9f16c535,
            0xeb388c6cc56c230d18c2c3cbcda6950192cc603062bfcbf4780d81e0f55020e3,
            0xb13489c502ae7b7e28f1fa020e273d4ff1c39798876799dbcb019fdd81b68be0
          ],
        freelyPackedNat%[
            0xbe9a8c51814ff201d7baf3b356e595af1743452ded10e44662ac8fc1,
            0x4ba94b896e9023710b214379cf46a365c707d962160043f6b9a2008c18dd48fb,
            0x559636f00950344e0824aaa242b606f7fbcf2c6fc8f003822f89dd196564bc20
          ],
        freelyPackedNat%[
            0x8f8f4e7dab662dd98d646adccb9ae4622bd0b9d0a41e375c214a0ef1,
            0x03a09d4960741be51bfb02b438c2947cb1df1b146cbb10a11c66b05237bb8390,
            0xa50840400481786eca24eaba0ef7ffbbdbdfbfb7ef7bef5bc37620a01490c848
          ],
        freelyPackedNat%[
            0x10244a158b085d4695106800a18a0b524a949bddb917a012672a8a98,
            0x1ab094c8c4aa2be11fcbcbd25fef9e69ffdbbb06f1afbb2fe7fdfd3edaee7b67,
            0x54b4bf367c6ef714d7d9474fb14812403210e0001140230000000104063dc068
          ],
        freelyPackedNat%[
            0xa3c784d92073d378e61e54e73973f29f3d9adc014ee344b59e311d16,
            0x6458420d6c63ec06440c0542c10928114604241091042188d1b04c44900c4894,
            0x262088409681382671046013000818680400310090e441c2030020a011188800
          ],
        freelyPackedNat%[
            0x18787304108c268f18618f18820c6c60016123861004100800c4c1e1,
            0x8009c529f78c10180030400c0030430e0800c1e00600c0100200018120101008,
            0x08030003000040008001801c000063803800c000010002040c000140061f0050
          ],
        freelyPackedNat%[
            0x18dfe400000000000000000000000000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x4000000000000000000000000000000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]],
      [freelyPackedNat%[
          0x80000002000,
          0x0000000000000000000000000000000000000008000000000000020000000000,
          0x0000000000000001000200000000000000000000000000001000000008000000
        ],
        freelyPackedNat%[
            0x800000000000000000000000,
            0x0000200000000000200000000000008000000008004000000000020000000000,
            0x0000000000000080000000000000000000000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x800000000000000000000000,
            0x0002001000000000200000000000008000200000004000000000000000000400,
            0x0040000000000080000200000000000000000000000000001000000000000000
          ],
        freelyPackedNat%[
            0x2000000000000000000000000800000000000000000000000,
            0x0002201000000000000000000000000000000000004000000000020000000000,
            0x0000000800000080000200000000000000000000000000001000000008000000
          ],
        freelyPackedNat%[
            0x2040000000000000000000000800000000000000000002000,
            0x0002201200000000200000000000008000000000004000000000000000000400,
            0x0040000800000080000200000000000000000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x2040000000000000000000000000000000000080000000000,
            0x0000201200000000000020000000008000000008000000000000020000000000,
            0x0000000800000001000000000000000000000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x800000000000000000002000,
            0x0002000000000000000000000000000000200000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x201200000000000000000000000000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]]⟩

/-- Chunk 1 of the table `candidate12OrthogonalFamily18BundledMultiplePackedV`. -/
private def candidate12OrthogonalFamily18BundledMultiplePackedVChunk1 : Signed :=
  ⟨[freelyPackedNat%[
        0x342080dfc00004010b1013400480080028327122989d7020a87841,
        0x0328100048020000922008ab1004500000000008c1001fe20140000060808c90,
        0x000b4080e08938480400182000c0d070041023d0200054000c81e0a000264008
      ],
        freelyPackedNat%[
            0x400a0801c4200060088000640000000020820702211002000a80c01,
            0x03000000000200208600008900104000200c0000010028820100006000800c10,
            0x000041408001282128020000000022608020028020885000169140a000244008
          ],
        freelyPackedNat%[
            0x40148002c1829000428a128200004018e2a800212100a920240a2001,
            0x432110505b0000a1a46010929004408020200210c100040f1850020868800890,
            0x8009018000800849040210000080324420102250000144200a81f8a400a040a0
          ],
        freelyPackedNat%[
            0x443420220e421404605a1284640440008aa4100123833c5060a20641,
            0x012890005b00201834a02889b014508204240011801034841800042818010c90,
            0x808a4080008830ed2800180040c09274060021c0208810a00680000400a24008
          ],
        freelyPackedNat%[
            0x414a1828c8254400000009140048200c28022302548b71060084a00,
            0x019b20505b002040b6621808901404822024020c005003221002002874808800,
            0x800200c8659008a0220200a00040da0404100040008040600800202608200020
          ],
        freelyPackedNat%[
            0x600021a0d29200022011039064004210c02022508511941040022c40,
            0x010310421102208000800808800000000000001200100920080b00400c018800,
            0x800a400001180081200050004000004004200000000000800400000000a20020
          ],
        freelyPackedNat%[
            0x3000a201400c040041000404000100a0041200000a0b5004820000,
            0x5018880251002010a0802021a000000004000009004000400100020008800000,
            0x8040000080082000200000000040400026100000000040800a00000400864008
          ],
        freelyPackedNat%[
            0x440000024d0040000000000044000000c08000600000080000002000,
            0x0002204212000000000030000000008000200080000004200000000800000410,
            0x0000000805000000020000000000000000000000008000000000008000000020
          ],
        freelyPackedNat%[
            0x180000000008000000000000000000000000000,
            0x0010180208000000000000000000000000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000200000
          ],
        freelyPackedNat%[
            0x3201000000000000000000000000000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]],
      [freelyPackedNat%[
          0x2c10419202401a19404cc08125324c11013cd0a4800008588410104,
          0x24400208a4108506080c86044660015158d3fc400603c0108224808482623365,
          0x4f1400170020871050f0a45d192a05005105d00959642916e16607000419b601
        ],
        freelyPackedNat%[
            0x8405859200001b99424cc28920324e01503c00a4820008f08510106,
            0xac000208a41c050240148304448a09711b9064400c880010c6a4c914807a2107,
            0x5f141c060024c71000a8a75fba160583518718221a148905a0620609b418b601
          ],
        freelyPackedNat%[
            0x9b810a44202423818c2464080b02206400504004580440881b0401a8,
            0x2c0407ada04dd302410807444b89aa2410d184202486001024a4b98480260021,
            0x4d1412311a44050280a5a24819250001590a9c240c02a90e2008031957018316
          ],
        freelyPackedNat%[
            0x18421658202920a18c20a84002da0c651143400c4020008180548186,
            0xa840458c04e054020810844448030348d3c158400600801020a0c196033c7361,
            0x7b2416200242430050ed2059a831040a51c0c403c5742810e14c000006498050
          ],
        freelyPackedNat%[
            0x83c11c5d000521100c04c42888202c02105201804004008c1b400090,
            0x8c04062d8020dc044004c6444f29a81410c34d20082b8000e2a4a984800e730a,
            0x25102011104044125154a405150000004001c8081f0620062108070097018800
          ],
        freelyPackedNat%[
            0x4a5a04000423218000600000901c0610408c8a00004082000000b8,
            0x04004021a430440200190104000b0b1591c0410016200000a00048800004604c,
            0x6120aa0302008000002000050e11010810005000900420000000010017110840
          ],
        freelyPackedNat%[
            0x1410800200123200020206082a900e0010080080804000b03008028,
            0x0804010c245408000100c04046c9010802108160080040100000400001000004,
            0x2800000102000002410520100008010810005000000421000000004000180010
          ],
        freelyPackedNat%[
            0x400000000001000000800000000800004100060800000400000080,
            0x8004442980c00004000100000020200c00000540040000008220080000080000,
            0x0e00000002000000400102000000010000000000000003000000010001000000
          ],
        freelyPackedNat%[
            0x80000001000000000000000000000000000,
            0x0000410da0000000000000000000001000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x28000000000000000000000000000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]]⟩

/-- Chunk 2 of the table `candidate12OrthogonalFamily18BundledMultiplePackedV`. -/
private def candidate12OrthogonalFamily18BundledMultiplePackedVChunk2 : Signed :=
  ⟨[freelyPackedNat%[
        0x65400008030012960b10c04220024301ec800891404548028007044,
        0x00881208ec04009811000828401a015000880040008126200404412420002020,
        0x4082014020800220200011200202a0809500004058a48107a210041824000020
      ],
        freelyPackedNat%[
            0x229a04800000024241222b0140644800029400d08014800000000828,
            0x0005ac414980100000e000009000100cc80002900000c000080810008a424080,
            0x80000151600000080040001781000178290000825020000000200000002d2020
          ],
        freelyPackedNat%[
            0x40048000000001000000000000000100080000000000000000001040,
            0x0208029080200000020000600000001000000000000000000000000000000000,
            0x4000000000000000000001000000000010004000000000000000004000000000
          ],
        freelyPackedNat%[
            0x2400000000000000000,
            0x0000400000000000000000000000000000000000000000001000000000000000,
            0x0000004000000000000000000000000000000000000000000000000000000000
          ]],
      [freelyPackedNat%[
          0x205a41048100901004c000800880020001c0020022080b04010500,
          0xcd00000000108760400c87000480202107124c09302e005060a00400401c0c0b,
          0x3f248c8600048014808ca6483030060100270804811020000040020080001a54
        ],
        freelyPackedNat%[
            0x203018148194008000008000108008410001242102090003c00580,
            0x4102010200102920080100020cc0040024000008100001840032020140000c00,
            0x000090048400400240000008002802040008000100007000400028800800c200
          ],
        freelyPackedNat%[
            0x2000001e0000000000002000008000000000000002000004000000,
            0x4100000200002060080000000800080100100000180000000002080140001e00,
            0x0000000600010001000202000060020000000001020020000000000010000000
          ],
        freelyPackedNat%[
            0x100000800000008000000000000000000000000000000000,
            0x0100000000000020000000000000000000000001100000000000000000000c00,
            0x0000008000000000000000001020000000200008020000001000400000008000
          ],
        freelyPackedNat%[
            0x18040000000000000000000000000000000000000003000000,
            0x00000000000000000000000000000000000000000000018000000a0000000000,
            0x0000008000008003000400000000000000000008000050001000000000000000
          ],
        freelyPackedNat%[
            0xe0000000000000000000000000000000000000004000000,
            0x0000000000000000000000000000080000000000000000000000000000000000,
            0x0000000000010000000200000000000000000000000020000000000010000000
          ],
        freelyPackedNat%[
            0x100000000000000000000000000000000000000000000000,
            2 × 0x0000000000000000000000000000000000000000000000000000000000000000
          ]]⟩

private def candidate12OrthogonalFamily18BundledMultiplePackedV : BitPlane.Vector :=
  ⟨candidate12OrthogonalFamily18BundledMultiplePackedVChunk0,
   candidate12OrthogonalFamily18BundledMultiplePackedVChunk1,
   candidate12OrthogonalFamily18BundledMultiplePackedVChunk2,
    ⟨[],
      [freelyPackedNat%[
          0xffffffe7e1ffffffffffffdfffeffffffffffffffffffffff8ffffff,
          0xfeffffffffffffdff7fffffff7fff3fffffffffee7fffe3ffffdf1ffffffe1ff,
          0xffffff7ffffe7ff8fff9ffffef9fffffffdffff6fdff8fffefffbfffe7ffffff
        ]]⟩⟩

private def candidate12OrthogonalFamily18BundledMultiplePackedN : Words :=
  [freelyPackedNat%[
      0x9e81ffc061ff001ffffa103ff04f00fb0ffa3ff07ebfc17ebff80e07,
      0xeae00000000f82fed73e059f1bfe7c207f4ff805ffaff802e7c6fff1c2fe81ff,
      0x30bbdd73e02e7d7ffc7e0b5fab9e7ff3c0bafbb6e3f98c175fb7b9f9f83fed7d
    ],
    freelyPackedNat%[
        0xff7e87ff9e1fffe03ffdefe1ffb0fffcfc07ffffa157ffa157fffffa,
        0x155fffffffffff612efffe70edbf8fff90b6ffff3856ffff1c3b6ffe3f217edf,
        0xcfcc22effff382b7ffd7fce056edfffebfe7046ddfff7bf8f04d77ff5ffff383
      ],
    freelyPackedNat%[
        0xd5d5d14acabad2ba8b50aa8bad4a552958aaa95d75ea8a0a12adaaaf,
        0x5fb555555555140a426ad6dabf5555554522ab566d7d55544950255aab75abaa,
        0xa5214426aab72beda94b528a9a452955aacb5757b55556a29a9454aad2aab5aa
      ],
    freelyPackedNat%[
        0xe6991d94f2cc9b231264c313366366b19f353269b90cacb31c3ec334,
        0x6cc666666666a6acfc709b1c2865e59999833c6449be69a671a5c782cdb95232,
        0xc64a6838f3244df1366d9b332c993266f37265983f9618ccdcc65b3c9b3326cc
      ],
    freelyPackedNat%[
        0xb3ca377256553166a8d246966559d213bb68aadccb2dfa493d955690,
        0xdc72d2d2d2dd5205a3d4373a94912cb4db506cd2fc8c2d6d3750c356644b49b7,
        0x6d1525fa49615b9c6af54a8964c7952316d6d3544b45b25a45af056d0e969da5
      ],
    freelyPackedNat%[
        0xf04770ee503c0f1187cfce51e497310c76e65a3c26a407d94c7bce72,
        0x25d1ce31ce3c0dbdc90ff7698fb1604c37c11237dc12ece014ccdf201fd9386f,
        0xec0cd16a00dd3b0c1daccaf8863df0e2b10a3685233a85deac0ab6ed4671819e
      ],
    freelyPackedNat%[
        0xf3ff019b1fc00e07fc5ce301bef0f00001bfa0c2093bf79cb0831f5,
        0xf0f03e0fc1fc81229e3df578940c93fc6fb1080b1bcfe42114062eeffef9e621,
        0x23b7ef7620110574fbcbced837610feccf9cf5e43b08f82933d3fbe59e0f9100
      ],
    freelyPackedNat%[
        0xca55a2b2db4952b56b696b44aa9aaaa9aaaa9356b4e52b925252a4a6,
        0xb97aab556aa6d614f4a8a7cd24d7568935edaaac951cb149b96834b5686dcbb5,
        0x75e687cb52965619ad0a90ed3839a94715f058f95254dd4dcae31d4e0b5529a8
      ],
    freelyPackedNat%[
        0x1399bf3b027e1cc66c70739834eccc4ec331239f273e2c039b643739,
        0x3e7ccc66733727d8e00f47fec727eb0e360ecb3019efc04ec24f36c84f91ec26,
        0x89fb06007b179866cdf4e0f1c03e3187e6009f017c609e760cfc1e700c663e30
      ],
    freelyPackedNat%[
        0x57ca1551572a4dbd3b2ec69565f5a55d5493554533c53be819dd6c91,
        0x7f95a52d29622feb04a6a94a46d12a857dd4af6f730b5b1852df8c44e76a44b3,
        0x54228fb5169eb7a25cfa5d0b0077975012104efe1124bd3dfa003edbe5128868
      ],
    freelyPackedNat%[
        0xb03874e8b1063c7cd8e1c18d1c0c9c3f3f8d30c32ffcd8181f3b138f,
        0x00139ce318ee1fe7fb606146c7ce967c8c046f1fe8f0c138d1fff23220185caf,
        0xf3de7003119f8fd9c001c007007f8f3ff1efc00010e4fcfbf9ffc1c003318818
      ],
    freelyPackedNat%[
        0x442c256abbbbd1468cb085095ef929d2a8d199622bfef3f3e2a2a4d0,
        0x401ad6b5ad4417ebfb76cffb7929288946204baf6afb9a6f7e904544888c082b,
        0x55df77b67ae928229105620a0037d657e5ef6eff7ebf21420d002164159ac050
      ],
    freelyPackedNat%[
        0xb39beb06088634cd85904c853dfb9bcd964f74ded802080806666db0,
        0xc009b26c9b220fe7ffefdeb93ee69664bddbd16006004118d1b04ccd988444a7,
        0xf3fefffeee76e7d94cfadde6ff8032c02c002000106460c60b00212414b64848
      ],
    freelyPackedNat%[
        0xef879cf9e6718c3c638e3c620408784081c133c61806181806e6ec71,
        0xc0078e1c78ee3fffffdfbff7ffdffde3f3ff3f1ff9ff3ec72c4fb2324763a340,
        0x0002000206006000c001c01e000071c01c00e00011e463c6070020e413b1c838
      ],
    freelyPackedNat%[
        0xfffffffffffffbf3fe7ff3fffbf707bf7e3ecc39e7f9e7e7f919120e,
        0x3fe07e03f811c000000000000000000000000100000000000000000000000000,
        0x0002000206006000c001c01e000073c03c00e00011e463c60f0021e4178fc878
      ],
    freelyPackedNat%[
        0x54545295554a554a95514a94a50aaa52a950aaa51405141402a2a551,
        0x400aab5552aa281404a9514a41292a954a24a4509504a4a852904544a8945494,
        0xaa208848948948229105620b004859681610b100814042840a000140052a8050
      ],
    freelyPackedNat%[
        0x18186306198c618318618318c60ccc60c06130c61806181804c4c861,
        0x801333999ccc30180030600c803043060c00c0600600c1308320098930181818,
        0x0c03000307007004e201800c000061801800c000018003000c00018006330060
      ],
    freelyPackedNat%[
        0x6000000000060c01800c000000f000018003000000000000000180,
        0x001c3c1e1f000000000000000000001800000180000000000000000000000000,
        0x00000000000000000000001000000200200000000000000000000000003c0000
      ],
    freelyPackedNat%[
        0x1fc01fe0000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000
      ],
    freelyPackedNat%[
        0x1fffe000000000000000000000000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000
      ]]

private def candidate12OrthogonalFamily18BundledMultiplePackedE : ℕ :=
  freelyPackedNat%[
      0x2e3e39cbaee73be7cef8e7ce73877f3974f8ddf38e038e0e037376f8,
      0xe00ffffffff71c0e025cb8a7609cb5cfa71272f84b8272dc69d826e6dc4e2e4e,
      0x5711c425cbc4bc137982f10f80243df41f08788048f231e3078010f20bdfe43c
    ]

private def candidate12OrthogonalFamily18BundledMultiplePackedS : List Bool :=
  [false, false, true, false, true, true, true, false, false, true, true, false, true,
    true, true]

/-- Chunk 0 of the table `candidate12OrthogonalFamily18BundledMultiplePackedOffset`. -/
private def candidate12OrthogonalFamily18BundledMultiplePackedOffsetChunk0 (r : Fin 1596) : ℕ :=
  if r.val < 199 then
        (if r.val < 99 then
          (if r.val < 49 then
            (if r.val < 24 then
              (#[0, 0, 1, 2, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 9, 10, 12, 12, 12, 13, 13, 13,
                      22, 27] :
                    Array (ℕ)).getD
                r.val 0
            else
              (#[27, 27, 29, 29, 30, 30, 31, 31, 32, 32, 33, 35, 35, 35, 36, 36, 36, 36,
                      41, 41, 41, 41, 41, 42, 42] :
                    Array (ℕ)).getD
                (r.val - 24) 0)
          else
            (if r.val < 74 then
              (#[42, 42, 43, 44, 44, 46, 46, 46, 46, 46, 47, 48, 48, 48, 48, 48, 48, 49,
                      49, 50, 50, 51, 52, 53, 53] :
                    Array (ℕ)).getD
                (r.val - 49) 0
            else
              (#[53, 53, 54, 54, 54, 55, 60, 60, 60, 60, 60, 60, 61, 62, 62, 62, 63, 64,
                      67, 67, 67, 68, 68, 68, 69] :
                    Array (ℕ)).getD
                (r.val - 74) 0))
        else
          (if r.val < 149 then
            (if r.val < 124 then
              (#[74, 74, 74, 74, 74, 75, 75, 76, 79, 80, 80, 81, 83, 83, 83, 84, 84, 84,
                      84, 89, 89, 89, 89, 90, 91] :
                    Array (ℕ)).getD
                (r.val - 99) 0
            else
              (#[91, 91, 91, 93, 94, 94, 96, 97, 97, 97, 97, 97, 98, 98, 98, 98, 98, 98,
                      99, 100, 101, 101, 102, 103, 105] :
                    Array (ℕ)).getD
                (r.val - 124) 0)
          else
            (if r.val < 174 then
              (#[105, 105, 105, 106, 106, 106, 107, 112, 112, 112, 112, 112, 112, 112,
                      113, 113, 113, 114, 115, 117, 117, 118, 119, 119, 119] :
                    Array (ℕ)).getD
                (r.val - 149) 0
            else
              (#[120, 126, 126, 126, 126, 126, 127, 127, 128, 128, 129, 129, 130, 132,
                      132, 132, 138, 138, 138, 138, 143, 143, 143, 143, 143] :
                    Array (ℕ)).getD
                (r.val - 174) 0)))
      else
        (if r.val < 299 then
          (if r.val < 249 then
            (if r.val < 224 then
              (#[144, 144, 144, 144, 145, 146, 146, 148, 148, 148, 148, 148, 148, 149,
                      149, 149, 151, 151, 151, 152, 152, 153, 153, 154, 155] :
                    Array (ℕ)).getD
                (r.val - 199) 0
            else
              (#[156, 156, 156, 157, 158, 158, 158, 159, 165, 165, 165, 165, 165, 165,
                      165, 166, 166, 166, 167, 168, 170, 170, 170, 171, 171] :
                    Array (ℕ)).getD
                (r.val - 224) 0)
          else
            (if r.val < 274 then
              (#[171, 172, 177, 177, 177, 179, 179, 180, 180, 181, 181, 182, 182, 183,
                      186, 186, 186, 187, 187, 187, 187, 192, 192, 192, 192] :
                    Array (ℕ)).getD
                (r.val - 249) 0
            else
              (#[192, 192, 192, 192, 195, 195, 196, 196, 198, 198, 198, 198, 198, 198,
                      199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] :
                    Array (ℕ)).getD
                (r.val - 274) 0))
        else
          (if r.val < 349 then
            (if r.val < 324 then
              (#[200, 200, 200, 200, 200, 201, 201, 201, 202, 207, 207, 207, 209, 209,
                      209, 209, 209, 209, 209, 210, 210, 212, 212, 212, 213] :
                    Array (ℕ)).getD
                (r.val - 299) 0
            else
              (#[213, 213, 214, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219,
                      219, 221, 221, 221, 222, 222, 222, 222, 226, 226, 226] :
                    Array (ℕ)).getD
                (r.val - 324) 0)
          else
            (if r.val < 374 then
              (#[226, 226, 226, 226, 226, 226, 228, 229, 229, 231, 232, 232, 232, 232,
                      232, 233, 233, 233, 233, 233, 233, 233, 233, 233, 233] :
                    Array (ℕ)).getD
                (r.val - 349) 0
            else
              (#[233, 234, 236, 236, 236, 236, 237, 237, 237, 238, 242, 242, 242, 242,
                      242, 242, 242, 243, 243, 243, 244, 244, 246, 246, 246] :
                    Array (ℕ)).getD
                (r.val - 374) 0)))

/-- Chunk 1 of the table `candidate12OrthogonalFamily18BundledMultiplePackedOffset`. -/
private def candidate12OrthogonalFamily18BundledMultiplePackedOffsetChunk1 (r : Fin 1596) : ℕ :=
  if r.val < 598 then
        (if r.val < 498 then
          (if r.val < 448 then
            (if r.val < 423 then
              (#[247, 247, 247, 248, 252, 252, 252, 252, 252, 252, 252, 252, 252, 254,
                      254, 254, 256, 256, 256, 257, 257, 257, 257, 261] :
                    Array (ℕ)).getD
                (r.val - 399) 0
            else
              (#[261, 261, 261, 261, 261, 261, 261, 261, 261, 262, 262, 264, 264, 264,
                      264, 264, 264, 265, 265, 265, 269, 269, 269, 269, 269] :
                    Array (ℕ)).getD
                (r.val - 423) 0)
          else
            (if r.val < 473 then
              (#[269, 269, 269, 271, 271, 271, 271, 271, 272, 272, 272, 273, 277, 277,
                      277, 277, 277, 277, 277, 277, 277, 277, 278, 278, 280] :
                    Array (ℕ)).getD
                (r.val - 448) 0
            else
              (#[280, 280, 281, 281, 281, 282, 286, 286, 286, 286, 286, 289, 289, 289,
                      289, 289, 289, 289, 292, 292, 292, 293, 293, 293, 293] :
                    Array (ℕ)).getD
                (r.val - 473) 0))
        else
          (if r.val < 548 then
            (if r.val < 523 then
              (#[297, 297, 297, 297, 297, 297, 297, 297, 300, 300, 301, 301, 303, 303,
                      303, 303, 303, 303, 304, 304, 304, 304, 304, 304, 304] :
                    Array (ℕ)).getD
                (r.val - 498) 0
            else
              (#[304, 304, 304, 304, 305, 305, 305, 306, 306, 307, 307, 307, 310, 314,
                      314, 314, 314, 314, 314, 314, 314, 314, 314, 315, 317] :
                    Array (ℕ)).getD
                (r.val - 523) 0)
          else
            (if r.val < 573 then
              (#[320, 320, 320, 321, 321, 321, 322, 326, 326, 326, 326, 326, 326, 326,
                      326, 329, 329, 329, 329, 331, 331, 331, 332, 332, 332] :
                    Array (ℕ)).getD
                (r.val - 548) 0
            else
              (#[332, 336, 336, 336, 336, 336, 336, 336, 336, 336, 336, 337, 337, 339,
                      339, 339, 339, 339, 339, 340, 340, 340, 340, 340, 340] :
                    Array (ℕ)).getD
                (r.val - 573) 0)))
      else
        (if r.val < 698 then
          (if r.val < 648 then
            (if r.val < 623 then
              (#[340, 340, 340, 340, 340, 341, 341, 341, 341, 341, 342, 342, 342, 343,
                      347, 347, 349, 349, 349, 349, 349, 349, 349, 349, 350] :
                    Array (ℕ)).getD
                (r.val - 598) 0
            else
              (#[350, 352, 352, 353, 354, 354, 354, 355, 361, 361, 361, 361, 361, 361,
                      361, 361, 361, 361, 361, 361, 363, 363, 363, 364, 364] :
                    Array (ℕ)).getD
                (r.val - 623) 0)
          else
            (if r.val < 673 then
              (#[364, 364, 368, 368, 368, 368, 368, 368, 368, 368, 368, 368, 369, 369,
                      371, 371, 371, 371, 371, 371, 372, 372, 372, 372, 372] :
                    Array (ℕ)).getD
                (r.val - 648) 0
            else
              (#[372, 372, 372, 372, 372, 372, 374, 374, 374, 374, 374, 375, 375, 375,
                      376, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380] :
                    Array (ℕ)).getD
                (r.val - 673) 0))
        else
          (if r.val < 748 then
            (if r.val < 723 then
              (#[381, 381, 383, 383, 383, 389, 389, 389, 390, 394, 394, 394, 396, 396,
                      399, 399, 399, 399, 399, 399, 399, 401, 401, 401, 402] :
                    Array (ℕ)).getD
                (r.val - 698) 0
            else
              (#[402, 402, 402, 406, 406, 406, 406, 406, 406, 406, 406, 406, 406, 407,
                      407, 409, 409, 409, 409, 409, 409, 410, 410, 410, 410] :
                    Array (ℕ)).getD
                (r.val - 723) 0)
          else
            (if r.val < 773 then
              (#[410, 410, 410, 410, 410, 410, 410, 411, 411, 411, 412, 412, 413, 413,
                      413, 416, 420, 420, 420, 420, 420, 420, 420, 420, 420] :
                    Array (ℕ)).getD
                (r.val - 748) 0
            else
              (#[420, 421, 423, 425, 425, 425, 426, 426, 426, 427, 431, 431, 431, 431,
                      431, 431, 431, 431, 431, 431, 431, 431, 433, 433, 433] :
                    Array (ℕ)).getD
                (r.val - 773) 0)))

/-- Chunk 2 of the table `candidate12OrthogonalFamily18BundledMultiplePackedOffset`. -/
private def candidate12OrthogonalFamily18BundledMultiplePackedOffsetChunk2 (r : Fin 1596) : ℕ :=
  if r.val < 997 then
        (if r.val < 897 then
          (if r.val < 847 then
            (if r.val < 822 then
              (#[434, 434, 434, 434, 438, 438, 438, 438, 438, 438, 438, 438, 438, 440,
                      441, 441, 443, 444, 444, 444, 444, 444, 445, 445] :
                    Array (ℕ)).getD
                (r.val - 798) 0
            else
              (#[445, 445, 445, 445, 445, 445, 445, 445, 445, 446, 447, 447, 447, 447,
                      448, 448, 448, 449, 453, 453, 454, 454, 454, 454, 454] :
                    Array (ℕ)).getD
                (r.val - 822) 0)
          else
            (if r.val < 872 then
              (#[454, 454, 454, 455, 455, 456, 456, 456, 457, 457, 457, 458, 462, 462,
                      462, 462, 462, 462, 462, 462, 462, 462, 462, 462, 463] :
                    Array (ℕ)).getD
                (r.val - 847) 0
            else
              (#[463, 463, 464, 464, 464, 464, 468, 468, 468, 468, 468, 501, 501, 501,
                      501, 501, 502, 502, 503, 503, 503, 503, 503, 503, 504] :
                    Array (ℕ)).getD
                (r.val - 872) 0))
        else
          (if r.val < 947 then
            (if r.val < 922 then
              (#[504, 504, 505, 505, 505, 505, 505, 506, 506, 506, 507, 507, 507, 507,
                      507, 508, 508, 508, 509, 513, 513, 513, 513, 513, 513] :
                    Array (ℕ)).getD
                (r.val - 897) 0
            else
              (#[513, 513, 513, 513, 514, 514, 515, 515, 515, 521, 521, 521, 524, 528,
                      528, 528, 528, 528, 528, 528, 528, 528, 528, 528, 528] :
                    Array (ℕ)).getD
                (r.val - 922) 0)
          else
            (if r.val < 972 then
              (#[531, 531, 531, 532, 532, 532, 532, 536, 536, 536, 536, 536, 536, 536,
                      536, 539, 539, 540, 540, 541, 541, 541, 541, 541, 541] :
                    Array (ℕ)).getD
                (r.val - 947) 0
            else
              (#[542, 542, 542, 542, 542, 542, 542, 542, 542, 542, 542, 543, 543, 543,
                      543, 543, 544, 544, 544, 545, 549, 549, 549, 549, 549] :
                    Array (ℕ)).getD
                (r.val - 972) 0)))
      else
        (if r.val < 1097 then
          (if r.val < 1047 then
            (if r.val < 1022 then
              (#[549, 549, 549, 549, 549, 550, 550, 551, 551, 551, 552, 552, 552, 553,
                      557, 557, 557, 557, 557, 557, 557, 557, 557, 557, 557] :
                    Array (ℕ)).getD
                (r.val - 997) 0
            else
              (#[557, 558, 558, 558, 559, 559, 559, 559, 563, 563, 563, 563, 563, 563,
                      563, 563, 563, 563, 564, 564, 565, 565, 565, 565, 565] :
                    Array (ℕ)).getD
                (r.val - 1022) 0)
          else
            (if r.val < 1072 then
              (#[565, 566, 566, 566, 566, 566, 566, 566, 566, 566, 566, 566, 567, 567,
                      567, 567, 567, 568, 568, 568, 569, 573, 573, 573, 573] :
                    Array (ℕ)).getD
                (r.val - 1047) 0
            else
              (#[573, 573, 573, 573, 573, 573, 574, 574, 575, 575, 575, 575, 575, 575,
                      575, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579] :
                    Array (ℕ)).getD
                (r.val - 1072) 0))
        else
          (if r.val < 1147 then
            (if r.val < 1122 then
              (#[579, 579, 580, 580, 580, 586, 586, 586, 586, 590, 590, 590, 590, 590,
                      593, 593, 593, 593, 593, 593, 593, 594, 594, 594, 594] :
                    Array (ℕ)).getD
                (r.val - 1097) 0
            else
              (#[594, 594, 594, 594, 594, 594, 594, 594, 594, 594, 594, 594, 594, 595,
                      595, 595, 595, 595, 595, 595, 595, 595, 601, 601, 601] :
                    Array (ℕ)).getD
                (r.val - 1122) 0)
          else
            (if r.val < 1172 then
              (#[601, 601, 601, 601, 601, 601, 601, 601, 601, 602, 602, 602, 602, 602,
                      602, 604, 608, 608, 608, 608, 608, 610, 610, 610, 610] :
                    Array (ℕ)).getD
                (r.val - 1147) 0
            else
              (#[610, 610, 610, 611, 611, 611, 611, 611, 611, 611, 615, 615, 615, 615,
                      615, 615, 615, 615, 615, 615, 615, 615, 616, 616, 616] :
                    Array (ℕ)).getD
                (r.val - 1172) 0)))

/-- Chunk 3 of the table `candidate12OrthogonalFamily18BundledMultiplePackedOffset`. -/
private def candidate12OrthogonalFamily18BundledMultiplePackedOffsetChunk3 (r : Fin 1596) : ℕ :=
  if r.val < 1396 then
        (if r.val < 1296 then
          (if r.val < 1246 then
            (if r.val < 1221 then
              (#[616, 616, 616, 616, 616, 616, 616, 616, 616, 616, 616, 616, 616, 616,
                      616, 616, 616, 616, 616, 616, 616, 616, 624, 628] :
                    Array (ℕ)).getD
                (r.val - 1197) 0
            else
              (#[628, 628, 629, 629, 629, 629, 629, 629, 629, 629, 630, 631, 631, 631,
                      631, 631, 631, 631, 635, 635, 635, 635, 635, 635, 635] :
                    Array (ℕ)).getD
                (r.val - 1221) 0)
          else
            (if r.val < 1271 then
              (#[635, 635, 635, 635, 635, 636, 636, 636, 636, 636, 636, 636, 640, 640,
                      640, 640, 640, 640, 640, 640, 640, 640, 640, 640, 641] :
                    Array (ℕ)).getD
                (r.val - 1246) 0
            else
              (#[641, 641, 641, 641, 641, 641, 641, 641, 641, 641, 641, 641, 641, 641,
                      641, 641, 641, 641, 641, 641, 641, 641, 641, 641, 641] :
                    Array (ℕ)).getD
                (r.val - 1271) 0))
        else
          (if r.val < 1346 then
            (if r.val < 1321 then
              (#[645, 645, 646, 646, 646, 646, 646, 652, 652, 652, 652, 652, 653, 653,
                      653, 653, 653, 653, 653, 657, 657, 657, 657, 657, 657] :
                    Array (ℕ)).getD
                (r.val - 1296) 0
            else
              (#[657, 657, 657, 658, 658, 658, 659, 659, 659, 665, 665, 665, 665, 669,
                      669, 669, 669, 669, 669, 669, 669, 669, 669, 669, 669] :
                    Array (ℕ)).getD
                (r.val - 1321) 0)
          else
            (if r.val < 1371 then
              (#[670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670,
                      670, 670, 670, 670, 670, 670, 670, 670, 670, 670, 670] :
                    Array (ℕ)).getD
                (r.val - 1346) 0
            else
              (#[670, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 676, 677,
                      677, 677, 683, 683, 683, 683, 687, 687, 687, 687, 687] :
                    Array (ℕ)).getD
                (r.val - 1371) 0)))
      else
        (if r.val < 1496 then
          (if r.val < 1446 then
            (if r.val < 1421 then
              (#[687, 687, 687, 687, 687, 687, 687, 688, 688, 688, 688, 688, 688, 688,
                      692, 692, 692, 692, 692, 692, 692, 692, 692, 692, 692] :
                    Array (ℕ)).getD
                (r.val - 1396) 0
            else
              (#[692, 693, 693, 693, 693, 693, 693, 693, 693, 693, 693, 693, 693, 693,
                      693, 693, 693, 693, 693, 693, 693, 693, 693, 693, 693] :
                    Array (ℕ)).getD
                (r.val - 1421) 0)
          else
            (if r.val < 1471 then
              (#[693, 693, 697, 697, 697, 701, 701, 701, 701, 701, 701, 701, 701, 701,
                      703, 703, 703, 703, 703, 703, 703, 707, 707, 707, 707] :
                    Array (ℕ)).getD
                (r.val - 1446) 0
            else
              (#[707, 707, 707, 707, 709, 709, 709, 709, 710, 710, 710, 710, 710, 710,
                      710, 714, 714, 714, 714, 714, 714, 714, 714, 714, 714] :
                    Array (ℕ)).getD
                (r.val - 1471) 0))
        else
          (if r.val < 1546 then
            (if r.val < 1521 then
              (#[714, 714, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715,
                      715, 715, 715, 715, 715, 715, 715, 715, 715, 715, 715] :
                    Array (ℕ)).getD
                (r.val - 1496) 0
            else
              (#[715, 715, 715, 719, 719, 719, 719, 719, 719, 719, 719, 719, 719, 720,
                      720, 721, 721, 721, 721, 721, 721, 721, 727, 727, 727] :
                    Array (ℕ)).getD
                (r.val - 1521) 0)
          else
            (if r.val < 1571 then
              (#[727, 727, 727, 727, 727, 727, 728, 728, 728, 729, 729, 729, 729, 729,
                      729, 729, 733, 733, 733, 733, 733, 735, 735, 735, 735] :
                    Array (ℕ)).getD
                (r.val - 1546) 0
            else
              (#[735, 735, 735, 736, 736, 736, 736, 736, 736, 736, 736, 736, 736, 736,
                      736, 736, 736, 736, 736, 736, 736, 736, 736, 736, 736] :
                    Array (ℕ)).getD
                (r.val - 1571) 0)))

private def candidate12OrthogonalFamily18BundledMultiplePackedOffset (r : Fin 1596) : ℕ :=
  (if r.val < 798 then
    (if r.val < 399 then candidate12OrthogonalFamily18BundledMultiplePackedOffsetChunk0 r else
      candidate12OrthogonalFamily18BundledMultiplePackedOffsetChunk1 r) else
    (if r.val < 1197 then candidate12OrthogonalFamily18BundledMultiplePackedOffsetChunk2 r else
      candidate12OrthogonalFamily18BundledMultiplePackedOffsetChunk3 r))

private def candidate12OrthogonalFamily18BundledMultiplePackedRow (r : Fin 1596) : Prop :=
  nineteenNaturalMultipleGuard r = true →
    rangeCheck 19 1596 (candidate12OrthogonalFamily18BundledTail.multipleCost r) r.val
        (candidate12OrthogonalFamily18BundledMultiplePackedOffset r)
        candidate12OrthogonalFamily18BundledMultiplePackedE
        candidate12OrthogonalFamily18BundledMultiplePackedN =
      true

private instance (r : Fin 1596) :
    Decidable (candidate12OrthogonalFamily18BundledMultiplePackedRow r) := by
  unfold candidate12OrthogonalFamily18BundledMultiplePackedRow; infer_instance

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow02 :
    ∀ t : Fin 64,
      ∀ h : 128 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨128 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow03 :
    ∀ t : Fin 64,
      ∀ h : 192 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨192 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow04 :
    ∀ t : Fin 64,
      ∀ h : 256 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨256 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow05 :
    ∀ t : Fin 64,
      ∀ h : 320 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨320 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow06 :
    ∀ t : Fin 64,
      ∀ h : 384 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨384 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow07 :
    ∀ t : Fin 64,
      ∀ h : 448 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨448 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow08 :
    ∀ t : Fin 64,
      ∀ h : 512 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨512 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow09 :
    ∀ t : Fin 64,
      ∀ h : 576 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨576 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow10 :
    ∀ t : Fin 64,
      ∀ h : 640 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨640 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow11 :
    ∀ t : Fin 64,
      ∀ h : 704 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨704 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow12 :
    ∀ t : Fin 64,
      ∀ h : 768 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨768 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow13 :
    ∀ t : Fin 64,
      ∀ h : 832 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨832 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow14 :
    ∀ t : Fin 64,
      ∀ h : 896 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨896 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow15 :
    ∀ t : Fin 64,
      ∀ h : 960 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨960 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow16 :
    ∀ t : Fin 64,
      ∀ h : 1024 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨1024 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow17 :
    ∀ t : Fin 64,
      ∀ h : 1088 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨1088 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow18 :
    ∀ t : Fin 64,
      ∀ h : 1152 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨1152 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow19 :
    ∀ t : Fin 64,
      ∀ h : 1216 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨1216 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow20 :
    ∀ t : Fin 64,
      ∀ h : 1280 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨1280 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow21 :
    ∀ t : Fin 64,
      ∀ h : 1344 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨1344 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow22 :
    ∀ t : Fin 64,
      ∀ h : 1408 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨1408 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow23 :
    ∀ t : Fin 64,
      ∀ h : 1472 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨1472 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedRow24 :
    ∀ t : Fin 64,
      ∀ h : 1536 + t.val < 1596,
        candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨1536 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily18BundledMultiplePackedCover (r : Fin 1596) :
    candidate12OrthogonalFamily18BundledMultiplePackedRow r :=
  by
  let b : Fin 25 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 25,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 1596,
          candidate12OrthogonalFamily18BundledMultiplePackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow00
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow01
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow02
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow03
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow04
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow05
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow06
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow07
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow08
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow09
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow10
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow11
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow12
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow13
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow14
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow15
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow16
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow17
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow18
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow19
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow20
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow21
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow22
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow23
    · exact candidate12OrthogonalFamily18BundledMultiplePackedRow24
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12OrthogonalFamily18BundledMultiplePacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalMultipleGuard ⟨n % 1596, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12OrthogonalFamily18BundledTail.multipleCost
          ⟨n % 1596, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12OrthogonalFamily18BundledMatrix.toQuadraticForm' (19 * n) := by
  exact
    represents_scaled_initial (C :=
      candidate12OrthogonalFamily18BundledMultiplePackedCoeff) (s := 19) (P := 1596)
      (by decide) candidate12OrthogonalFamily18BundledTail.multipleCost
      nineteenNaturalMultipleGuard
      candidate12OrthogonalFamily18BundledMultiplePackedOffset (v :=
      candidate12OrthogonalFamily18BundledMultiplePackedV) (target :=
      candidate12OrthogonalFamily18BundledMultiplePackedN) (edge :=
      candidate12OrthogonalFamily18BundledMultiplePackedE) (step :=
      candidate12OrthogonalFamily18BundledMultiplePackedS) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
      candidate12OrthogonalFamily18BundledMultiplePackedCover n hn hg hb

theorem candidate12OrthogonalFamily18Bundled_universal :
    Universal candidate12OrthogonalFamily18BundledMatrix.toQuadraticForm' :=
  candidate12OrthogonalFamily18BundledTail.universal_of_represented_initials
    candidate12OrthogonalFamily18BundledUnitPacked_initial
    candidate12OrthogonalFamily18BundledMultiplePacked_initial

theorem candidate12OrthogonalFamily18Bundled_universal_of_comp {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (_hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate12OrthogonalFamily18BundledMatrix.toQuadraticForm') :
    Universal Q := by
  apply universal_of_comp f
  rw [hf]
  exact candidate12OrthogonalFamily18Bundled_universal

end Freely290
