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

/-! # Candidate 12 orthogonal 00 bundled

Finite checks and representation data for escalation candidate 12.
-/

@[expose] public section
namespace Freely290

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 00 bundled matrix. -/
def candidate12Orthogonal00BundledMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -5], ![0, 2, -1, -3], ![0, 0, 3, 5], ![0, 0, 0, 10]]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 00 bundled unit masks.
-/
def candidate12Orthogonal00BundledUnitMasks : List ShiftMaskRow :=
  [⟨0, 0xaeeeeee6eeeea6ee6eaee⟩, ⟨1, 0x400000080000480080400⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 00 bundled unit. -/
def candidate12Orthogonal00BundledUnit (r : Fin 84) : ℕ :=
  ShiftMaskRow.select candidate12Orthogonal00BundledUnitMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 00 bundled multiple masks.
-/
def candidate12Orthogonal00BundledMultipleMasks : List ShiftMaskRow :=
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
          0x888000002222042,
          0x44008880000022260444008808000002222044440ac880000022220444420888,
          0x0000022220444408808040002222044440848800000222204044088800000022,
          0x2204440088880402022220444408888400002222040442888800000222200440,
          0x0888800000222204404080880000022220464428880000002226044440888800,
          0x0202222044440a08840000222204444008800000022220044408808000202222,
          0x0440408c8840000222204644088880000022260044408888040002222044040a
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x82400048024,
          0x8004020082404048020804402028040004802080040200824000480208004020,
          0x0824000480208044020282000048020800480008240004800480040200824040,
          0x0802080040200804000480208004000082400048020800402008240404802080,
          0x0402008000004822080008200824000480008004020082400008020800402008,
          0x2000048020800482008240004800080040200824000080208044020282400048,
          0x2208000020082400048020800402008240004802080040200824000482208000
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x22000040000800,
          0x000000200004000000006000820000000008000000002000040000c000000002,
          0x00006000080000000820004000008000000022000040000800000000e0000600,
          0x0000004000020000400008000000022000040000800000000200004000000004,
          0x000020004400008004000002000040000c00000000a000040000800020000200,
          0x04400008000000002000040000800000000a0000400008000000082000000000,
          0x8004000002000040000800000000600006000080002000020000400008004000
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x8000000000000800000000000004000000000000000000000000000008000,
          0x0000000000000000200000040000000000000000000000000000000000000000,
          0x0080000000000020000000000000000000000000000000000000400000084000,
          0x0020000200000000000000000000000000000000000000000040000000020000,
          0x0000000000000000000000000000000080000040000400400000000000040000,
          0x0000000000000000000000000000000400000000000000000000000000000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x40000800000000,
          0x2000000000800000000200004000080000000020000400000000000002000044,
          0x0008000000002000040000800000000200004000000000000020000400008000,
          0x0000020000400008000000002000040000800000400200004000080000000020,
          0x0004000080000000020000400008000000002000000000800000000200004000,
          0x0800000000200004000080000000020000400008000000002000040000800000,
          0x0002000040000000000000200000000080000000020000400008000000002000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x40000000000000000000000000000000000000000008000000000000000,
          0x0000000000000000000000000000000000000000080000002000000000000000,
          0x0000000000000000000000000000000000000000004000000000000000000000,
          0x0000000000000000000040000000000000200000040000000000000000000000,
          0x0000000000000000000000000002000000000000000000000000000000000000,
          0x0000004000000800000000000004000000000000000000000000000000000004
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x200000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x4000000000000000000000000000000000000000000000000000000000000000,
          3 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨14, 0x4000000000000000000000000⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 00 bundled multiple. -/
def candidate12Orthogonal00BundledMultiple (r : Fin 1596) : ℕ :=
  ShiftMaskRow.select candidate12Orthogonal00BundledMultipleMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 00 bundled tail. -/
def candidate12Orthogonal00BundledTail :
    NineteenMultipleNaturalTailCertificate candidate12Orthogonal00BundledMatrix
    where
  coefficient := 241
  change := ![![1, 0, 0, 85], ![0, 1, 0, 3], ![0, 0, 1, -17], ![0, 0, 0, 38]]
  change_checked := by decide +kernel
  unitRows := candidate12Orthogonal00BundledUnit
  multipleRows := candidate12Orthogonal00BundledMultiple
  unit_checked :=
    nineteenMaskUnitBlock 241 candidate12Orthogonal00BundledUnitMasks (by decide +kernel)
      (by decide +kernel)
  multiple_checked :=
    nineteenMaskMultipleBlock 241 candidate12Orthogonal00BundledMultipleMasks
      (by decide +kernel) (by decide +kernel)

open BitPlane

private def candidate12Orthogonal00BundledUnitPackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -5, -1, -3, 5⟩

private def candidate12Orthogonal00BundledUnitPackedV : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[
      0xd00004008814407163,
      0xb7cbfc9c4108901c0402856c8b502fbb7beffa6fecb7889eb200000920827120
    ],
        freelyPackedNat%[
            0x4818ffb7a262f27c12,
            0x283595d9cc4e52e157b0a9fce9328dc500c6c1892d7910d6c8065220195a5a52
          ],
        freelyPackedNat%[
            0x907cb26300febbb292,
            0x113aadb8f4d8a8ebe0bd4b0d99ee60fa4a2e3faf20c0a8cb70328540edc12962
          ],
        freelyPackedNat%[
            0x60e1607e966839398d,
            0xc81c0130a1baec2bf21ddb84dee2877f3b970a0e9801521fc70214a9219c5614
          ],
        freelyPackedNat%[
            0x4d7bffa0a23741fa9d,
            0xe70045e5053b7a45085cf40c3b88700f7b700b8bdfff805db8608709d2007560
          ],
        freelyPackedNat%[
            0x69bfcfdc188001eafe,
            0xfefeba0005fbfefc66a2000c6feeff7084000babd77c7a8000620fa8fbff8000
          ],
        freelyPackedNat%[
            0x920000000000020400,
            0x000000000800000000000013000000000000345000000000001c600000000000
          ]],
      [0x200000000000000000001000000000000000005200000000000000001,
        freelyPackedNat%[
            0x4100000000,
            0x0000000000000100000000000001000000000000000000200000000600000000
          ],
        freelyPackedNat%[
            0x4000000000,
            0x0000000002000000000000000001000000000000000004000000001200000008
          ],
        freelyPackedNat%[
            0x4000000000,
            0x0000000200000000000000000001000000000000000005200000000400000000
          ],
        0x100000000000000000000000000000000000001000000000000]⟩,
    ⟨[freelyPackedNat%[
        0x2c4a3c174f2ea40000,
        0x000000000ec505ab95190b20000000000000000000000000000191f60c20a898
      ],
        freelyPackedNat%[
            0x2c5a18124e06202840,
            0x0106800582c000a91118001000128009104309806900040a000111940c20a818
          ],
        freelyPackedNat%[
            0xc5800114d0c800a03,
            0x0103400c028100aa84180a0c0218808b01ec0b04048149060201111604002010
          ],
        freelyPackedNat%[
            0x284230034208800341,
            0x0001000802450582910000088003808b108801a04a820132000100000c200008
          ],
        freelyPackedNat%[
            0x204030014500000043,
            0x0141400204c0000391010000004000804000002008830120000000a004000880
          ],
        freelyPackedNat%[
            0x40000000000000100,
            0x0000000002040100000000008011000000000004200000000001905600000000
          ]],
      [freelyPackedNat%[
          0xd3a5c3e8b0d1580080,
          0x00100000013afa546ae674c010000000000000000000000000fe6e09f3df5766
        ],
        freelyPackedNat%[
            0x41248260a0804a0490,
            0x28b0014000081a000200304070202e6400002040806890c068c84400024b5403
          ],
        freelyPackedNat%[
            0xc2a08288a0800ac424,
            0xd038007020386050404650405ca018040410401090303000056e2e00a2984222
          ],
        freelyPackedNat%[
            0x81a48188a04003c0a4,
            0x42302c204120e2040060048074047834a000b45a806432c1bc72080030040044
          ],
        freelyPackedNat%[
            0x9020c108b041001484,
            0x8028145000004a004244200100805a44a00004000018204040086009e1415700
          ],
        freelyPackedNat%[
            0x41840020000001d030,
            0x18800000010290100800000075240000000000000000800000620a0000000000
          ]]⟩,
    ⟨[],
      [freelyPackedNat%[
          0x27e5cb6d77cb3fae1f,
          0x6c26cbe5b6e34b20fbed60936caef44f975a4fd2736d7adb4d7bfbb6df6d86de
        ],
        freelyPackedNat%[
            0xfec97d9a5e77b2db2d,
            0xd66b7e3edbe6d0ed7dfe4dafa76b61deffac9e7f559e4b6dd7373b9cfdb6cb7c
          ],
        freelyPackedNat%[
            0x480210a48008041040,
            0x32803508402d249604001e4801900ba0288120a5082290202040044200021000
          ],
        freelyPackedNat%[
            0x400110000000,
            0x01000080003006000000000000000e0000000000a00004000008804100402000
          ],
        freelyPackedNat%[
            0x20000000000,
            0x0000000000000000000000000000000000000000000004000000000100000000
          ]]⟩,
    ⟨[],
      [freelyPackedNat%[
          0x1000000000400080,
          0x0010000000000000000080001000000000400000000000000080000000000001
        ]]⟩⟩

private def candidate12Orthogonal00BundledUnitPackedN : Words :=
  [0x3fffffffffffff00000000000001fffffffffffffffffffffffffff80000000000000,
    freelyPackedNat%[
        0xffffffffffffffffff,
        0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      ],
    freelyPackedNat%[
        0xaaaaaaaaaaaaa95555,
        0x555555555555555555555555555555555555555555555555552aaaaaaaaaaaaa
      ],
    freelyPackedNat%[
        0x333333333333326666,
        0x6666666669999999999999866666666666666666666666666633333333333333
      ],
    freelyPackedNat%[
        0x96969696969696d2d2,
        0xd2d2d2d2db4b4b4b4b4b4b52d2d2d2d2d2d2d2d2d2d2d2d2d296969696969696
      ],
    freelyPackedNat%[
        0xdb24db24db24d89b64,
        0x9b649b64926d926d926d92649b649b649b649b649b649b649b24db24db24db24
      ],
    freelyPackedNat%[
        0x496db692496db5b6d2,
        0x492db6d24924b6db4924b6d2492db6d2492db6d2492db6d2496db692496db692
      ],
    freelyPackedNat%[
        0x924924db6db6dadb64,
        0x9249249b6db6db6d9249249b6db6db649249249b6db6db64924924db6db6db24
      ],
    freelyPackedNat%[
        0xe38e38e38e38e31c78,
        0xe38e38e38e38e38e1c71c71c71c71c78e38e38e38e38e3871c71c71c71c71c38
      ],
    freelyPackedNat%[
        0x3f03f03f03f001f80,
        0xfc0fc0fc003f03f01f81f8007e07e07f03f000fc0fc0fc07e001f81f81f81fc0
      ],
    freelyPackedNat%[
        0x3ffc003ffc0001fff,
        0x000fff00003ffc001ffe00007ff8007ffc0000fff000fff80001ffe001ffe000
      ],
    freelyPackedNat%[
        0x3fffffc0000001fff,
        0xfff00000003fffffe00000007fffff80000000ffffff00000001fffffe000000
      ],
    freelyPackedNat%[
        0xfc000000000003e000,
        0x000000000fc000000000001f8000000000003f0000000000007e000000000000
      ]]

private def candidate12Orthogonal00BundledUnitPackedE : ℕ :=
  freelyPackedNat%[
      0x7ffffffffffffdffff,
      0xfffffffff7ffffffffffffefffffffffffffdfffffffffffffbfffffffffffff
    ]

private def candidate12Orthogonal00BundledUnitPackedS : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate12Orthogonal00BundledUnitPackedOffset (r : Fin 84) : ℕ :=
  (if r.val < 42 then
    (if r.val < 21 then
      (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55, 55, 55, 55, 55, 55, 55, 55, 55, 110] :
            Array (ℕ)).getD
        r.val 0
    else
      (#[110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 110, 165, 165, 165, 220, 220,
              220, 220, 220, 220, 220] :
            Array (ℕ)).getD
        (r.val - 21) 0)
  else
    (if r.val < 63 then
      (#[220, 220, 220, 220, 220, 220, 220, 220, 220, 220, 220, 220, 220, 220, 274, 274,
              274, 274, 274, 274, 274] :
            Array (ℕ)).getD
        (r.val - 42) 0
    else
      (#[274, 274, 274, 274, 274, 274, 274, 274, 274, 274, 274, 274, 274, 274, 274, 274,
              274, 274, 274, 274, 328] :
            Array (ℕ)).getD
        (r.val - 63) 0))

private def candidate12Orthogonal00BundledUnitPackedRow (r : Fin 84) : Prop :=
  nineteenNaturalUnitGuard r = true →
    rangeCheck 1 84 (candidate12Orthogonal00BundledTail.unitCost r) r.val
        (candidate12Orthogonal00BundledUnitPackedOffset r)
        candidate12Orthogonal00BundledUnitPackedE
        candidate12Orthogonal00BundledUnitPackedN =
      true

private instance (r : Fin 84) :
    Decidable (candidate12Orthogonal00BundledUnitPackedRow r) := by
  unfold candidate12Orthogonal00BundledUnitPackedRow; infer_instance

private theorem candidate12Orthogonal00BundledUnitPackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 84, candidate12Orthogonal00BundledUnitPackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledUnitPackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 84,
        candidate12Orthogonal00BundledUnitPackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledUnitPackedCover (r : Fin 84) :
    candidate12Orthogonal00BundledUnitPackedRow r :=
  by
  let b : Fin 2 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 2,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 84,
          candidate12Orthogonal00BundledUnitPackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12Orthogonal00BundledUnitPackedRow00
    · exact candidate12Orthogonal00BundledUnitPackedRow01
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12Orthogonal00BundledUnitPacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalUnitGuard ⟨n % 84, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12Orthogonal00BundledTail.unitCost ⟨n % 84, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12Orthogonal00BundledMatrix.toQuadraticForm' (1 * n) := by
  exact
    represents_scaled_initial (C := candidate12Orthogonal00BundledUnitPackedCoeff) (s :=
      1) (P := 84) (by decide) candidate12Orthogonal00BundledTail.unitCost
      nineteenNaturalUnitGuard candidate12Orthogonal00BundledUnitPackedOffset (v :=
      candidate12Orthogonal00BundledUnitPackedV) (target :=
      candidate12Orthogonal00BundledUnitPackedN) (edge :=
      candidate12Orthogonal00BundledUnitPackedE) (step :=
      candidate12Orthogonal00BundledUnitPackedS) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) candidate12Orthogonal00BundledUnitPackedCover n hn
      hg hb

open BitPlane

private def candidate12Orthogonal00BundledMultiplePackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -5, -1, -3, 5⟩

/-- Chunk 0 of the table `candidate12Orthogonal00BundledMultiplePackedV`. -/
private def candidate12Orthogonal00BundledMultiplePackedVChunk0 : Signed :=
  ⟨[freelyPackedNat%[
      0x1ae0fdea220218f5b08015c7d48cc4812a719,
      0xa94a0501ed638aa51c30968f2f4c3cc1b2a92c015e0f1011bdec706aa740080f,
      0x03a1a55850032986030941240021ffe4b45c40da06defec5d60a61905655131c
    ],
        freelyPackedNat%[
            0x2c345e93fa4104d474e237dfbfa4b0beccedc,
            0xe77b48a02e0f0bb90ad089318caf612d4f88f536469ebea890bcf6b8b0890a78,
            0x46e9cbd4deeb63f4ca596a6896e956abc6099585c2fdffbfea293da4bce4a6bc
          ],
        freelyPackedNat%[
            0x16824bdbbd5b40075c7201da9bb01c6ae6c74,
            0xacedd141845b94505caa00f76f6578034819047feb70ade5a7e848e5aed8b382,
            0x7bf366d35527bace665dc148c0b6c6cb5b44b58fe264547e618b4e758af0da16
          ],
        freelyPackedNat%[
            0x25388f2a86386ffd6d2835d78f31b7fcac251,
            0x6affc68299c08dc4affc2bda294e3e314c30ad6294f4f362c4219ccfbe48972b,
            0x728762db1caed07a22d868e5d5b7712c82bd389f79eceed6d9d8ac80f102bd24
          ],
        freelyPackedNat%[
            0x1aa63c9b5c442dc22dab34a3e82de1db00121,
            0x993d106279289f131db00eaeff27ca4d6fd17229960e985eab280e60ae29759d,
            0xac16683222821802229020a1603775edc379c4c085ba6b71416824f9fed55c10
          ],
        freelyPackedNat%[
            0x3ad6a7b2bb291f9fd0c90f4c221adecd9c105,
            0x8e0404e18d5803b0a7768ab1b349f6a8e3e1f330f5a7668bddf6883148d00187,
            0x220780d002020b62248b016191b5fc8563ede1df3e43ce25ef5b538400205c24
          ],
        freelyPackedNat%[
            0x30d4ac9a096f4c8b0058054e429d0c9514518,
            0xfb2c5ce9dc103734afecafc7efe2ffe931f8dc0c7fd86fd540dc76dac721fdfa,
            0x99a9030d7b6be015c9859686124000301821000016a89fbe0088100100001430
          ],
        freelyPackedNat%[
            0x3ea24ae2ee0b7ed6a9723df79f31332e262ee,
            0xc3cbd30212971829680655040c2600374a0001600606090c1120288009088ae7,
            0x212984924103204442c320c022404070220084800108ec388000188020005854
          ],
        freelyPackedNat%[
            0x10171041050010810810208600608309800b,
            0x04300008606021c6100800181008004684080206380010102603000c30100300,
            0x44000820840401880002c100240000003800180005f6143f0100200400000068
          ],
        0x7fee3c00000000000000000],
      [freelyPackedNat%[
          0x40000040000000000,
          0x0000001400000000000000000000000000020000000000000000010000020000,
          0x0000100000000400100000100000000000000220000000000004000000080000
        ],
        freelyPackedNat%[
            0x800000020400000000000001000,
            0x0000201000004000000000000010000000060080000000000000000000060000,
            0x0000100000100000000000000800000000000200000000000000000000000000
          ],
        freelyPackedNat%[
            0x800000020400000000000001000,
            0x0000200400004000000000000010000000040080000000000000010000020000,
            0x0000100000100400100000100800000000000000000000000004000000000000
          ],
        freelyPackedNat%[
            0x800000020040000000000001000,
            0x0000000000004000000000000010000000060080000000000000010000000000,
            0x0000000000100400102000000000000000000220000000000004000200080000
          ],
        freelyPackedNat%[
            0x8000020000000040000000000,
            0x0000201000004000000000000000000000000080000000000000010000020000,
            0x0000100000100400102000000800000000000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x8000000000c0000000000000000,
            0x0000001000000000000000000000000000000000000000000000000000000000,
            0x0000100000100000000000000000000000000000000000000000000200000000
          ],
        freelyPackedNat%[
            0x800000000000000000000000000,
            0x0000000000000000000000000000000000040080000000000000000000000000,
            0x0000100000000000000000000000000000000020000000000000000000000000
          ]]⟩

/-- Chunk 1 of the table `candidate12Orthogonal00BundledMultiplePackedV`. -/
private def candidate12Orthogonal00BundledMultiplePackedVChunk1 : Signed :=
  ⟨[freelyPackedNat%[
        0x250c080101b480004e5480040020108843805,
        0x14013848a00850828343807108900090681402c0806080620502800000bd02d0,
        0x94d7420e04101222a4e00928998a000a10023100dc01400200c0a8724a200d80
      ],
        freelyPackedNat%[
            0x100140000008820420480020149500103014,
            0x300438442c0842110013802198002080020480010040802001029000201c0006,
            0x1412224e00100021b409099c99000262000e1120d8c91c06d204a43226201390
          ],
        freelyPackedNat%[
            0x20040c4104a08820440440041020408841301,
            0xb400005c8108529381138021d09028800202a2004105804200008000087a6014,
            0x8485740e00140123164821b4090201200004222012013c064288ac526c202650
          ],
        freelyPackedNat%[
            0x424084104b008614a4080020108008842111,
            0x3001300888405291825280205004180040340a01242480428502b500287d4084,
            0x1247708604141d2224212818080a01681008010050454c009440286020200c40
          ],
        freelyPackedNat%[
            0x212c0c000086e801480440000041c08040311,
            0xbc0400408000c0008213816150940c9040122280842080001d009800009000c0,
            0x0457408004040d2014c80180998201480400100080d470029080a00220080400
          ],
        freelyPackedNat%[
            0x50414410192c8210614c0001048040801a14,
            0xf40000100440008000520070008400000a002a80806080029802800020c80002,
            0x06503042040416000240289c00080222140a120006802c044048080200200410
          ],
        freelyPackedNat%[
            0x200c0001002680204c1040041040d00901804,
            0x100128140108d0010041000008140010000402802000002000008100000a00c0,
            0x000014000000000000c00004180000000008000016501800c040000000201810
          ],
        freelyPackedNat%[
            0x8000000200004020080000060140140304,
            0x00002004000000000000000000000000080600c1000500000000000000040004,
            0x0200100000100000002100001800004004000020000804000080000200000000
          ],
        freelyPackedNat%[
            0x1800000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000020018000000000000000000
          ],
        0x100000000000000000000],
      [freelyPackedNat%[
          0x181362340849068aa10b2a102c142b76800c8,
          0x02c8c5a242922c0814ac3880022303298040153e1890238c00910095d4001520,
          0x610889018bc94044491406036610109460b1ccc7200200610120020d81878005
        ],
        freelyPackedNat%[
            0x1a0202265a4806803002378180102036ac40a,
            0x03b2852352872c247400308e0720426800c045360288201d02f4002f07000121,
            0x01088030b3e16004091294024030989529a0001f212281a9092002880147400f
          ],
        freelyPackedNat%[
            0x213e3bac800078800a022f1c4140b44940a2,
            0x0272800042140c4828886604254a41071481402218084e0d00bd422f17008828,
            0x29080910702820444004c4014460300140010cc101028361092053098042402c
          ],
        freelyPackedNat%[
            0x292c18c68480382b0290e69a01603768c468,
            0x01aa06830292010c18205e0824290066818054081810231c20f80284d0009409,
            0x0000800178a08054000602416635fc04e040c841002003982023010080928028
          ],
        freelyPackedNat%[
            0xa91a01e98081682018218f88490022400020,
            0x03c0c4a342a22960088c1a8a210b03001009013402802009400802ca40009108,
            0x0120892051800090401084002250200008110494202082282130108801004008
          ],
        freelyPackedNat%[
            0x92809e9048029000890d000a8021620c482,
            0x03e040000211242060040e8800080061048050201280000c2238025801000401,
            0x6000892108c100cc491080406640881082810c80010201480100008400000028
          ],
        freelyPackedNat%[
            0x91a28852481508210205182690086090400,
            0x012044a1000020002080240a0043810790010438001a18102020402901000121,
            0x21208000020020c0000040400000400028000400000202580100000000000000
          ],
        freelyPackedNat%[
            0x40001400410000000806000000021000082,
            0x0200400200200840200c00000008002500000004000200090000000200000000,
            0x0000000002000000000200002000000000210000000000d00000100500000000
          ],
        freelyPackedNat%[
            0x10000000000000000000000,
            0x0000000000000000000000000000000000000100000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]]⟩

/-- Chunk 2 of the table `candidate12Orthogonal00BundledMultiplePackedV`. -/
private def candidate12Orthogonal00BundledMultiplePackedVChunk2 : Signed :=
  ⟨[freelyPackedNat%[
        0x8080022200001410400580c040400004020,
        0x40400400402000100400128e010000409009000008002000002c002083020808,
        0x0100010080002408010020000000680400400082000000410000400000400040
      ],
        freelyPackedNat%[
            0x1000000454004000000201400805020,
            0xc004000000000010200201000020000080002020080008880000000001060408,
            0x000200020000240800a068822000000001000000000020510000500000000042
          ],
        freelyPackedNat%[
            0x2000000800100040020000400a0008000,
            0x0000000000080080000040000000000020000000200000000000200000000200,
            0x0000000000000000000000000800000020000000060000000000000000000040
          ]],
      [freelyPackedNat%[
          0x224001c848021821000c60281488040130f0c,
          0x090200151542a60540102400d24c18014da20801100f40108340454a10410007,
          0x0c207408106009810000143500818360822d030800014122140b098024103200
        ],
        freelyPackedNat%[
            0x100140088640009032c20400400116600006,
            0x0e8180200010432000e0081022800405028401d8060104063811120040080140,
            0xe21580f436880a1002038041064080020c01c000414d9e82e062004000884030
          ],
        freelyPackedNat%[
            0x10000109000000200410440000000000810,
            0x0000000000003c0010600000201000000000040011000000b800000000100020,
            0x000180000000000010000001100004000020c030802001080100000800000008
          ],
        freelyPackedNat%[
            0x201810200000000000010,
            0x0000000000003c00000020004000000000000400000000010000000000000000,
            0x0000400000000000000004010000020000100030000000000004001000000000
          ],
        freelyPackedNat%[
            0x1000200000000000000,
            0x0000000000000000000000004000000000000000000000010000000000000000,
            0x0000400000400000000000000000000000110000400000000004000000000000
          ],
        freelyPackedNat%[
            0x40000000000800000000000000000,
            0x0000000000002400000020000000000000000000000000000000000000000000,
            0x0000000000000000100000000000000000010000000000000008000000000000
          ],
        freelyPackedNat%[
            0x400000000000000000,
            0x0000000000000000000000004000000000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]]⟩

private def candidate12Orthogonal00BundledMultiplePackedV : BitPlane.Vector :=
  ⟨candidate12Orthogonal00BundledMultiplePackedVChunk0,
   candidate12Orthogonal00BundledMultiplePackedVChunk1,
   candidate12Orthogonal00BundledMultiplePackedVChunk2,
    ⟨[],
      [freelyPackedNat%[
          0x3fffffffbfffffffdfe3ef9fffffffffff7ef,
          0xffffffffffffc3ffff9fdfff9ffffbfffffffbfffffffffe47ffffffffffffff,
          0xfffe3fffffbff7ffeffffbfefffffdffffce3fcfbffffffffff3ffeffff7ffff
        ]]⟩⟩

private def candidate12Orthogonal00BundledMultiplePackedN : Words :=
  [freelyPackedNat%[
      0x7df83df63ff9e3f5f03dff0f8f87f7fe17d0,
      0x1f83f8ff07f8c20f839f0e7e61ff1f7810ff1bff80ff83ffb87fc1ff43fe1fff,
      0xf07e3e071f987fe0fcf40a1eff1beb7ac0ce3e3db800000015eec3ef8dfa9e81
    ],
    freelyPackedNat%[
        0x3e2e7e27dffc6fe0bcfe37ef877fe0bffec3f,
        0xe7ff872ffe873ff7ff70f1dfffb0e6ffefd0e7f7ffa87c5ffff43e2fbfa1e3f7,
        0x8fcde1f8f7e7fa1f1bfbf5f740fe9efd3fbde1ff67fffffffbfd3ed87f4f7f7f
      ],
    freelyPackedNat%[
        0x148b576a69554b75c95492a5a9d54a2aab565,
        0x4d28d5b5ab2a68a52a5abd6baae54cd54a9ab55ad572a89495669bb5d4ca46a5,
        0x5568b5ae5ab294aa31a6a7546acdcd2d95674a694aaaaaaaa3466a9d66e3cb2a
      ],
    freelyPackedNat%[
        0x24ede78caf9a13998d98e349b2e1ac4d2da76,
        0x71b09ab64fb0cece0dec9792ac09e49e6c93559b19bb12f921bb12c9991368c1,
        0x9e7126f49b04d6ccaec8ca668c86f6496679937a74ccccccca673319bc8aedcc
      ],
    freelyPackedNat%[
        0x10752f6246b6a77427ab96c416ab5a6484aed,
        0x2b69cbe2daeba7a56555cd561a94964ad5c6834eb4d149ab136a8a548b56e5ab,
        0x4d2b726db12dbbab89a2592265b34cd8ad64a911d25a5a5a592297436529dba5
      ],
    freelyPackedNat%[
        0x362d62d99d8e6f334065a1dc8a6086dc7ce33,
        0x07243de13de21d9b61231b51677cc13e3cc13b3e334f7986f75a493c852f2c60,
        0xb36730e06f3c3879eb9dc0f1dce2d139dc2c463e8e39c639db100d2f556447e2
      ],
    freelyPackedNat%[
        0x34131fc0e27def10fce18853fe6021fdfd200,
        0xf89c7c90839ebc7720f0574e1f0cab81e34f93067078bb9e0f4606f3ff1f0018,
        0x78af2fe407040e077b73cdf93c94b98143ac1f34e607c1f82d1f41f8b1a95e60
      ],
    freelyPackedNat%[
        0x275a2b72f4a935a57649351550cd3556b60ba,
        0xb516d0d5d2ad16a236ca7c74cb990daaba65e2532595333552575855e84b7955,
        0x22fa54754db112b431596f4596a75e5255f97498eb556aad4faba94ae60e0b34
      ],
    freelyPackedNat%[
        0x783b39cd8cdd9d9f86e3199e00e2619380c3,
        0x3e189ee69cce273b870c606713ee31cccc763c644619c3d85ba45c66cf934199,
        0xc4fd987a89c61cc9c19e7181e747e063a60067e0eb998cce71c3ce8cf80fec38
      ],
    freelyPackedNat%[
        0x28996b72f65b5a8b8a2744a452a52db56bd89,
        0x6ac9cf02cf202e9ed04a7a8c57d5c1ddb5823eda921cf5154ed908fd1917f743,
        0x25d76b124ceac045bc412145edb84053edd70ca0feb4a5a53eb4188ddfd04414
      ],
    freelyPackedNat%[
        0x1e691ae9103b56781afefc0c329cdc0ce7c77,
        0x0639bff140601e79cfb9801c4ff3fe438c0e3e39f1e4110d79fcf70c390fff38,
        0x9c011832cbf9fe3200c0e0c5e3ffbfcc1c011ca0f98c639cfe7fc77400005c0c
      ],
    freelyPackedNat%[
        0x108c536de6ade49210b77eb9df511628abd75,
        0xacef500a1030175ad7bdfaf7f42a0012c6043f5ae5fee7f79522a886100b765a,
        0xded6735f7515214442614081f5bfbfefe9d677ff12d6b5294148288120200828
      ],
    freelyPackedNat%[
        0xe7ab504119b4d960a6efdfbcdcceddb9830c,
        0x8219300630100f39cffbfff3b3d9ffc9bdfdc2c62c02110d3321a8820907fd39,
        0xbdfef7cd3cecdf33bddcdfba2c00002024010ca0164d9364c0c8188320204464
      ],
    freelyPackedNat%[
        0x3ff78efbef84b271e500040840441c3998303,
        0x8639700e70703efffff7ffefeff7ffb873f3fe39e3f9eee2c8dc5771c6e00300,
        0x040010000404010000c3c1801c0000601c011ca0163c70e3c1c8388720205c1c
      ],
    freelyPackedNat%[
        0x3ffffffffe7fffeffffffbf7bfbbe3c667cf0,
        0x79c68ff18f8fc000000000000000000000000200200000000000000000000300,
        0x040010000404010000c3c1803c0000603c011ca01603f01fc1c8388720205c7c
      ],
    freelyPackedNat%[
        0x1085289208a9448a0a48854a52550a1554285,
        0x5529500a505028a5284a0514542a00554a0a00a50a0509151522a88a291489a5,
        0x2128849241112044426160c4164040301629880003555aaa8080100200000828
      ],
    freelyPackedNat%[
        0x210831041132090c1091060c60660c1998309,
        0x8630600c606030c6300c0018180c00618c0c00c60c0610182603000c301801c6,
        0x4601182086060188008181001800004018001000046663330100200400001030
      ],
    freelyPackedNat%[
        0x400001c0001000000000000010200000e,
        0x0000000000000100000000000000000600000300300000000000000000000200,
        0x000000000000000000020000200000002000000000787c3c0000000000000040
      ],
    0x7807fc00000000000000000, 0x7ff80000000000000000000]

private def candidate12Orthogonal00BundledMultiplePackedE : ℕ :=
  freelyPackedNat%[
      0x18c6bccb0cfda6cf0d6cc3a7393b8f1eee1c7,
      0xeb9cb80738381cf39c27028e2e17003be70701f39f038c8e9b91d4471c8e45f3,
      0xb394ce59638b90e62171f0e21f2020381f14ce500bffffffe0e41c4390102e3e
    ]

private def candidate12Orthogonal00BundledMultiplePackedS : List Bool :=
  [false, false, true, false, true, true, true, false, false, true, true, false, true,
    true, true]

/-- Chunk 0 of the table `candidate12Orthogonal00BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal00BundledMultiplePackedOffsetChunk0 (r : Fin 1596) : ℕ :=
  if r.val < 199 then
        (if r.val < 99 then
          (if r.val < 49 then
            (if r.val < 24 then
              (#[0, 0, 1, 7, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 13, 15, 16, 16, 16, 17, 17, 17,
                      18, 19] :
                    Array (ℕ)).getD
                r.val 0
            else
              (#[19, 19, 20, 20, 22, 22, 23, 23, 24, 24, 25, 26, 26, 26, 27, 27, 27, 27,
                      28, 28, 28, 28, 28, 30, 30] :
                    Array (ℕ)).getD
                (r.val - 24) 0)
          else
            (if r.val < 74 then
              (#[30, 30, 31, 35, 35, 36, 36, 36, 36, 36, 37, 38, 38, 38, 38, 38, 38, 40,
                      40, 41, 41, 42, 46, 47, 47] :
                    Array (ℕ)).getD
                (r.val - 49) 0
            else
              (#[47, 47, 48, 48, 48, 49, 50, 50, 50, 50, 50, 50, 52, 53, 53, 53, 57, 58,
                      59, 59, 59, 60, 60, 60, 61] :
                    Array (ℕ)).getD
                (r.val - 74) 0))
        else
          (if r.val < 149 then
            (if r.val < 124 then
              (#[91, 91, 91, 91, 91, 93, 93, 94, 95, 96, 96, 97, 98, 98, 98, 99, 99, 99,
                      99, 100, 100, 100, 100, 102, 104] :
                    Array (ℕ)).getD
                (r.val - 99) 0
            else
              (#[104, 104, 104, 105, 109, 109, 110, 113, 113, 113, 113, 113, 114, 114,
                      114, 114, 114, 114, 116, 118, 119, 119, 120, 126, 127] :
                    Array (ℕ)).getD
                (r.val - 124) 0)
          else
            (if r.val < 174 then
              (#[127, 127, 127, 128, 128, 128, 129, 130, 130, 130, 130, 130, 130, 130,
                      131, 131, 131, 135, 136, 137, 137, 138, 139, 139, 139] :
                    Array (ℕ)).getD
                (r.val - 149) 0
            else
              (#[140, 141, 141, 141, 141, 141, 143, 143, 144, 144, 145, 145, 146, 147,
                      147, 147, 148, 148, 148, 148, 149, 149, 149, 149, 149] :
                    Array (ℕ)).getD
                (r.val - 174) 0)))
      else
        (if r.val < 299 then
          (if r.val < 249 then
            (if r.val < 224 then
              (#[151, 151, 151, 151, 152, 158, 158, 159, 159, 159, 159, 159, 159, 160,
                      160, 160, 161, 161, 161, 163, 163, 164, 164, 165, 169] :
                    Array (ℕ)).getD
                (r.val - 199) 0
            else
              (#[170, 170, 170, 171, 172, 172, 172, 178, 179, 179, 179, 179, 179, 179,
                      179, 180, 180, 180, 184, 186, 187, 187, 187, 187, 187] :
                    Array (ℕ)).getD
                (r.val - 224) 0)
          else
            (if r.val < 274 then
              (#[187, 188, 188, 188, 188, 189, 189, 191, 191, 191, 191, 192, 192, 192,
                      193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193] :
                    Array (ℕ)).getD
                (r.val - 249) 0
            else
              (#[193, 196, 196, 196, 196, 197, 201, 201, 202, 202, 202, 202, 202, 202,
                      203, 203, 204, 204, 204, 204, 206, 206, 206, 206, 207] :
                    Array (ℕ)).getD
                (r.val - 274) 0))
        else
          (if r.val < 349 then
            (if r.val < 324 then
              (#[211, 213, 213, 213, 213, 213, 213, 213, 214, 214, 214, 214, 215, 215,
                      215, 215, 215, 215, 215, 219, 219, 220, 220, 220, 220] :
                    Array (ℕ)).getD
                (r.val - 299) 0
            else
              (#[220, 220, 221, 224, 224, 224, 224, 224, 226, 226, 226, 226, 227, 227,
                      227, 230, 230, 230, 230, 230, 230, 230, 230, 230, 230] :
                    Array (ℕ)).getD
                (r.val - 324) 0)
          else
            (if r.val < 374 then
              (#[230, 230, 232, 232, 232, 232, 233, 237, 237, 238, 241, 241, 241, 241,
                      241, 242, 242, 242, 242, 242, 242, 244, 244, 246, 246] :
                    Array (ℕ)).getD
                (r.val - 349) 0
            else
              (#[247, 251, 251, 251, 251, 251, 251, 251, 251, 252, 255, 255, 255, 255,
                      255, 255, 255, 255, 255, 255, 259, 259, 260, 260, 260] :
                    Array (ℕ)).getD
                (r.val - 374) 0)))

/-- Chunk 1 of the table `candidate12Orthogonal00BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal00BundledMultiplePackedOffsetChunk1 (r : Fin 1596) : ℕ :=
  if r.val < 598 then
        (if r.val < 498 then
          (if r.val < 448 then
            (if r.val < 423 then
              (#[260, 260, 260, 266, 266, 266, 266, 266, 266, 268, 268, 268, 268, 269,
                      269, 269, 270, 270, 270, 270, 270, 270, 270, 270] :
                    Array (ℕ)).getD
                (r.val - 399) 0
            else
              (#[270, 270, 270, 270, 272, 272, 272, 272, 273, 277, 277, 278, 278, 278,
                      278, 278, 278, 279, 279, 279, 279, 279, 279, 281, 281] :
                    Array (ℕ)).getD
                (r.val - 423) 0)
          else
            (if r.val < 473 then
              (#[281, 281, 282, 286, 286, 286, 286, 286, 287, 287, 287, 288, 288, 288,
                      288, 288, 288, 288, 288, 288, 288, 288, 292, 292, 293] :
                    Array (ℕ)).getD
                (r.val - 448) 0
            else
              (#[293, 293, 293, 293, 293, 294, 294, 294, 294, 294, 294, 296, 296, 296,
                      296, 297, 297, 297, 298, 298, 298, 298, 298, 298, 298] :
                    Array (ℕ)).getD
                (r.val - 473) 0))
        else
          (if r.val < 548 then
            (if r.val < 523 then
              (#[298, 298, 298, 298, 298, 300, 300, 300, 300, 302, 306, 306, 307, 307,
                      307, 307, 307, 307, 308, 308, 308, 308, 308, 308, 310] :
                    Array (ℕ)).getD
                (r.val - 498) 0
            else
              (#[310, 310, 310, 311, 315, 315, 315, 318, 318, 318, 318, 318, 319, 319,
                      319, 319, 319, 319, 319, 321, 321, 321, 321, 325, 325] :
                    Array (ℕ)).getD
                (r.val - 523) 0)
          else
            (if r.val < 573 then
              (#[326, 326, 326, 326, 326, 326, 327, 327, 327, 327, 327, 327, 329, 329,
                      329, 329, 330, 330, 330, 333, 333, 333, 333, 333, 333] :
                    Array (ℕ)).getD
                (r.val - 548) 0
            else
              (#[333, 333, 333, 333, 333, 333, 334, 334, 334, 334, 335, 339, 339, 340,
                      340, 340, 340, 340, 340, 341, 341, 341, 341, 341, 341] :
                    Array (ℕ)).getD
                (r.val - 573) 0)))
      else
        (if r.val < 698 then
          (if r.val < 648 then
            (if r.val < 623 then
              (#[342, 342, 343, 343, 344, 350, 350, 350, 350, 350, 350, 350, 350, 351,
                      351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 355] :
                    Array (ℕ)).getD
                (r.val - 598) 0
            else
              (#[355, 356, 356, 356, 356, 356, 356, 362, 362, 362, 362, 362, 363, 364,
                      364, 364, 364, 365, 365, 365, 366, 366, 366, 366, 366] :
                    Array (ℕ)).getD
                (r.val - 623) 0)
          else
            (if r.val < 673 then
              (#[366, 366, 366, 366, 366, 366, 366, 367, 367, 367, 367, 368, 372, 372,
                      373, 373, 373, 373, 373, 373, 374, 374, 374, 374, 374] :
                    Array (ℕ)).getD
                (r.val - 648) 0
            else
              (#[374, 375, 375, 375, 375, 376, 380, 380, 380, 380, 380, 381, 381, 381,
                      387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] :
                    Array (ℕ)).getD
                (r.val - 673) 0))
        else
          (if r.val < 748 then
            (if r.val < 723 then
              (#[391, 392, 393, 393, 393, 393, 393, 393, 394, 394, 394, 394, 395, 395,
                      396, 396, 396, 396, 397, 397, 397, 398, 398, 398, 398] :
                    Array (ℕ)).getD
                (r.val - 698) 0
            else
              (#[398, 398, 398, 398, 398, 398, 398, 398, 399, 399, 399, 399, 400, 404,
                      404, 406, 406, 406, 406, 406, 406, 407, 407, 407, 407] :
                    Array (ℕ)).getD
                (r.val - 723) 0)
          else
            (if r.val < 773 then
              (#[407, 407, 408, 408, 408, 408, 409, 413, 413, 413, 415, 415, 415, 415,
                      415, 416, 416, 416, 416, 416, 416, 416, 416, 417, 417] :
                    Array (ℕ)).getD
                (r.val - 748) 0
            else
              (#[417, 421, 421, 422, 422, 422, 422, 422, 422, 423, 425, 425, 425, 425,
                      425, 427, 427, 427, 427, 428, 428, 428, 429, 429, 429] :
                    Array (ℕ)).getD
                (r.val - 773) 0)))

/-- Chunk 2 of the table `candidate12Orthogonal00BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal00BundledMultiplePackedOffsetChunk2 (r : Fin 1596) : ℕ :=
  if r.val < 997 then
        (if r.val < 897 then
          (if r.val < 847 then
            (if r.val < 822 then
              (#[429, 429, 429, 429, 429, 430, 430, 430, 430, 431, 431, 431, 431, 432,
                      436, 436, 437, 439, 439, 439, 439, 439, 440, 440] :
                    Array (ℕ)).getD
                (r.val - 798) 0
            else
              (#[440, 440, 440, 440, 441, 441, 441, 441, 442, 446, 446, 446, 446, 446,
                      446, 446, 446, 447, 447, 447, 447, 447, 447, 447, 447] :
                    Array (ℕ)).getD
                (r.val - 822) 0)
          else
            (if r.val < 872 then
              (#[447, 447, 447, 451, 451, 452, 452, 452, 457, 457, 457, 458, 458, 458,
                      458, 458, 462, 463, 463, 463, 463, 464, 464, 464, 465] :
                    Array (ℕ)).getD
                (r.val - 847) 0
            else
              (#[465, 465, 465, 465, 465, 465, 465, 465, 465, 465, 465, 466, 466, 466,
                      466, 467, 471, 471, 472, 472, 472, 472, 472, 472, 473] :
                    Array (ℕ)).getD
                (r.val - 872) 0))
        else
          (if r.val < 947 then
            (if r.val < 922 then
              (#[473, 473, 473, 473, 473, 474, 474, 474, 474, 475, 479, 479, 479, 479,
                      479, 479, 479, 479, 480, 480, 480, 480, 480, 480, 480] :
                    Array (ℕ)).getD
                (r.val - 897) 0
            else
              (#[480, 480, 480, 480, 484, 484, 485, 485, 485, 485, 485, 485, 486, 486,
                      486, 486, 486, 486, 487, 487, 487, 487, 488, 488, 488] :
                    Array (ℕ)).getD
                (r.val - 922) 0)
          else
            (if r.val < 972 then
              (#[489, 489, 489, 489, 489, 489, 489, 489, 489, 489, 489, 489, 490, 490,
                      490, 490, 491, 495, 495, 497, 497, 497, 497, 497, 497] :
                    Array (ℕ)).getD
                (r.val - 947) 0
            else
              (#[497, 497, 497, 497, 497, 497, 498, 498, 498, 498, 498, 502, 502, 502,
                      502, 502, 502, 502, 502, 502, 502, 502, 502, 502, 502] :
                    Array (ℕ)).getD
                (r.val - 972) 0)))
      else
        (if r.val < 1097 then
          (if r.val < 1047 then
            (if r.val < 1022 then
              (#[502, 502, 503, 503, 503, 507, 507, 507, 507, 507, 507, 507, 507, 507,
                      507, 507, 507, 507, 507, 509, 509, 509, 509, 509, 509] :
                    Array (ℕ)).getD
                (r.val - 997) 0
            else
              (#[509, 516, 516, 516, 516, 516, 516, 516, 516, 516, 516, 516, 517, 518,
                      518, 518, 518, 518, 522, 522, 522, 522, 522, 522, 522] :
                    Array (ℕ)).getD
                (r.val - 1022) 0)
          else
            (if r.val < 1072 then
              (#[522, 522, 522, 522, 522, 522, 522, 523, 524, 525, 525, 525, 529, 529,
                      529, 529, 529, 529, 529, 529, 529, 529, 529, 529, 529] :
                    Array (ℕ)).getD
                (r.val - 1047) 0
            else
              (#[529, 529, 529, 529, 529, 529, 533, 533, 533, 533, 533, 533, 533, 533,
                      538, 538, 538, 538, 538, 538, 539, 539, 539, 539, 539] :
                    Array (ℕ)).getD
                (r.val - 1072) 0))
        else
          (if r.val < 1147 then
            (if r.val < 1122 then
              (#[539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539,
                      540, 540, 540, 540, 540, 545, 545, 545, 545, 545, 545] :
                    Array (ℕ)).getD
                (r.val - 1097) 0
            else
              (#[545, 545, 545, 545, 545, 545, 545, 545, 546, 546, 546, 546, 547, 551,
                      551, 551, 551, 551, 551, 551, 551, 551, 551, 551, 551] :
                    Array (ℕ)).getD
                (r.val - 1122) 0)
          else
            (if r.val < 1172 then
              (#[551, 551, 551, 551, 551, 551, 551, 555, 555, 555, 555, 555, 555, 555,
                      555, 555, 555, 555, 555, 555, 555, 556, 556, 556, 556] :
                    Array (ℕ)).getD
                (r.val - 1147) 0
            else
              (#[556, 556, 556, 556, 556, 556, 556, 556, 556, 556, 556, 556, 556, 556,
                      556, 558, 558, 558, 558, 559, 563, 563, 563, 563, 563] :
                    Array (ℕ)).getD
                (r.val - 1172) 0)))

/-- Chunk 3 of the table `candidate12Orthogonal00BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal00BundledMultiplePackedOffsetChunk3 (r : Fin 1596) : ℕ :=
  if r.val < 1396 then
        (if r.val < 1296 then
          (if r.val < 1246 then
            (if r.val < 1221 then
              (#[563, 563, 563, 563, 563, 563, 563, 563, 563, 564, 564, 564, 564, 564,
                      568, 569, 569, 571, 571, 571, 571, 571, 571, 571] :
                    Array (ℕ)).getD
                (r.val - 1197) 0
            else
              (#[571, 571, 571, 571, 571, 571, 571, 571, 571, 575, 575, 575, 575, 575,
                      575, 575, 575, 575, 575, 575, 575, 575, 575, 576, 576] :
                    Array (ℕ)).getD
                (r.val - 1221) 0)
          else
            (if r.val < 1271 then
              (#[576, 576, 576, 576, 576, 576, 576, 576, 576, 576, 576, 576, 576, 576,
                      576, 576, 577, 578, 578, 578, 578, 578, 581, 581, 581] :
                    Array (ℕ)).getD
                (r.val - 1246) 0
            else
              (#[581, 581, 581, 581, 581, 581, 581, 581, 581, 581, 581, 582, 585, 585,
                      585, 585, 588, 588, 588, 588, 588, 588, 588, 588, 588] :
                    Array (ℕ)).getD
                (r.val - 1271) 0))
        else
          (if r.val < 1346 then
            (if r.val < 1321 then
              (#[590, 590, 590, 590, 590, 590, 590, 590, 590, 590, 593, 593, 593, 593,
                      593, 593, 593, 593, 593, 593, 593, 593, 593, 594, 595] :
                    Array (ℕ)).getD
                (r.val - 1296) 0
            else
              (#[595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595, 595,
                      595, 595, 595, 595, 596, 596, 596, 596, 596, 601, 601] :
                    Array (ℕ)).getD
                (r.val - 1321) 0)
          else
            (if r.val < 1371 then
              (#[601, 601, 601, 601, 601, 601, 601, 601, 601, 601, 601, 601, 602, 602,
                      602, 602, 602, 605, 605, 605, 605, 605, 605, 605, 605] :
                    Array (ℕ)).getD
                (r.val - 1346) 0
            else
              (#[605, 605, 605, 605, 605, 605, 605, 605, 605, 605, 605, 608, 608, 608,
                      608, 608, 608, 608, 608, 608, 608, 608, 608, 608, 608] :
                    Array (ℕ)).getD
                (r.val - 1371) 0)))
      else
        (if r.val < 1496 then
          (if r.val < 1446 then
            (if r.val < 1421 then
              (#[609, 609, 609, 609, 609, 609, 609, 609, 609, 609, 609, 609, 609, 609,
                      609, 609, 609, 609, 609, 611, 611, 611, 611, 611, 614] :
                    Array (ℕ)).getD
                (r.val - 1396) 0
            else
              (#[614, 621, 621, 621, 621, 621, 621, 621, 621, 621, 621, 621, 621, 622,
                      622, 622, 622, 622, 625, 626, 626, 626, 626, 626, 626] :
                    Array (ℕ)).getD
                (r.val - 1421) 0)
          else
            (if r.val < 1471 then
              (#[626, 626, 626, 626, 626, 626, 626, 626, 627, 628, 628, 628, 631, 631,
                      631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631] :
                    Array (ℕ)).getD
                (r.val - 1446) 0
            else
              (#[631, 633, 633, 633, 633, 633, 633, 633, 633, 633, 633, 633, 633, 633,
                      633, 633, 633, 633, 633, 633, 634, 634, 634, 634, 634] :
                    Array (ℕ)).getD
                (r.val - 1471) 0))
        else
          (if r.val < 1546 then
            (if r.val < 1521 then
              (#[637, 637, 637, 637, 637, 637, 637, 637, 637, 637, 637, 637, 637, 637,
                      638, 638, 638, 638, 638, 643, 643, 643, 643, 643, 643] :
                    Array (ℕ)).getD
                (r.val - 1496) 0
            else
              (#[643, 643, 643, 645, 645, 645, 645, 645, 645, 645, 645, 645, 645, 648,
                      648, 648, 648, 648, 648, 648, 648, 648, 648, 648, 648] :
                    Array (ℕ)).getD
                (r.val - 1521) 0)
          else
            (if r.val < 1571 then
              (#[648, 648, 649, 649, 649, 649, 649, 649, 649, 649, 649, 649, 649, 649,
                      649, 649, 649, 649, 649, 649, 649, 650, 650, 650, 650] :
                    Array (ℕ)).getD
                (r.val - 1546) 0
            else
              (#[650, 653, 653, 653, 653, 653, 653, 653, 653, 653, 653, 653, 653, 653,
                      653, 654, 654, 654, 654, 655, 658, 658, 658, 658, 658] :
                    Array (ℕ)).getD
                (r.val - 1571) 0)))

private def candidate12Orthogonal00BundledMultiplePackedOffset (r : Fin 1596) : ℕ :=
  (if r.val < 798 then
    (if r.val < 399 then candidate12Orthogonal00BundledMultiplePackedOffsetChunk0 r else
      candidate12Orthogonal00BundledMultiplePackedOffsetChunk1 r) else
    (if r.val < 1197 then candidate12Orthogonal00BundledMultiplePackedOffsetChunk2 r else
      candidate12Orthogonal00BundledMultiplePackedOffsetChunk3 r))

private def candidate12Orthogonal00BundledMultiplePackedRow (r : Fin 1596) : Prop :=
  nineteenNaturalMultipleGuard r = true →
    rangeCheck 19 1596 (candidate12Orthogonal00BundledTail.multipleCost r) r.val
        (candidate12Orthogonal00BundledMultiplePackedOffset r)
        candidate12Orthogonal00BundledMultiplePackedE
        candidate12Orthogonal00BundledMultiplePackedN =
      true

private instance (r : Fin 1596) :
    Decidable (candidate12Orthogonal00BundledMultiplePackedRow r) := by
  unfold candidate12Orthogonal00BundledMultiplePackedRow; infer_instance

private theorem candidate12Orthogonal00BundledMultiplePackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow02 :
    ∀ t : Fin 64,
      ∀ h : 128 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨128 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow03 :
    ∀ t : Fin 64,
      ∀ h : 192 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨192 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow04 :
    ∀ t : Fin 64,
      ∀ h : 256 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨256 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow05 :
    ∀ t : Fin 64,
      ∀ h : 320 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨320 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow06 :
    ∀ t : Fin 64,
      ∀ h : 384 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨384 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow07 :
    ∀ t : Fin 64,
      ∀ h : 448 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨448 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow08 :
    ∀ t : Fin 64,
      ∀ h : 512 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨512 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow09 :
    ∀ t : Fin 64,
      ∀ h : 576 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨576 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow10 :
    ∀ t : Fin 64,
      ∀ h : 640 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨640 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow11 :
    ∀ t : Fin 64,
      ∀ h : 704 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨704 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow12 :
    ∀ t : Fin 64,
      ∀ h : 768 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨768 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow13 :
    ∀ t : Fin 64,
      ∀ h : 832 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨832 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow14 :
    ∀ t : Fin 64,
      ∀ h : 896 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨896 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow15 :
    ∀ t : Fin 64,
      ∀ h : 960 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨960 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow16 :
    ∀ t : Fin 64,
      ∀ h : 1024 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨1024 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow17 :
    ∀ t : Fin 64,
      ∀ h : 1088 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨1088 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow18 :
    ∀ t : Fin 64,
      ∀ h : 1152 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨1152 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow19 :
    ∀ t : Fin 64,
      ∀ h : 1216 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨1216 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow20 :
    ∀ t : Fin 64,
      ∀ h : 1280 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨1280 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow21 :
    ∀ t : Fin 64,
      ∀ h : 1344 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨1344 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow22 :
    ∀ t : Fin 64,
      ∀ h : 1408 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨1408 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow23 :
    ∀ t : Fin 64,
      ∀ h : 1472 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨1472 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedRow24 :
    ∀ t : Fin 64,
      ∀ h : 1536 + t.val < 1596,
        candidate12Orthogonal00BundledMultiplePackedRow ⟨1536 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal00BundledMultiplePackedCover (r : Fin 1596) :
    candidate12Orthogonal00BundledMultiplePackedRow r :=
  by
  let b : Fin 25 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 25,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 1596,
          candidate12Orthogonal00BundledMultiplePackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12Orthogonal00BundledMultiplePackedRow00
    · exact candidate12Orthogonal00BundledMultiplePackedRow01
    · exact candidate12Orthogonal00BundledMultiplePackedRow02
    · exact candidate12Orthogonal00BundledMultiplePackedRow03
    · exact candidate12Orthogonal00BundledMultiplePackedRow04
    · exact candidate12Orthogonal00BundledMultiplePackedRow05
    · exact candidate12Orthogonal00BundledMultiplePackedRow06
    · exact candidate12Orthogonal00BundledMultiplePackedRow07
    · exact candidate12Orthogonal00BundledMultiplePackedRow08
    · exact candidate12Orthogonal00BundledMultiplePackedRow09
    · exact candidate12Orthogonal00BundledMultiplePackedRow10
    · exact candidate12Orthogonal00BundledMultiplePackedRow11
    · exact candidate12Orthogonal00BundledMultiplePackedRow12
    · exact candidate12Orthogonal00BundledMultiplePackedRow13
    · exact candidate12Orthogonal00BundledMultiplePackedRow14
    · exact candidate12Orthogonal00BundledMultiplePackedRow15
    · exact candidate12Orthogonal00BundledMultiplePackedRow16
    · exact candidate12Orthogonal00BundledMultiplePackedRow17
    · exact candidate12Orthogonal00BundledMultiplePackedRow18
    · exact candidate12Orthogonal00BundledMultiplePackedRow19
    · exact candidate12Orthogonal00BundledMultiplePackedRow20
    · exact candidate12Orthogonal00BundledMultiplePackedRow21
    · exact candidate12Orthogonal00BundledMultiplePackedRow22
    · exact candidate12Orthogonal00BundledMultiplePackedRow23
    · exact candidate12Orthogonal00BundledMultiplePackedRow24
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12Orthogonal00BundledMultiplePacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalMultipleGuard ⟨n % 1596, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12Orthogonal00BundledTail.multipleCost
          ⟨n % 1596, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12Orthogonal00BundledMatrix.toQuadraticForm' (19 * n) := by
  exact
    represents_scaled_initial (C := candidate12Orthogonal00BundledMultiplePackedCoeff)
      (s := 19) (P := 1596) (by decide) candidate12Orthogonal00BundledTail.multipleCost
      nineteenNaturalMultipleGuard candidate12Orthogonal00BundledMultiplePackedOffset
      (v := candidate12Orthogonal00BundledMultiplePackedV) (target :=
      candidate12Orthogonal00BundledMultiplePackedN) (edge :=
      candidate12Orthogonal00BundledMultiplePackedE) (step :=
      candidate12Orthogonal00BundledMultiplePackedS) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
      candidate12Orthogonal00BundledMultiplePackedCover n hn hg hb

theorem candidate12Orthogonal00Bundled_universal :
    Universal candidate12Orthogonal00BundledMatrix.toQuadraticForm' :=
  candidate12Orthogonal00BundledTail.universal_of_represented_initials
    candidate12Orthogonal00BundledUnitPacked_initial
    candidate12Orthogonal00BundledMultiplePacked_initial

theorem candidate12Orthogonal00Bundled_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate12Orthogonal00BundledMatrix.toQuadraticForm') :
    Universal Q := by
  apply universal_of_comp f
  rw [hf]
  exact candidate12Orthogonal00Bundled_universal

end Freely290
