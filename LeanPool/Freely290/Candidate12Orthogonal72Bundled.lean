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

/-! # Candidate 12 orthogonal 72 bundled

Finite checks and representation data for escalation candidate 12.
-/

@[expose] public section
namespace Freely290

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 72 bundled matrix. -/
def candidate12Orthogonal72BundledMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, 0], ![0, 2, -1, 0], ![0, 0, 3, -2], ![0, 0, 0, 10]]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 72 bundled unit masks.
-/
def candidate12Orthogonal72BundledUnitMasks : List ShiftMaskRow :=
  [⟨0, 0xaeeeeee6eeeea6ee6eaee⟩, ⟨1, 0x400000080000400080400⟩, ⟨2, 0x80000000⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 72 bundled unit. -/
def candidate12Orthogonal72BundledUnit (r : Fin 84) : ℕ :=
  ShiftMaskRow.select candidate12Orthogonal72BundledUnitMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 72 bundled multiple masks.
-/
def candidate12Orthogonal72BundledMultipleMasks : List ShiftMaskRow :=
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
          0x848080800200026,
          0x240484808080420200426048482808000020240404c48080800200024240484c,
          0x08080020200424048482808002020240404c48080800202024240484c0808042,
          0x0202424048480808002020242404848080800202024240484808480420202424,
          0x04a48080800202024240484808080020202424048480808002020242404a4808,
          0x0800002024240484808080020002424048480848002020042404848080800202,
          0x0240404c48080800202026240484c08480020202426048480808000020242404
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x82000040060800,
          0x8000082002040064820c000082002040060800c000080000040060c00c000082,
          0x002040060800c000282002040020800c000082002040060800c0000820020600,
          0x40800c000082002200020800c000080002040060800c000082002040060800c0,
          0x00082002040060800c000080002040060c028000082002040044800c00008200,
          0x2000060800c000082000040060800c000082002040040820c000082002200060,
          0x800c0000820020400608008000082002060060800c000082002040020800c000
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x2002040,
          0x4008000000002000040000800000000220004000080000000000020400028000,
          0x0000020000400008000040002000040000800000000000004000080000000020,
          0x0004000080000400020000400008000400002000040002800000000200004000,
          0x0800000000200004000080000000020000404008000000002020040000800000,
          0x0202000040000a00040000200004000080000000020200400008000000002000,
          0x040000800040000000004040080000000020040400008000040002200040000a
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x4000000000000000020000000000000000000000000,
          0x0000200000000000000000000000000200000000000000000000000000000000,
          0x0000000000000000000000000000002000000000400000000000000000000000,
          0x0000000000000020000000020000000000000000000000000000000020000000,
          0x0040000000000000000000000000000000000000000000000040000000040000,
          0x2000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x20000400008000,
          0x0000000000400008000000002000040000800000020200004020080000000020,
          0x0004000080000000020000400008000000002000040000800000000200004000,
          0x0800000000200004000080000000020000400008000000002000040000800000,
          0x0002000040000800000000200004000080000020000000400008000000002000,
          0x0400008000000002000040000800000000200004000080000000020000400008,
          0x0002000020000402008000000000000040000800000000200004000080000000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x20000000000000000000000000000000000000000020000000000000000,
          0x0000000000000040000000000000000000000000000000000000000000000000,
          0x0000000000000000000400000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000020000000000000000000000,
          0x0000000000000000000200000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000402000000
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x2000000000,
          0x0000000000000000000000000000000000000000000020000000000000000000,
          0x0000000000000000000000000040000000000000000200000000000000000000,
          0x0000000000000000400000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000200000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨8,
      freelyPackedNat%[
          0x2000000000000000000000000000000000000000000000000000000000000000,
          3 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨9, freelyPackedNat%[
        0x200000000,
        0x0000000000000000000000000000000000000000000000000000000000000000
      ]⟩,
    ⟨10, 0x2000000000000000000000000000000000000⟩,
    ⟨14,
      freelyPackedNat%[
          0x200000000000000000000000000000000000000000000000000000,
          4 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨16,
      freelyPackedNat%[
          0x200000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 72 bundled multiple. -/
def candidate12Orthogonal72BundledMultiple (r : Fin 1596) : ℕ :=
  ShiftMaskRow.select candidate12Orthogonal72BundledMultipleMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal 72 bundled tail. -/
def candidate12Orthogonal72BundledTail :
    NineteenMultipleNaturalTailCertificate candidate12Orthogonal72BundledMatrix
    where
  coefficient := 183
  change := ![![1, 0, 0, 3], ![0, 1, 0, 1], ![0, 0, 1, 7], ![0, 0, 0, 19]]
  change_checked := by decide +kernel
  unitRows := candidate12Orthogonal72BundledUnit
  multipleRows := candidate12Orthogonal72BundledMultiple
  unit_checked :=
    nineteenMaskUnitBlock 183 candidate12Orthogonal72BundledUnitMasks (by decide +kernel)
      (by decide +kernel)
  multiple_checked :=
    nineteenMaskMultipleBlock 183 candidate12Orthogonal72BundledMultipleMasks
      (by decide +kernel) (by decide +kernel)

open BitPlane

private def candidate12Orthogonal72BundledUnitPackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, 0, -1, 0, -2⟩

private def candidate12Orthogonal72BundledUnitPackedV : BitPlane.Vector :=
  ⟨⟨[freelyPackedNat%[
      0x1002205001dbe5fe4e2203808040,
      0xaeb6dbe797fbd4ffee7e7f4624aafb26d40beedefbff65bc44f5900920827120
    ],
        freelyPackedNat%[
            0x3fede898ac91412caece25c2af605,
            0x3e0104ae7321d2b904d60b45e1cb273e4ca3714031b96bc886b64620195a5a52
          ],
        freelyPackedNat%[
            0x12c98c03fae9089556dc7d1d7c17a9,
            0x6229ce9a3aeec08abaefba3299e9a3667b983e928b890605465b8140edc12962
          ],
        freelyPackedNat%[
            0x581fa59a0e6e40e009855857e43ab,
            0x70776de0feacc76cdff1d58185cae933b8a1dfcef5c4c00a90fe38a9219c5614
          ],
        freelyPackedNat%[
            0xffe8288dd0ef38022f28748a10b8e,
            0x834830116610c7e8ff9faefc52aa9b0ee21c03decc0efffc02edc309d2007560
          ],
        freelyPackedNat%[
            0x1f3f7062000f7f7f5d0007df8cd440,
            0x00faed3998afd01b402c000010a88b1ffbbfdc21000ebbe3d40003a8fbff8000
          ],
        0x3ffef59fbff1bd73993feffef5544c000000000000000000000000000000000],
      [freelyPackedNat%[
          0x10000000000,
          0x0000000000002000000000000000000000400000000000002900000000000000
        ],
        freelyPackedNat%[
            0x1040000000000000020000010,
            0x0000000000002000000000000000000000400000000000000100000600000000
          ],
        freelyPackedNat%[
            0x1000000000000000000000000,
            0x0000000000002000000000000000000000400000000000002000001200000008
          ],
        freelyPackedNat%[
            0x1000000000000010000000000,
            0x0000000000000000000000000000000000400000000000002900000400000000
          ],
        0x200000000000000000000000000000000000000000000000000000000000000000000000,
        0x2000000000000000000000000000000000000000000000000000]⟩,
    ⟨[freelyPackedNat%[
        0x8f05d3cbb900000000000b572a331,
        0x640000000000000000000000000000000000000000000000000001f60c20a898
      ],
        freelyPackedNat%[
            0x8604938188000834002c015222300,
            0x022490c024001228024e40028008140004a0024410c34800205001940c20a818
          ],
        freelyPackedNat%[
            0x453433018081a0060015508311,
            0x420408048201264c230c00022c18a300862022c07b00240a4830111604002010
          ],
        freelyPackedNat%[
            0x8c00d0822008000800400b0522000,
            0x00a410c603406664e4440102283ab22400e022c432025410099000000c200008
          ],
        freelyPackedNat%[
            0xc00514000180a0a0010000722030,
            0x00908000200004a48644410000a000001000201000004418090000a004000880
          ],
        0x200000000204004001404428c64801000002302004400000000100000000005600000000,
        0x108604002000000000000000000000000000000000000000000000000000],
      [freelyPackedNat%[
          0x170fa2c3446000000000074a8d5cce,
          0x98000000000000000000000000000000000000000000000000000209f3df5766
        ],
        freelyPackedNat%[
            0x120982820028145000a00340004006,
            0x08014708401080010880100141414018080b99000004034486034400024b5402
          ],
        freelyPackedNat%[
            0x20a22820022681c0038140a0808ca,
            0x094a40285830011000a0982140044813280601010414818180002a00a2984222
          ],
        freelyPackedNat%[
            0x120622810002211816102440800c00,
            0x9000251810ac89130810928153454819011e0d2800240321960de00030040044
          ],
        freelyPackedNat%[
            0x30422c10402401c0a280140084884,
            0x0141063900a80102081184c45301004020169128000000c102020009e1415700
          ],
        freelyPackedNat%[
            0x1000800000080c4000000202010000,
            0x0040240810040110008010111004081949000000000000040000020000000000
          ],
        0x103022040108800002000000000000000000000000000000000000000000000]⟩,
    ⟨[],
      [freelyPackedNat%[
          0x172db5df2dffb61b65f2d9641f7dbc,
          0x136dbcdb6c2e5b6fbfdbedf9df7df4db2bbd13e5d6939b6bd6da6fb6df6d86de
        ],
        freelyPackedNat%[
            0x5f66979dec6eb35bf1f6a1dafbfc9,
            0xb5be9c75b7cb25d6fba9e68d7eb6dbe9dad877bfeb2aacf25b6ebb9cfdb6cb7c
          ],
        freelyPackedNat%[
            0x8429200201019401a842492c08003,
            0xc88042280390442000441016210002046402e80a204841148101004200021000
          ],
        freelyPackedNat%[
            0x1000440000080004000c0000000,
            0x0000400200008800081410400001000000038000000500002000004100402000
          ],
        freelyPackedNat%[
            0x8000000000000000000000000,
            0x0000010000000000000000000000000000000000000000002000000100000000
          ]]⟩,
    ⟨[],
      [freelyPackedNat%[
          0x100000800000000000010,
          0x0000000000000000000001000000000400000000100000000000040000000001
        ]]⟩⟩

private def candidate12Orthogonal72BundledUnitPackedN : Words :=
  [freelyPackedNat%[
      0xffffffffff800000000,
      0x03fffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000
    ],
    freelyPackedNat%[
        0x1fffffffffffffffffffffffffffff,
        0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
      ],
    freelyPackedNat%[
        0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
        0xa955555555555555555555555555555555555555555aaaaaaaaaaaaaaaaaaaaa
      ],
    freelyPackedNat%[
        0xcccccccccc3333333333333333333,
        0x3199999999999999999999999999999999999999999333333333333333333333
      ],
    freelyPackedNat%[
        0x1a5a5a5a5a59696969696969696969,
        0x68b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b696969696969696969696
      ],
    freelyPackedNat%[
        0x136c936c93624db24db24a4db24db2,
        0x4d26d926d926d926d926d926d926d926d926d926d924db24db24db24db24db24
      ],
    freelyPackedNat%[
        0x16da4925b6d92496db6926db692496,
        0xdb6db4924b6db4924b6db4924b6db4924b6db4924b62496db6924a92496db692
      ],
    freelyPackedNat%[
        0x4936db6db624924924db36db24924,
        0x91b6d924924926db6db6d924924926db6db6d924924b6db6db2490db6db6db24
      ],
    freelyPackedNat%[
        0x18e38e38e38c71c71c71c471c38e38,
        0xe1c71e38e38e38e38e38e1c71c71c71c71c71e38e38c71c71c38e31c71c71c38
      ],
    freelyPackedNat%[
        0xfc0fc0fc007e07e07e007e03f03f,
        0x0207e03f03f03f03f03f01f81f81f81f81f81fc0fc007e07e03f001f81f81fc0
      ],
    freelyPackedNat%[
        0x1f000fff000f8007ff80078003ffc0,
        0x03f8003ffc003ffc003ffe001ffe001ffe001fff000f8007ffc003e001ffe000
      ],
    freelyPackedNat%[
        0x1ffff000000ffff8000007fffc0000,
        0x0000003fffffc000003fffffe000001fffffe000000ffff8000003fffe000000
      ],
    0x3ffffc000000000003fffffffffffe000000000000000000000000000000000,
    0x3ffffffffffffffffc000000000000000000000000000000000000000000000]

private def candidate12Orthogonal72BundledUnitPackedE : ℕ :=
  freelyPackedNat%[
      0xffffffffff7fffffffffbffffffff,
      0xfdfffffffffffffffffffffffffffffffffffffffff7fffffffffdffffffffff
    ]

private def candidate12Orthogonal72BundledUnitPackedS : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate12Orthogonal72BundledUnitPackedOffset (r : Fin 84) : ℕ :=
  (if r.val < 42 then
    (if r.val < 21 then
      (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42, 42, 42, 42, 42, 42, 42, 42, 42, 84] :
            Array (ℕ)).getD
        r.val 0
    else
      (#[84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 250, 250, 250, 291, 291, 291, 291,
              291, 291, 291] :
            Array (ℕ)).getD
        (r.val - 21) 0)
  else
    (if r.val < 63 then
      (#[291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 332, 332,
              332, 332, 332, 332, 332] :
            Array (ℕ)).getD
        (r.val - 42) 0
    else
      (#[332, 332, 332, 332, 332, 332, 332, 332, 332, 332, 332, 332, 332, 332, 332, 332,
              332, 332, 332, 332, 373] :
            Array (ℕ)).getD
        (r.val - 63) 0))

private def candidate12Orthogonal72BundledUnitPackedRow (r : Fin 84) : Prop :=
  nineteenNaturalUnitGuard r = true →
    rangeCheck 1 84 (candidate12Orthogonal72BundledTail.unitCost r) r.val
        (candidate12Orthogonal72BundledUnitPackedOffset r)
        candidate12Orthogonal72BundledUnitPackedE
        candidate12Orthogonal72BundledUnitPackedN =
      true

private instance (r : Fin 84) :
    Decidable (candidate12Orthogonal72BundledUnitPackedRow r) := by
  unfold candidate12Orthogonal72BundledUnitPackedRow; infer_instance

private theorem candidate12Orthogonal72BundledUnitPackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 84, candidate12Orthogonal72BundledUnitPackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledUnitPackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 84,
        candidate12Orthogonal72BundledUnitPackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledUnitPackedCover (r : Fin 84) :
    candidate12Orthogonal72BundledUnitPackedRow r :=
  by
  let b : Fin 2 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 2,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 84,
          candidate12Orthogonal72BundledUnitPackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12Orthogonal72BundledUnitPackedRow00
    · exact candidate12Orthogonal72BundledUnitPackedRow01
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12Orthogonal72BundledUnitPacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalUnitGuard ⟨n % 84, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12Orthogonal72BundledTail.unitCost ⟨n % 84, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12Orthogonal72BundledMatrix.toQuadraticForm' (1 * n) := by
  exact
    represents_scaled_initial (C := candidate12Orthogonal72BundledUnitPackedCoeff) (s :=
      1) (P := 84) (by decide) candidate12Orthogonal72BundledTail.unitCost
      nineteenNaturalUnitGuard candidate12Orthogonal72BundledUnitPackedOffset (v :=
      candidate12Orthogonal72BundledUnitPackedV) (target :=
      candidate12Orthogonal72BundledUnitPackedN) (edge :=
      candidate12Orthogonal72BundledUnitPackedE) (step :=
      candidate12Orthogonal72BundledUnitPackedS) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide) candidate12Orthogonal72BundledUnitPackedCover n hn
      hg hb

open BitPlane

private def candidate12Orthogonal72BundledMultiplePackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, 0, -1, 0, -2⟩

/-- Chunk 0 of the table `candidate12Orthogonal72BundledMultiplePackedV`. -/
private def candidate12Orthogonal72BundledMultiplePackedVChunk0 : Signed :=
  ⟨[freelyPackedNat%[
      0x1fc60531dad77,
      0xe81cf8dd631b9d74419d27f6a71ce00215687c88f5a5bd5b84fb5ef4bd5ee033,
      0xfa53ff3ebb90273cbfa4a4abc8600f03f12afde29487fc3088c49de1e47f4212
    ],
        freelyPackedNat%[
            0xf094721a34d7,
            0xfe70296616eadb9cd27b05568678678f5f3bac14189028dcedfa96e6c90b32f6,
            0xdbc373ba4db14a90ab0e354d01086e0a31ff1be071ab0118fdf02850ff191629
          ],
        freelyPackedNat%[
            0x138a40b1d8e7b,
            0x254250200d00327aa0e8d2efe24e2f838c212b1c6f0b1b5f773fdc7609fc34e3,
            0x59dc9ff1d526d3ba6528a30e73d00c890d3b464ee4bc63847205dc80d43c029c
          ],
        freelyPackedNat%[
            0xf2586b5f9b86,
            0x4c0dc7587eacdd00b2ecf631174d643145ff265c2a7024dcc5e9ccb33a69d010,
            0x59afe64595adf301c27c9c27ce34f73a32b98cbd111a836efee27d59300312b0
          ],
        freelyPackedNat%[
            0x87c5529549e1,
            0x00389769db54ed6a92efc26cf6119fe524358ecd6d3f72b738c4e89c42ec2c82,
            0x05b04b75df1cb906e19680128cc400a4a3737eaae015f781009059d5c65f1c40
          ],
        freelyPackedNat%[
            0x37fdf25ee566,
            0x255f4a876f5bbe834b1a7321146d79b07cc418cb2cffb5e9f63556faa55b42ef,
            0x5754e3c2234a8481102e8886464404a8a3f3bfaff4777fff5667b0291e625012
          ],
        freelyPackedNat%[
            0xa04012564943,
            0x7a584089917fd1005699751130203b4dec439ad60d9f7fe79d7dae6eedb37661,
            0x23dee8bff6e57f06ed90f2717429f3116c44400019ac03010000200004410002
          ],
        freelyPackedNat%[
            0x67fc739df599,
            0x937fbbef6faf11dca5f1e32da736866acb5b7516b020480a2040620c0801849d,
            0x87c0d018040b06880820c084308904803084600001c802018000301946615010
          ],
        freelyPackedNat%[
            0x1180180000208,
            0x44000410a13ce62238020442474840911080000042008010008000001000081c,
            0xf8401c00003000b000400008ff1008040008000001f000000000000018020000
          ],
        freelyPackedNat%[
            0x1dec0000000000000000000000000000000000000000000000000001f,
            0xf7bf0000000000000000000000000000000000001e0000000000000000000000
          ]],
      [freelyPackedNat%[
          0x204200000,
          0x0080000000000000000008000880000000000020000000000000010000000100,
          0x000000000000004000010000000200400000000000000000000802000080a100
        ],
        freelyPackedNat%[
            0x4000000,
            0x0080000000000000000000000080000000000020000000000000000000000100,
            0x0000000000000040000000000000000000000000000000000000020200008000
          ],
        freelyPackedNat%[
            0x4200000,
            0x0080000000000000000000000000000000000000000000000000000000000000,
            0x0000000000000040000000000000004000000000000000000008000000800100
          ],
        freelyPackedNat%[
            0x4200000,
            0x0000000000000000000008000000000000000020000000000000000000000100,
            0x0000000000000040000100000000004000000000000000000008020000002000
          ],
        freelyPackedNat%[
            0x200000,
            0x0000000000000000000008000800000000000020000000000000010000000000,
            0x0000000000000040000000000000004000000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x4000000,
            0x0000000000000000000008000080000000000000000000000000000000000100,
            0x0000000000000000000000000002000000000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x8000080000000000020000000000000010000000000,
            0x0000000000000000000000000000000000000000000000000000000000008000
          ]]⟩

/-- Chunk 1 of the table `candidate12Orthogonal72BundledMultiplePackedV`. -/
private def candidate12Orthogonal72BundledMultiplePackedVChunk1 : Signed :=
  ⟨[freelyPackedNat%[
        0x22809c00000,
        0x000000080000044102000060300005e806048805046800406a10880152820000,
        0x0000005500024401002a01a0000400280080121100010104251000921d700a04
      ],
        freelyPackedNat%[
            0x300c211063,
            0x7840240055028c18409904420c802200042400c404044020080001414421a000,
            0x4010b7748580082e00058286080204403000104401020858280d0bd0bce28600
          ],
        freelyPackedNat%[
            0x20805000036,
            0x001000001110085002880ca05800204802048885256c0140200088c110610101,
            0x40514661488a04630028272080060040200082140002001881100cd2e0028900
          ],
        freelyPackedNat%[
            0x22244610800,
            0xb24060180d1c0001408908405480236004040840020000008012018044e98000,
            0x4e5141244c02082d0225b204a842000811025104010600502900430020408100
          ],
        freelyPackedNat%[
            0x20c200020,
            0x5a806408590408014009082030800120002480200140050040008a8040802000,
            0x040071000c88440006250506a04404681000c101000008008910060209a22000
          ],
        freelyPackedNat%[
            0x40020de01057,
            0xb2004011510a0010420400a20880304800048000216000006800028000490000,
            0x444003400d020401060b05008002000010804050000000008000001040008000
          ],
        freelyPackedNat%[
            0x42024c200804,
            0x0890000140120810000400800884200000200025010000000202038102048101,
            0x0c40451000020028040000008000000000800000000401000000001010000002
          ],
        freelyPackedNat%[
            0x600000000066,
            0x208020001112000100000000008004e000000020004000004000010000000001,
            0x084042000000000000000000c800000200000000000000000000000000008000
          ],
        freelyPackedNat%[
            0x8000000000000000000000000000000000000000000,
            0x0800a00000000040000000000000000000000000000000000000000000000000
          ]],
      [freelyPackedNat%[
          0x10412062000,
          0x05000300000003863420700000010815a00307004812a2801008000c090004c0,
          0x00000000004180006050084000112000426100a2200094000042000c02001080
        ],
        freelyPackedNat%[
            0x90842206c180,
            0x0525906600e043061122230800724017b012471a1892a89c11891438a8105886,
            0x0182088012212380408048590110ea11804c080030a800a110a0b02d00084081
          ],
        freelyPackedNat%[
            0x101c0821a8200,
            0x0022028282a0110415621210830a0800b8490718c081188a11250414001004bc,
            0x1124088020152010681000081118428086742408ec6802024280300400055048
          ],
        freelyPackedNat%[
            0x104c5100c8008,
            0x01291a0480612182a06202180173c0105958100a08822007110c443088000442,
            0xb002080a306030000180080001197b908a0000a89e90508310c2202102041090
          ],
        freelyPackedNat%[
            0x11881100a8588,
            0x00208ae4a2216000954060000010c0017958351a8012ba100005500280104ca0,
            0x1128000012610080c8500818101141840c090400ac10a02240a0100500015010
          ],
        freelyPackedNat%[
            0x1088492168388,
            0x000d1002202132a02020d0158121401540c10310101298901081642c800004c4,
            0x81a4008a003023000880084810000000800020000e2800000000100800004000
          ],
        freelyPackedNat%[
            0x110020000,
            0x0022802080e0110201021210006b0805a0832018008002040148101000001080,
            0x810e0808001180001000000800010084000c200000c000000000000800010010
          ],
        freelyPackedNat%[
            0x900180000208,
            0x0400120080000020150042000000000080122400000000080000400800100006,
            0x2020080002000080080000000680000000400000102800010000200000010000
          ],
        freelyPackedNat%[
            0x2210000000000000000000000000000000000000000000000000004,
            0x20a8000000000000000000000000000000000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x20000000000000000000000000000000000000000000000000000012,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]]⟩

/-- Chunk 2 of the table `candidate12Orthogonal72BundledMultiplePackedV`. -/
private def candidate12Orthogonal72BundledMultiplePackedVChunk2 : Signed :=
  ⟨[freelyPackedNat%[
        0x40180004000,
        0x0000000001000000240010200100000000010000040000010000000030000044,
        0x00080080000080000410000400010a1100400008000000000000000000201000
      ],
        freelyPackedNat%[
            0x10010008000,
            0x0000100000000000000000000008000000000008000800000000000000000000,
            0x00180c0008002028000000000000000000480000800200000000000004000000
          ],
        freelyPackedNat%[
            0x100100000,
            0x0000000000000000000000000000000000000000000000000000000000000001,
            0x0000000000000020000000000000080000000000000000000000000000000000
          ]],
      [freelyPackedNat%[
          0x62bc6b822a99,
          0xf57a23399cf6ea4b52fac5439663bdf7be9e8bd4eb53e2e4fb12aac94fcb34a8,
          0xc5e6f175952f4c92620adf71bfc470ac6e879b737bfd450b5735a55ee1500ccf
        ],
        freelyPackedNat%[
            0x90420c051ee2,
            0x081147a1401000948005421468955a005124788583a5371808746137c025cd02,
            0x0000824a7280000590e5200afdd091001231e48608047a54b0421a11008d2312
          ],
        freelyPackedNat%[
            0x1000000600004,
            0x02808842200814040100288000000008000406a0000018000008300000080010,
            0x3a0140000050004000400080400204420300000000001020080040001a02c020
          ],
        freelyPackedNat%[
            0x380,
            0x000000c04000010400000000000008000004068000000000000a200000100000,
            0x0000400010000000000000000200000002000040000080200008008000000002
          ],
        freelyPackedNat%[
            0x280,
            0x0000008000000204000000000000080000000000000000000000000000100100,
            0x0000000000000000000000404002008000000000000080002008000000000002
          ],
        freelyPackedNat%[
            0x400000,
            0x0000000000000500000000000000000000000200000008000000400000000000,
            0x000000000000000000000080420000400000000000000000000000000002c000
          ]]⟩

private def candidate12Orthogonal72BundledMultiplePackedV : BitPlane.Vector :=
  ⟨candidate12Orthogonal72BundledMultiplePackedVChunk0,
   candidate12Orthogonal72BundledMultiplePackedVChunk1,
   candidate12Orthogonal72BundledMultiplePackedVChunk2,
    ⟨[],
      [freelyPackedNat%[
          0x1ffffffbffc7f,
          0xffff7f3ffffff87bfffffffffffff7fffffbf97ffffff3fffff58ffffde7feff,
          0xffffffffefbfffffffffff3f003dff3ffdffffbfffff6fdfdff7ff7ffffc1ffd
        ]]⟩⟩

private def candidate12Orthogonal72BundledMultiplePackedN : Words :=
  [freelyPackedNat%[
      0x1fcf3e739efff,
      0xf8fef8fdfffff87841df8ff78ffef0021df878f8f785fd7f85f37ff0bd5ff13f,
      0xffffffbebfbc2ffebf85f63fffe25fd7fd0efd6adfff6c3bdaadbf61e0ffe55b
    ],
    freelyPackedNat%[
        0x1ff9dfcdf9bff,
        0xffe3bfe3ffffffbffe3bff8bfff17fffe2ffc7bf8bff0e9fff0ef3ffe2b9ffff,
        0xffffffe157fff8fd4fff0dcffffff0ef3fff8bdd3ffedbfe377a7adfff8bfee7
      ],
    freelyPackedNat%[
        0xd53156eaa92a,
        0xd2a96d54aaaaad1154b6d5512d55dda8b44d556d512d56f6d2a952a5abaf5a8a,
        0xaaaaaad482e96aab7ad2a685aa8ad56ae9a559adb5557552ac4ca8d535595776
      ],
    freelyPackedNat%[
        0xe6a663d259c3,
        0x63324ea4ccccce5e18e3166a3e689ecec56a1fb16a3e84c4ec2998f82dd3a313,
        0x3333337b1c71f4cc62ec2727333317b47429eec9599985f5316e0cfba61265b8
      ],
    freelyPackedNat%[
        0x2efcd55728a6,
        0xa9945d51a5a5a2cab5aecd2eed254aa7aed94a13d111ac4d51813a4a1bd74996,
        0x969696cbad2b72a7d8ae7d9d6968f28a157ad198b4b548a363255e1572c13369
      ],
    freelyPackedNat%[
        0x19e19cf2e1861,
        0xe06c0312639c61fe72623365e4e349627d2707b0b4f9837f4673f2173b0ce9b1,
        0x8e718e05dc24be6267e80a9d18c46f898bf8ca29d38c543ccb50454f6ecb087c
      ],
    freelyPackedNat%[
        0x1829c3ba0ec60,
        0x18e0bf33e07c1845b1c60f13ec113fe01f18bef083f693e330e67e312501d96f,
        0x81f07e63db63861db198e0ac07e1f14f3ae74f316f8247a9f59e87e31eb0e240
      ],
    freelyPackedNat%[
        0xd7d54acd26ca,
        0xada91546b556aaad654f5a29415bda4b554e931a56a4d5c95b442745b67572b5,
        0x2aa5548ad24adba91a2cb329aab7456d52b593c2752b993179e716742b22ac72
      ],
    freelyPackedNat%[
        0x98e7937634f3,
        0x49d1197b3998cb0a47886c367192eb8d8770e31ce0c7e991e3783b96278793d9,
        0xccc667131bb0e431d34fc3c1ccd87689a3c99c0399cc1dc07e07d867cc432f80
      ],
    freelyPackedNat%[
        0x4ab94e6c7a29,
        0x5bb60c0b6b4a5ee153615ae6a4b729a6b12e17f2d9d849f4233fe293d0176894,
        0xa5ad2d0be629fd9617d0437aa589737413ba4003eb5be300fff8306ea5de8012
      ],
    freelyPackedNat%[
        0x1c500dd847d98,
        0xc0903be4e739c6234efcc6659b806f9e6e0237c943bf361063ff9e601016f773,
        0x9c631ce4061bfb8fe040c3f79c6680043377bffc07380301ffffcf801c418012
      ],
    freelyPackedNat%[
        0x16a408defc12d,
        0x12d82d76b5ad6ccd94916b46dadbb229485323ed9d20481a43bfdf7be7f8849a,
        0xd6b5a9080412fdd7fb9f7c84d689048623bbdfffea53fdfe800010095662d000
      ],
    freelyPackedNat%[
        0xa5bfa004436b,
        0x36481bef9364dddcf26cd6da46486698d8d117dbbc9f37f5dc80410810118c89,
        0xb26c9b180209fb4ff7bf3f73b266f37dec88400006c803018000301952225012
      ],
    freelyPackedNat%[
        0x19ffe7ffbbc98,
        0x8927c00070e3c40030004e4241c86679d8d337ffffffffefbf7fbcf7efee7367,
        0x8e1c78e7f9c400c0000000008e000004208840001e380301800030194e61d012
      ],
    freelyPackedNat%[
        0x1fffffffffff7,
        0xfffffffe0fe03bffcfffb1bdb8379906272cc800000000000000000000000000,
        0x7e03f800000000c0000000007e0000042088400001f80301800030195e63d012
      ],
    freelyPackedNat%[
        0x12a4152144125,
        0x52481288aab555111491252122a422a9485114122120480a2040228408108495,
        0x54aaad0802290268042040845489048630cc60000aac02010000201014428000
      ],
    freelyPackedNat%[
        0x300180000246,
        0x64902410ccc666221902464244c8443190822024424080104080430810010819,
        0x98ccce1004320470084080086710080000000000133000000000000018030000
      ],
    freelyPackedNat%[
        0x400000000008,
        0x000000010f07800020000800070000c000000000000000000000000000000001,
        0xe0f0f0000000008000000000780000000000000003c000000000000000000000
      ],
    freelyPackedNat%[
        0xff8000000000000000000000000000000000000000000000000001e,
        0x00ff0000000000000000000080000000000000001c0000000000000000000000
      ],
    freelyPackedNat%[
        0x1f000000000000000000000000000000000000000000000000000001f,
        0xff00000000000000000000000000000000000000000000000000000000000000
      ]]

private def candidate12Orthogonal72BundledMultiplePackedE : ℕ :=
  freelyPackedNat%[
      0xbd20e90a21b7,
      0xbb6c1b4cfffffb999ec9b7b1b3f6337cec699a1b31b0640d306031c60c08c64f,
      0xffffff8c031d837c063060467fcc8643186630000ffe0180c000180caf31e809
    ]

private def candidate12Orthogonal72BundledMultiplePackedS : List Bool :=
  [false, false, true, false, true, true, true, false, false, true, true, false, true,
    true, true]

/-- Chunk 0 of the table `candidate12Orthogonal72BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal72BundledMultiplePackedOffsetChunk0 (r : Fin 1596) : ℕ :=
  if r.val < 199 then
        (if r.val < 99 then
          (if r.val < 49 then
            (if r.val < 24 then
              (#[0, 0, 2, 3, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 8, 9, 9, 9, 10, 10, 10, 11,
                      13] :
                    Array (ℕ)).getD
                r.val 0
            else
              (#[13, 13, 18, 18, 19, 19, 20, 20, 23, 23, 24, 29, 29, 29, 31, 31, 31, 31,
                      33, 33, 33, 33, 33, 34, 34] :
                    Array (ℕ)).getD
                (r.val - 24) 0)
          else
            (if r.val < 74 then
              (#[34, 34, 37, 38, 38, 39, 39, 39, 39, 39, 40, 41, 41, 41, 41, 41, 41, 42,
                      42, 43, 43, 46, 47, 48, 48] :
                    Array (ℕ)).getD
                (r.val - 49) 0
            else
              (#[48, 48, 49, 49, 49, 50, 51, 51, 51, 51, 51, 51, 52, 53, 53, 53, 54, 55,
                      56, 56, 56, 57, 57, 57, 58] :
                    Array (ℕ)).getD
                (r.val - 74) 0))
        else
          (if r.val < 149 then
            (if r.val < 124 then
              (#[59, 59, 59, 59, 59, 60, 60, 61, 62, 65, 65, 66, 67, 67, 67, 68, 68, 68,
                      68, 69, 69, 69, 69, 70, 71] :
                    Array (ℕ)).getD
                (r.val - 99) 0
            else
              (#[71, 71, 71, 74, 75, 75, 76, 77, 77, 77, 77, 77, 78, 78, 78, 78, 78, 78,
                      79, 80, 81, 81, 93, 94, 95] :
                    Array (ℕ)).getD
                (r.val - 124) 0)
          else
            (if r.val < 174 then
              (#[95, 95, 95, 96, 96, 96, 97, 98, 98, 98, 98, 98, 98, 98, 99, 99, 99, 100,
                      101, 102, 102, 103, 104, 104, 104] :
                    Array (ℕ)).getD
                (r.val - 149) 0
            else
              (#[105, 106, 106, 106, 106, 106, 107, 107, 108, 108, 111, 111, 112, 113,
                      113, 113, 113, 113, 113, 113, 116, 116, 116, 116, 116] :
                    Array (ℕ)).getD
                (r.val - 174) 0)))
      else
        (if r.val < 299 then
          (if r.val < 249 then
            (if r.val < 224 then
              (#[117, 117, 117, 117, 120, 120, 120, 121, 121, 121, 121, 121, 121, 121,
                      121, 121, 122, 122, 122, 123, 123, 123, 123, 126, 126] :
                    Array (ℕ)).getD
                (r.val - 199) 0
            else
              (#[127, 127, 127, 127, 127, 127, 127, 127, 128, 128, 128, 128, 128, 128,
                      128, 128, 128, 128, 131, 132, 133, 133, 133, 133, 133] :
                    Array (ℕ)).getD
                (r.val - 224) 0)
          else
            (if r.val < 274 then
              (#[133, 133, 134, 134, 134, 136, 136, 137, 137, 137, 137, 140, 140, 141,
                      142, 142, 142, 142, 142, 142, 142, 143, 143, 143, 143] :
                    Array (ℕ)).getD
                (r.val - 249) 0
            else
              (#[143, 145, 145, 145, 146, 149, 149, 149, 150, 150, 150, 150, 150, 150,
                      150, 150, 160, 160, 160, 160, 161, 161, 161, 161, 164] :
                    Array (ℕ)).getD
                (r.val - 274) 0))
        else
          (if r.val < 349 then
            (if r.val < 324 then
              (#[164, 165, 165, 165, 165, 165, 165, 165, 165, 166, 166, 166, 168, 168,
                      168, 168, 168, 168, 168, 168, 169, 170, 170, 170, 170] :
                    Array (ℕ)).getD
                (r.val - 299) 0
            else
              (#[170, 170, 171, 172, 172, 172, 172, 172, 173, 173, 173, 173, 176, 176,
                      177, 178, 178, 178, 178, 178, 178, 178, 179, 179, 179] :
                    Array (ℕ)).getD
                (r.val - 324) 0)
          else
            (if r.val < 374 then
              (#[179, 179, 180, 180, 180, 180, 183, 183, 183, 184, 184, 184, 184, 184,
                      184, 184, 184, 184, 184, 184, 184, 185, 185, 185, 185] :
                    Array (ℕ)).getD
                (r.val - 349) 0
            else
              (#[188, 188, 189, 189, 189, 189, 189, 189, 189, 189, 190, 190, 190, 190,
                      190, 190, 190, 190, 190, 190, 190, 191, 192, 192, 192] :
                    Array (ℕ)).getD
                (r.val - 374) 0)))

/-- Chunk 1 of the table `candidate12Orthogonal72BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal72BundledMultiplePackedOffsetChunk1 (r : Fin 1596) : ℕ :=
  if r.val < 598 then
        (if r.val < 498 then
          (if r.val < 448 then
            (if r.val < 423 then
              (#[192, 192, 192, 192, 193, 193, 193, 193, 193, 194, 194, 200, 200, 203,
                      203, 204, 205, 205, 205, 205, 205, 205, 205, 206] :
                    Array (ℕ)).getD
                (r.val - 399) 0
            else
              (#[206, 206, 206, 206, 207, 207, 207, 207, 210, 210, 210, 214, 214, 214,
                      214, 214, 214, 214, 214, 214, 215, 215, 215, 216, 216] :
                    Array (ℕ)).getD
                (r.val - 423) 0)
          else
            (if r.val < 473 then
              (#[216, 216, 219, 219, 220, 220, 220, 220, 220, 220, 221, 221, 222, 222,
                      222, 222, 222, 222, 222, 222, 222, 222, 222, 223, 224] :
                    Array (ℕ)).getD
                (r.val - 448) 0
            else
              (#[224, 224, 224, 224, 224, 224, 225, 225, 225, 225, 225, 226, 226, 226,
                      226, 229, 229, 230, 231, 231, 231, 261, 261, 261, 261] :
                    Array (ℕ)).getD
                (r.val - 473) 0))
        else
          (if r.val < 548 then
            (if r.val < 523 then
              (#[262, 262, 262, 262, 262, 264, 264, 264, 265, 268, 268, 268, 269, 269,
                      269, 269, 269, 269, 269, 269, 269, 269, 269, 269, 270] :
                    Array (ℕ)).getD
                (r.val - 498) 0
            else
              (#[270, 270, 270, 273, 273, 274, 274, 274, 274, 274, 274, 274, 274, 275,
                      275, 275, 275, 275, 275, 277, 277, 277, 277, 277, 278] :
                    Array (ℕ)).getD
                (r.val - 523) 0)
          else
            (if r.val < 573 then
              (#[279, 279, 279, 279, 279, 279, 279, 280, 280, 280, 280, 280, 281, 281,
                      281, 282, 285, 285, 286, 287, 287, 287, 287, 287, 287] :
                    Array (ℕ)).getD
                (r.val - 548) 0
            else
              (#[287, 288, 288, 288, 288, 288, 289, 289, 289, 289, 292, 292, 292, 293,
                      293, 293, 293, 293, 293, 293, 293, 293, 293, 293, 293] :
                    Array (ℕ)).getD
                (r.val - 573) 0)))
      else
        (if r.val < 698 then
          (if r.val < 648 then
            (if r.val < 623 then
              (#[294, 294, 294, 294, 298, 298, 299, 299, 299, 299, 299, 299, 299, 299,
                      300, 300, 303, 303, 303, 303, 303, 303, 303, 303, 303] :
                    Array (ℕ)).getD
                (r.val - 598) 0
            else
              (#[304, 305, 305, 306, 306, 306, 306, 306, 307, 307, 307, 307, 308, 309,
                      309, 309, 309, 312, 312, 313, 314, 314, 314, 314, 314] :
                    Array (ℕ)).getD
                (r.val - 623) 0)
          else
            (if r.val < 673 then
              (#[314, 314, 315, 315, 315, 315, 315, 316, 316, 316, 316, 319, 319, 319,
                      320, 320, 320, 320, 320, 320, 320, 320, 320, 320, 320] :
                    Array (ℕ)).getD
                (r.val - 648) 0
            else
              (#[320, 322, 322, 322, 322, 325, 325, 326, 326, 326, 326, 326, 326, 326,
                      326, 327, 327, 327, 327, 327, 327, 327, 327, 327, 327] :
                    Array (ℕ)).getD
                (r.val - 673) 0))
        else
          (if r.val < 748 then
            (if r.val < 723 then
              (#[327, 328, 329, 329, 329, 329, 329, 329, 329, 330, 330, 330, 332, 332,
                      333, 333, 333, 333, 336, 336, 337, 338, 338, 338, 338] :
                    Array (ℕ)).getD
                (r.val - 698) 0
            else
              (#[338, 338, 338, 339, 339, 339, 339, 339, 340, 340, 340, 340, 343, 343,
                      343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343] :
                    Array (ℕ)).getD
                (r.val - 723) 0)
          else
            (if r.val < 773 then
              (#[343, 343, 343, 343, 343, 343, 346, 346, 346, 346, 346, 346, 346, 346,
                      346, 346, 347, 347, 347, 347, 347, 347, 347, 347, 347] :
                    Array (ℕ)).getD
                (r.val - 748) 0
            else
              (#[347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 348, 348, 348, 348,
                      348, 348, 348, 348, 348, 351, 351, 351, 351, 351, 351] :
                    Array (ℕ)).getD
                (r.val - 773) 0)))

/-- Chunk 2 of the table `candidate12Orthogonal72BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal72BundledMultiplePackedOffsetChunk2 (r : Fin 1596) : ℕ :=
  if r.val < 997 then
        (if r.val < 897 then
          (if r.val < 847 then
            (if r.val < 822 then
              (#[351, 351, 351, 351, 352, 352, 352, 352, 352, 352, 352, 352, 352, 355,
                      355, 355, 355, 355, 355, 355, 355, 355, 355, 355] :
                    Array (ℕ)).getD
                (r.val - 798) 0
            else
              (#[355, 355, 355, 355, 355, 355, 355, 355, 358, 358, 358, 358, 358, 358,
                      358, 358, 358, 358, 359, 359, 360, 360, 360, 360, 360] :
                    Array (ℕ)).getD
                (r.val - 822) 0)
          else
            (if r.val < 872 then
              (#[360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 360, 361, 361,
                      361, 361, 363, 363, 363, 363, 363, 366, 366, 366, 366] :
                    Array (ℕ)).getD
                (r.val - 847) 0
            else
              (#[366, 366, 366, 366, 366, 366, 367, 367, 367, 367, 367, 367, 367, 367,
                      367, 370, 370, 370, 370, 370, 370, 370, 370, 370, 370] :
                    Array (ℕ)).getD
                (r.val - 872) 0))
        else
          (if r.val < 947 then
            (if r.val < 922 then
              (#[370, 370, 371, 371, 371, 373, 373, 373, 373, 376, 376, 376, 376, 376,
                      376, 376, 376, 376, 376, 377, 377, 377, 377, 377, 377] :
                    Array (ℕ)).getD
                (r.val - 897) 0
            else
              (#[377, 377, 377, 377, 377, 377, 377, 377, 377, 377, 377, 377, 377, 378,
                      378, 378, 378, 378, 378, 378, 378, 378, 381, 381, 381] :
                    Array (ℕ)).getD
                (r.val - 922) 0)
          else
            (if r.val < 972 then
              (#[385, 385, 385, 385, 385, 385, 385, 386, 386, 386, 386, 386, 392, 392,
                      392, 392, 395, 395, 395, 395, 395, 395, 395, 395, 396] :
                    Array (ℕ)).getD
                (r.val - 947) 0
            else
              (#[396, 396, 396, 396, 396, 396, 396, 396, 396, 396, 399, 399, 399, 399,
                      399, 399, 399, 399, 399, 399, 400, 400, 400, 400, 400] :
                    Array (ℕ)).getD
                (r.val - 972) 0)))
      else
        (if r.val < 1097 then
          (if r.val < 1047 then
            (if r.val < 1022 then
              (#[400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400, 400,
                      401, 401, 401, 401, 401, 401, 401, 401, 401, 404, 404] :
                    Array (ℕ)).getD
                (r.val - 997) 0
            else
              (#[411, 411, 411, 411, 411, 411, 411, 411, 412, 412, 412, 412, 412, 412,
                      412, 412, 412, 415, 415, 415, 415, 415, 415, 415, 415] :
                    Array (ℕ)).getD
                (r.val - 1022) 0)
          else
            (if r.val < 1072 then
              (#[415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 415, 418, 418, 418,
                      418, 418, 418, 418, 418, 418, 418, 419, 419, 419, 419] :
                    Array (ℕ)).getD
                (r.val - 1047) 0
            else
              (#[419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419,
                      419, 420, 420, 420, 420, 420, 420, 420, 420, 420, 423] :
                    Array (ℕ)).getD
                (r.val - 1072) 0))
        else
          (if r.val < 1147 then
            (if r.val < 1122 then
              (#[423, 423, 423, 423, 423, 423, 423, 423, 423, 428, 428, 428, 428, 428,
                      428, 428, 428, 428, 431, 431, 431, 431, 431, 431, 431] :
                    Array (ℕ)).getD
                (r.val - 1097) 0
            else
              (#[431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 434, 434,
                      434, 434, 434, 434, 434, 434, 434, 434, 435, 435, 435] :
                    Array (ℕ)).getD
                (r.val - 1122) 0)
          else
            (if r.val < 1172 then
              (#[435, 435, 435, 435, 435, 435, 435, 437, 437, 437, 437, 437, 437, 437,
                      437, 437, 438, 438, 438, 438, 438, 438, 438, 438, 438] :
                    Array (ℕ)).getD
                (r.val - 1147) 0
            else
              (#[441, 441, 441, 446, 446, 446, 446, 446, 446, 446, 447, 447, 447, 447,
                      447, 447, 447, 447, 447, 450, 450, 450, 450, 450, 450] :
                    Array (ℕ)).getD
                (r.val - 1172) 0)))

/-- Chunk 3 of the table `candidate12Orthogonal72BundledMultiplePackedOffset`. -/
private def candidate12Orthogonal72BundledMultiplePackedOffsetChunk3 (r : Fin 1596) : ℕ :=
  if r.val < 1396 then
        (if r.val < 1296 then
          (if r.val < 1246 then
            (if r.val < 1221 then
              (#[450, 450, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 454,
                      454, 454, 454, 454, 454, 454, 454, 454, 454, 455] :
                    Array (ℕ)).getD
                (r.val - 1197) 0
            else
              (#[455, 455, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459,
                      459, 459, 459, 481, 482, 482, 482, 482, 482, 482, 482] :
                    Array (ℕ)).getD
                (r.val - 1221) 0)
          else
            (if r.val < 1271 then
              (#[482, 482, 485, 485, 485, 485, 485, 485, 485, 485, 485, 485, 486, 486,
                      486, 486, 488, 488, 488, 488, 488, 491, 491, 491, 491] :
                    Array (ℕ)).getD
                (r.val - 1246) 0
            else
              (#[491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491, 491,
                      491, 494, 494, 494, 494, 494, 494, 494, 494, 494, 494] :
                    Array (ℕ)).getD
                (r.val - 1271) 0))
        else
          (if r.val < 1346 then
            (if r.val < 1321 then
              (#[495, 495, 496, 496, 496, 496, 496, 496, 496, 496, 496, 496, 496, 496,
                      496, 496, 496, 496, 496, 497, 497, 497, 497, 497, 497] :
                    Array (ℕ)).getD
                (r.val - 1296) 0
            else
              (#[497, 498, 498, 501, 501, 501, 501, 501, 501, 501, 501, 501, 501, 504,
                      504, 504, 504, 504, 504, 504, 504, 504, 507, 507, 507] :
                    Array (ℕ)).getD
                (r.val - 1321) 0)
          else
            (if r.val < 1371 then
              (#[511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 516, 516,
                      516, 516, 519, 519, 519, 519, 519, 519, 519, 519, 522] :
                    Array (ℕ)).getD
                (r.val - 1346) 0
            else
              (#[522, 523, 523, 523, 523, 523, 523, 523, 523, 523, 523, 524, 524, 524,
                      524, 524, 524, 524, 524, 524, 525, 525, 525, 525, 525] :
                    Array (ℕ)).getD
                (r.val - 1371) 0)))
      else
        (if r.val < 1496 then
          (if r.val < 1446 then
            (if r.val < 1421 then
              (#[525, 525, 525, 525, 527, 527, 527, 527, 527, 527, 528, 528, 528, 528,
                      529, 529, 529, 529, 529, 529, 529, 529, 529, 531, 531] :
                    Array (ℕ)).getD
                (r.val - 1396) 0
            else
              (#[531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531,
                      531, 531, 531, 533, 533, 533, 533, 533, 533, 533, 533] :
                    Array (ℕ)).getD
                (r.val - 1421) 0)
          else
            (if r.val < 1471 then
              (#[533, 533, 534, 534, 534, 535, 535, 535, 535, 535, 535, 535, 535, 535,
                      535, 535, 535, 535, 535, 535, 535, 536, 536, 536, 536] :
                    Array (ℕ)).getD
                (r.val - 1446) 0
            else
              (#[536, 536, 536, 536, 536, 538, 538, 538, 538, 538, 538, 538, 538, 538,
                      538, 539, 539, 539, 539, 539, 539, 539, 539, 539, 541] :
                    Array (ℕ)).getD
                (r.val - 1471) 0))
        else
          (if r.val < 1546 then
            (if r.val < 1521 then
              (#[541, 541, 541, 541, 541, 541, 541, 541, 541, 541, 541, 541, 541, 541,
                      541, 541, 541, 541, 545, 545, 545, 545, 545, 545, 545] :
                    Array (ℕ)).getD
                (r.val - 1496) 0
            else
              (#[545, 545, 545, 546, 546, 546, 546, 546, 546, 546, 546, 546, 546, 546,
                      547, 547, 547, 547, 547, 547, 547, 547, 548, 548, 548] :
                    Array (ℕ)).getD
                (r.val - 1521) 0)
          else
            (if r.val < 1571 then
              (#[548, 548, 548, 548, 549, 549, 551, 551, 551, 551, 551, 551, 551, 551,
                      551, 551, 552, 552, 552, 552, 552, 552, 552, 552, 552] :
                    Array (ℕ)).getD
                (r.val - 1546) 0
            else
              (#[554, 554, 554, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559, 559,
                      559, 559, 559, 559, 559, 561, 561, 561, 561, 561, 561] :
                    Array (ℕ)).getD
                (r.val - 1571) 0)))

private def candidate12Orthogonal72BundledMultiplePackedOffset (r : Fin 1596) : ℕ :=
  (if r.val < 798 then
    (if r.val < 399 then candidate12Orthogonal72BundledMultiplePackedOffsetChunk0 r else
      candidate12Orthogonal72BundledMultiplePackedOffsetChunk1 r) else
    (if r.val < 1197 then candidate12Orthogonal72BundledMultiplePackedOffsetChunk2 r else
      candidate12Orthogonal72BundledMultiplePackedOffsetChunk3 r))

private def candidate12Orthogonal72BundledMultiplePackedRow (r : Fin 1596) : Prop :=
  nineteenNaturalMultipleGuard r = true →
    rangeCheck 19 1596 (candidate12Orthogonal72BundledTail.multipleCost r) r.val
        (candidate12Orthogonal72BundledMultiplePackedOffset r)
        candidate12Orthogonal72BundledMultiplePackedE
        candidate12Orthogonal72BundledMultiplePackedN =
      true

private instance (r : Fin 1596) :
    Decidable (candidate12Orthogonal72BundledMultiplePackedRow r) := by
  unfold candidate12Orthogonal72BundledMultiplePackedRow; infer_instance

private theorem candidate12Orthogonal72BundledMultiplePackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow02 :
    ∀ t : Fin 64,
      ∀ h : 128 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨128 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow03 :
    ∀ t : Fin 64,
      ∀ h : 192 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨192 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow04 :
    ∀ t : Fin 64,
      ∀ h : 256 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨256 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow05 :
    ∀ t : Fin 64,
      ∀ h : 320 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨320 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow06 :
    ∀ t : Fin 64,
      ∀ h : 384 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨384 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow07 :
    ∀ t : Fin 64,
      ∀ h : 448 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨448 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow08 :
    ∀ t : Fin 64,
      ∀ h : 512 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨512 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow09 :
    ∀ t : Fin 64,
      ∀ h : 576 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨576 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow10 :
    ∀ t : Fin 64,
      ∀ h : 640 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨640 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow11 :
    ∀ t : Fin 64,
      ∀ h : 704 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨704 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow12 :
    ∀ t : Fin 64,
      ∀ h : 768 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨768 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow13 :
    ∀ t : Fin 64,
      ∀ h : 832 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨832 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow14 :
    ∀ t : Fin 64,
      ∀ h : 896 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨896 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow15 :
    ∀ t : Fin 64,
      ∀ h : 960 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨960 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow16 :
    ∀ t : Fin 64,
      ∀ h : 1024 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨1024 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow17 :
    ∀ t : Fin 64,
      ∀ h : 1088 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨1088 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow18 :
    ∀ t : Fin 64,
      ∀ h : 1152 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨1152 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow19 :
    ∀ t : Fin 64,
      ∀ h : 1216 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨1216 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow20 :
    ∀ t : Fin 64,
      ∀ h : 1280 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨1280 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow21 :
    ∀ t : Fin 64,
      ∀ h : 1344 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨1344 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow22 :
    ∀ t : Fin 64,
      ∀ h : 1408 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨1408 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow23 :
    ∀ t : Fin 64,
      ∀ h : 1472 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨1472 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedRow24 :
    ∀ t : Fin 64,
      ∀ h : 1536 + t.val < 1596,
        candidate12Orthogonal72BundledMultiplePackedRow ⟨1536 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12Orthogonal72BundledMultiplePackedCover (r : Fin 1596) :
    candidate12Orthogonal72BundledMultiplePackedRow r :=
  by
  let b : Fin 25 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 25,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 1596,
          candidate12Orthogonal72BundledMultiplePackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12Orthogonal72BundledMultiplePackedRow00
    · exact candidate12Orthogonal72BundledMultiplePackedRow01
    · exact candidate12Orthogonal72BundledMultiplePackedRow02
    · exact candidate12Orthogonal72BundledMultiplePackedRow03
    · exact candidate12Orthogonal72BundledMultiplePackedRow04
    · exact candidate12Orthogonal72BundledMultiplePackedRow05
    · exact candidate12Orthogonal72BundledMultiplePackedRow06
    · exact candidate12Orthogonal72BundledMultiplePackedRow07
    · exact candidate12Orthogonal72BundledMultiplePackedRow08
    · exact candidate12Orthogonal72BundledMultiplePackedRow09
    · exact candidate12Orthogonal72BundledMultiplePackedRow10
    · exact candidate12Orthogonal72BundledMultiplePackedRow11
    · exact candidate12Orthogonal72BundledMultiplePackedRow12
    · exact candidate12Orthogonal72BundledMultiplePackedRow13
    · exact candidate12Orthogonal72BundledMultiplePackedRow14
    · exact candidate12Orthogonal72BundledMultiplePackedRow15
    · exact candidate12Orthogonal72BundledMultiplePackedRow16
    · exact candidate12Orthogonal72BundledMultiplePackedRow17
    · exact candidate12Orthogonal72BundledMultiplePackedRow18
    · exact candidate12Orthogonal72BundledMultiplePackedRow19
    · exact candidate12Orthogonal72BundledMultiplePackedRow20
    · exact candidate12Orthogonal72BundledMultiplePackedRow21
    · exact candidate12Orthogonal72BundledMultiplePackedRow22
    · exact candidate12Orthogonal72BundledMultiplePackedRow23
    · exact candidate12Orthogonal72BundledMultiplePackedRow24
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12Orthogonal72BundledMultiplePacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalMultipleGuard ⟨n % 1596, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12Orthogonal72BundledTail.multipleCost
          ⟨n % 1596, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12Orthogonal72BundledMatrix.toQuadraticForm' (19 * n) := by
  exact
    represents_scaled_initial (C := candidate12Orthogonal72BundledMultiplePackedCoeff)
      (s := 19) (P := 1596) (by decide) candidate12Orthogonal72BundledTail.multipleCost
      nineteenNaturalMultipleGuard candidate12Orthogonal72BundledMultiplePackedOffset
      (v := candidate12Orthogonal72BundledMultiplePackedV) (target :=
      candidate12Orthogonal72BundledMultiplePackedN) (edge :=
      candidate12Orthogonal72BundledMultiplePackedE) (step :=
      candidate12Orthogonal72BundledMultiplePackedS) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
      candidate12Orthogonal72BundledMultiplePackedCover n hn hg hb

theorem candidate12Orthogonal72Bundled_universal :
    Universal candidate12Orthogonal72BundledMatrix.toQuadraticForm' :=
  candidate12Orthogonal72BundledTail.universal_of_represented_initials
    candidate12Orthogonal72BundledUnitPacked_initial
    candidate12Orthogonal72BundledMultiplePacked_initial

theorem candidate12Orthogonal72Bundled_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (_hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate12Orthogonal72BundledMatrix.toQuadraticForm') :
    Universal Q := by
  apply universal_of_comp f
  rw [hf]
  exact candidate12Orthogonal72Bundled_universal

end Freely290
