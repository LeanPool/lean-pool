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

/-! # Candidate 12 orthogonal family 07 bundled

Finite checks and representation data for escalation candidate 12.
-/

@[expose] public section
namespace Freely290

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal family 07 bundled matrix.
-/
def candidate12OrthogonalFamily07BundledMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 1, -1, -3], ![0, 2, -1, -3], ![0, 0, 3, -2], ![0, 0, 0, 10]]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal family 07 bundled unit
masks.
-/
def candidate12OrthogonalFamily07BundledUnitMasks : List ShiftMaskRow :=
  [⟨0, 0xaeeeeee6eeeea6ee6eaee⟩, ⟨1, 0x400000080000480080000⟩, ⟨2, 0x400⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal family 07 bundled unit.
-/
def candidate12OrthogonalFamily07BundledUnit (r : Fin 84) : ℕ :=
  ShiftMaskRow.select candidate12OrthogonalFamily07BundledUnitMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal family 07 bundled multiple
masks.
-/
def candidate12OrthogonalFamily07BundledMultipleMasks : List ShiftMaskRow :=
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
          0x2a00004002a800,
          0x44000aa00044002a80046000a220040002280040020aa00044002a80044000ae,
          0x00046002a80044000aa24044002280040000aa00044002a80004000ae0004640,
          0x2a00044000a204040002a80044000aa00044002ac0044000aa00044402a80044,
          0x000a200040002a800440002a00004002ac0004000aa00044002a00046000aa00,
          0x044002a80044020aa00044002a80004000aa00044002a00044000aa200440022,
          0x800400002a00004002a80044000aa00046002a80046000aa00044002a8004402
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x840080800200026,
          0x2000840080804200024200480808080020002424048400808002000242004840,
          0x0808002000242004a400808000000242404c4008080020002420048400808002,
          0x0000420048480808002000240004840080800200024200484008480020002020,
          0x04848080800000024200484008080020002620008400808002000042004a0008,
          0x0800000024000484008080020002420048400808002000002004840080800200,
          0x0240004c40080800200024200084408480020002020048000808002000242004
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x80002400040000,
          0x8000000002000040000804004000200004800080004000020000400008020000,
          0x0020000400008000000002000008000800000000200004000080000000020000,
          0x400008000000002000040000a000000402000040000802000000200004000000,
          0x000000020000002008000000002000040000c020000002000040000800004000,
          0x2000000000a000000402000040000c0000000020000400000040000002000040,
          0x200a000080002400040002800000000200004000000000000020000402008000
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x4000000000000000000000000000000000000000000000000004000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0082000000000002400000000000000000000000000000000000000000000080,
          0x0020000004000000000000800000000000000004000000000004800000000000,
          0x0200000000000000000000000000000000000040000008208000000000000000,
          0x0000000000000000000000000000000000000400080000000000000000000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x2000040,
          0x0008000000002000040000800000000200004000080000000020000400008000,
          0x0000020000400040000000002040000000800000000200004000080000000020,
          0x0004000080000000020000000008000000002000040000800000000200004000,
          0x0000000000204004000080000000020000400008000000002000040000000000,
          0x0002000040000800000000200004000080000000020000400008000000002000,
          0x0400008000400002000040000800000000200004000080000000020000000008
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x4000000000000000000000000000000000000000000000000,
          0x0000000000000008000000000200000000000000000000000000000000000000,
          0x0000000000000000000000400000000000000000000000000000000000000400,
          0x0800000000000000000000000000000000000000000000000000000000800000,
          0x0000200000000000000000000000000000000000000000000000000000200000,
          0x0000000000000000000000000000000000000000400000000000000000400000
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x20000000000000004000000000000000000000000020000000000,
          0x0000040000000000000000000000000000000000000000040000000000000008,
          0x0000000000000000000000000400000000000000000000000000000000000000
        ]⟩,
    ⟨9, 0x400000000000000⟩,
    ⟨14,
      freelyPackedNat%[
          0x4000000000000000000000000000000000,
          0x0000000000000000000000000000040000000000000000000000000000000000,
          3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000400000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨21, 0x400000000000000000⟩,
    ⟨35,
      freelyPackedNat%[
          0x40000000000000,
          4 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩]

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal family 07 bundled
multiple.
-/
def candidate12OrthogonalFamily07BundledMultiple (r : Fin 1596) : ℕ :=
  ShiftMaskRow.select candidate12OrthogonalFamily07BundledMultipleMasks r.val

/-- The orthogonal-tail input or witness data for candidate 12 orthogonal family 07 bundled tail.
-/
def candidate12OrthogonalFamily07BundledTail :
    NineteenMultipleNaturalTailCertificate candidate12OrthogonalFamily07BundledMatrix
    where
  coefficient := 117
  change := ![![1, 0, 0, 30], ![0, 1, 0, 10], ![0, 0, 1, 13], ![0, 0, 0, 19]]
  change_checked := by decide +kernel
  unitRows := candidate12OrthogonalFamily07BundledUnit
  multipleRows := candidate12OrthogonalFamily07BundledMultiple
  unit_checked :=
    nineteenMaskUnitBlock 117 candidate12OrthogonalFamily07BundledUnitMasks
      (by decide +kernel) (by decide +kernel)
  multiple_checked :=
    nineteenMaskMultipleBlock 117 candidate12OrthogonalFamily07BundledMultipleMasks
      (by decide +kernel) (by decide +kernel)

open BitPlane

private def candidate12OrthogonalFamily07BundledUnitPackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -3, -1, -3, -2⟩

private def candidate12OrthogonalFamily07BundledUnitPackedV : BitPlane.Vector :=
  ⟨⟨[0x440a205fe4e2020142bddbdd7fc44f59184840801006000000920827120,
        0x3d13159acaece2bd814fe280636886b647a0ca6676dbb1865220195a5a52,
        0x1807f5dd56dc7f05ea587d251705465b8265800d800ba9328540edc12962,
        0x74b341c600985790eadcbf9deb8a90fe3ae94873648bd30214a9219c5614,
        0x511ba0022f28042e7a007bdb81c02edc2cdafd4d12041608709d2007560,
        0x60c4001f5d0003351000b8420003d400014040800404c1e20fa8fbff8000,
        0x3bdaf7bbbfb3e1c600000000000],
      [0x1000000000000000029000000000000000000000000000001,
        0x20800000000000000000000000001000002000000000000000600000000,
        0x20000000000000000000000000020000002000000000000001200000008,
        0x20000000001000000000000000029000000100000000000000400000000, 0x1000000000000]⟩,
    ⟨[0x3a797520000004a8c859000000000000006a30ae6e94458191f60c20a898,
        0x127033034002c088c0000488018020500068202a4884448111940c20a818,
        0xa686401a0060420c0504580d60a48301000108064140581111604002010,
        0x1a104408800404880000458844100990000030224010008100000c200008,
        0xa280000a001048808004020001809000020100c0a00408000a004000880,
        0x40108444040001905600000000, 0x2000000000000000000000000],
      [0x458688c00000035733a60000000000000795cd51916bba7e6e09f3df5766,
        0x504005000a0001005823200000486034180ca40804922484400024b5403,
        0x450400540038120236820202282180002b048a418028a86e2e00a2984222,
        0x450200101610200300241a500041960de201820011081072080030040044,
        0x458208140a280212250022500001020201000550012b92086009e1415700,
        0x40000000000004000002008700004088620a0000000000, 0x10400000000000000000000000]⟩,
    ⟨[],
      [0x6bbe5bfb65f2dfdf6f0427cbad2bd6da6e1b7992daed9c7bfbb6df6d86df,
        0x52f3bd95bf1f6beff26def7fd6525b6ebbb9a17e7cb6fdb73b9cfdb6cb7c,
        0x240040201a84202000f2d0144094810100c406a5210023c0044200021000,
        0x880000040000000000000000020000004100100000008804100402000,
        0x100000000000000000000000000020000000000000400000000100000000]⟩,
    ⟨[], [0x2080000000004000000200000000400020000000000000000000001]⟩⟩

private def candidate12OrthogonalFamily07BundledUnitPackedN : Words :=
  [0x1ffffff8000000fffffffffffffc00000000000000000000000000,
    0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    0x5555554aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
    0x19999993333334cccccc3333333333333333333333333333333333333333,
    0x34b4b4a969696a5a5a5a6969697696969696969696969696969696969696,
    0x26d926d24db24c936c93b24db244db24db24db24db24db24db24db24db24,
    0x124b6db6db69224925b6692496cdb6924a92496db692496db692496db692,
    0x5b6db6c4924db4924924b2492496db2490db6db6db24924924db6db6db24,
    0x1c71c7071c71c0e38e383c71c7071c38e0e38e38e3c71c71c71c71c71c38,
    0x1f81f807e07e00fc0fc03f81f807e03f0303f03f03f81f81f81f81f81fc0,
    0x1ffe0007ff8000fff0003ffe0007ffc00003ffc003ffe001ffe001ffe000,
    0x60000018000007000000c000001800000003fffffc000001fffffe000000,
    0x3fffffffffffe000000000000, 0x3fc000000000000000000000000]

private def candidate12OrthogonalFamily07BundledUnitPackedE : ℕ :=
  0x3fffffeffffffbffffff7fffffeffffffdffffffffffffffffffffffffff

private def candidate12OrthogonalFamily07BundledUnitPackedS : List Bool :=
  [false, false, true, false, true, false, true]

private def candidate12OrthogonalFamily07BundledUnitPackedOffset (r : Fin 84) : ℕ :=
  (if r.val < 42 then
    (if r.val < 21 then
      (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 106, 106, 106, 106, 106, 106, 106, 106, 106,
              133] :
            Array (ℕ)).getD
        r.val 0
    else
      (#[133, 133, 133, 133, 133, 133, 133, 133, 133, 133, 133, 160, 160, 160, 187, 187,
              187, 187, 187, 187, 187] :
            Array (ℕ)).getD
        (r.val - 21) 0)
  else
    (if r.val < 63 then
      (#[187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 187, 213, 213,
              213, 213, 213, 213, 213] :
            Array (ℕ)).getD
        (r.val - 42) 0
    else
      (#[213, 213, 213, 213, 213, 213, 213, 213, 213, 213, 213, 213, 213, 213, 213, 213,
              213, 213, 213, 213, 239] :
            Array (ℕ)).getD
        (r.val - 63) 0))

private def candidate12OrthogonalFamily07BundledUnitPackedRow (r : Fin 84) : Prop :=
  nineteenNaturalUnitGuard r = true →
    rangeCheck 1 84 (candidate12OrthogonalFamily07BundledTail.unitCost r) r.val
        (candidate12OrthogonalFamily07BundledUnitPackedOffset r)
        candidate12OrthogonalFamily07BundledUnitPackedE
        candidate12OrthogonalFamily07BundledUnitPackedN =
      true

private instance (r : Fin 84) :
    Decidable (candidate12OrthogonalFamily07BundledUnitPackedRow r) := by
  unfold candidate12OrthogonalFamily07BundledUnitPackedRow; infer_instance

private theorem candidate12OrthogonalFamily07BundledUnitPackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 84,
        candidate12OrthogonalFamily07BundledUnitPackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledUnitPackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 84,
        candidate12OrthogonalFamily07BundledUnitPackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledUnitPackedCover (r : Fin 84) :
    candidate12OrthogonalFamily07BundledUnitPackedRow r :=
  by
  let b : Fin 2 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 2,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 84,
          candidate12OrthogonalFamily07BundledUnitPackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12OrthogonalFamily07BundledUnitPackedRow00
    · exact candidate12OrthogonalFamily07BundledUnitPackedRow01
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12OrthogonalFamily07BundledUnitPacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalUnitGuard ⟨n % 84, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12OrthogonalFamily07BundledTail.unitCost
          ⟨n % 84, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12OrthogonalFamily07BundledMatrix.toQuadraticForm' (1 * n) := by
  exact
    represents_scaled_initial (C := candidate12OrthogonalFamily07BundledUnitPackedCoeff)
      (s := 1) (P := 84) (by decide) candidate12OrthogonalFamily07BundledTail.unitCost
      nineteenNaturalUnitGuard candidate12OrthogonalFamily07BundledUnitPackedOffset (v :=
      candidate12OrthogonalFamily07BundledUnitPackedV) (target :=
      candidate12OrthogonalFamily07BundledUnitPackedN) (edge :=
      candidate12OrthogonalFamily07BundledUnitPackedE) (step :=
      candidate12OrthogonalFamily07BundledUnitPackedS) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
      candidate12OrthogonalFamily07BundledUnitPackedCover n hn hg hb

open BitPlane

private def candidate12OrthogonalFamily07BundledMultiplePackedCoeff :
    CompactQuaternaryCoefficients :=
  ⟨1, 2, 3, 10, 1, -1, -3, -1, -3, -2⟩

/-- Chunk 0 of the table `candidate12OrthogonalFamily07BundledMultiplePackedV`. -/
private def candidate12OrthogonalFamily07BundledMultiplePackedVChunk0 : Signed :=
  ⟨[freelyPackedNat%[
      0x145de7b52a8bb9b92eedbf5dd7bbefffb7fffddc1f8c9026a332e55c160,
      0xf6442a27b5e43e0a036f8e10837fcfc6086687b41032a88d7dd7f39914c5cd48
    ],
        freelyPackedNat%[
            0x1d98c3855733a39bc76d5fbfc9b9f431e9ec63dd8d95c91e567b1102a2d,
            0xf342ab74a34d8e83c79f4602082929ca84feb220e900a05cc4699c9e8b2883e5
          ],
        freelyPackedNat%[
            0x148cd0c9689abba95717d157121b4c026d0f1a92b4ad253c346e8388e5b,
            0xf61a1a5c33cd2b18f873a760caf0a1844804f5e33f4aa9f59c7026609d12c1f6
          ],
        freelyPackedNat%[
            0x304c367cc675a9001f25e38c1d79f5366e19ed78aaee18bd0ddbda57058,
            0x8666f04d33a52558d8cca3b21aa08806186318114598515fe8e5a96101be0970
          ],
        freelyPackedNat%[
            0x2179275cf61630b26f3ec41c47b182d4f777a5a5e114209fcf3af6e4f26,
            0xc926020fab2ca4f7b7090236387d938e18f71bd680120b51e6276a351dfdce08
          ],
        freelyPackedNat%[
            0x15b9a2a019e80cb8a0e3203194f2178ebf9bf2ca70da649fd685c9b5a4f,
            0x3e547d3837900b0008492a7258b8b50eb8f35bc5feaaf0b3ddd7216a90200808
          ],
        freelyPackedNat%[
            0x110c0300faab3302c835eb2f5e39ece8c036b32f30de043b96b3fcbdb3d,
            0xcf58e5668c55e4ef67bad5a59307fa5166080500822000034268afc0b0000000
          ],
        freelyPackedNat%[
            0x25f133fdafbe1b8bb6481a2e1419f8a9d97d5bca4f63b92028221148052,
            0x1108985aa2011000108c0030000bfdd00088160000028217fcba2c60b8200808
          ],
        freelyPackedNat%[
            0x93400000083b00b892a2fcbc22acddb410fb00000400000400600180,
            0x00020001000000000010000060037e000000000000000017a7c20f8000000000
          ],
        freelyPackedNat%[
            0x14c000000024000472c4c502222aa7ea9ea0000000000000000000000,
            0x000000000000000000000000000c00000000000000000016bb39d00000000000
          ],
        freelyPackedNat%[
            0xbdfffeaddd95510000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000080000000000000000
          ]],
      [freelyPackedNat%[
          0x20802000040440000000020040000000000000000000000000000000,
          0x0000008040000000000000080400002001000000000504000000000000003000
        ],
        freelyPackedNat%[
            0x2020800000000040000000000040000000000000000000000000000000,
            0x0001008040000000000000000000000001000000000000000000000040001000
          ],
        freelyPackedNat%[
            0x2000802000000440000000000000000000000000000020000000000000,
            0x0000000040020000000000000400000000000000000504000000000040000000
          ],
        freelyPackedNat%[
            0x20802000000440000000020040000000000000000000000000000000,
            0x0001008000000000000000000400002000000000000404000000000040002000
          ],
        freelyPackedNat%[
            0x800000000040000000000000000000000000000024000000000000,
            0x0001000000020000000000000400000001000000000400000000000000001000
          ],
        freelyPackedNat%[
            0x2020802000040400000000020040000000000000000020000000000000,
            0x0000008040000000000000080000000000000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x20800000040000000000000040000000000000000000000000000000,
            0x0001000000000000000000000000000000000000000000000000000040001000
          ],
        freelyPackedNat%[
            0x20000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]]⟩

/-- Chunk 1 of the table `candidate12OrthogonalFamily07BundledMultiplePackedV`. -/
private def candidate12OrthogonalFamily07BundledMultiplePackedVChunk1 : Signed :=
  ⟨[freelyPackedNat%[
        0xa000000f0400003000000000000000000000001c08002e1580d0903400,
        0x00a114000a0ac134c820304450b000082000600be1c0830000000005ee000000
      ],
        freelyPackedNat%[
            0xc0b2b40c0004a242e25381436048a4a17ead001040482c8c3582901021,
            0x000402022a821108004c30485405e00c0100852811150f1048930005cc801500
          ],
        freelyPackedNat%[
            0x2a0502082040804c3c21301502200a0a014a4001741400c0d1550103000,
            0x4004028000804804c824300c042440840104610140c50204488702158e800000
          ],
        freelyPackedNat%[
            0x220e0340a041c02e220d30143220820231225001d41400c11b882002401,
            0x4085120262a8d928802c102950c5408021840602b941010048840014a8001000
          ],
        freelyPackedNat%[
            0x2a012202b0428243202410113204824224a2d001e41000e010850910000,
            0x4002020a182840108004220244952028200446020055881040850000aa003000
          ],
        freelyPackedNat%[
            0xa020b02100002242229180512248842228050015084028000142101020,
            0x0006120210a809300844204c0044c0a00100a428000402100017400020001000
          ],
        freelyPackedNat%[
            0xa0000004041c80c0029201436248a40342a40008400004008080043400,
            0x00a1108240021020000020041000408020000700800000040882020020000000
          ],
        freelyPackedNat%[
            0x30002000040000c09301422008822116000000000020441040000000,
            0x0001000000000000000000000001000000000000000400000806000080001000
          ],
        freelyPackedNat%[
            0xa08000000c8400e2010142204022231e050000000000000000000000,
            0x0000000000000000000000000000800000000000000000000084000040000000
          ],
        freelyPackedNat%[
            0x424001120248048040000000000000000000000000,
            0x0000000000000000000000000000000000000000000000004000000000000000
          ]],
      [freelyPackedNat%[
          0x1a0001403980000c0000000000000000000000209610d0024025400810,
          0x9a102834055504013101c500280000139a62185406004060000000081103c2ad
        ],
        freelyPackedNat%[
            0x1e084a4062c0180c180c3eac998741448100f8e082155000422568c15c,
            0xb1502901854122c23393cd802a0a064302180080002830219428bd8200460a40
          ],
        freelyPackedNat%[
            0x1020402102a005100150c6e888896181c01424f80008190224029608bc4,
            0x1718a100044420c03793001003021303543b10000222208313488dc810680088
          ],
        freelyPackedNat%[
            0x1190c0940724219040c040c8c088448548002ede012014022020c204b14,
            0x044840618055008216020d000a08084016011804020a004391483d4010148a88
          ],
        freelyPackedNat%[
            0x11a0103000803580015203ca48494590c0100c78000a2c0024009008280,
            0x29102044805524003301081000001811c0031010020020403300998000430800
          ],
        freelyPackedNat%[
            0x1060d4010190100041c001408112750148050f04014248000402060c114,
            0x025800048441008210934c00080a0942881800000200000b1460100010200800
          ],
        freelyPackedNat%[
            0x1040d4950680001040124568890a209008010e840808040200001028010,
            0xa0080011010002001000001020080f000000000002000008850804a000000000
          ],
        freelyPackedNat%[
            0x1014000000148000024528c0c170140801233000002000000000000c2,
            0x1000081000000000000000000202130000000000002000092200204000000000
          ],
        freelyPackedNat%[
            0x1000004041ca00020010c0010c400000000000000000000,
            0x0000000000000000000000000002000000000000000000028100200000000000
          ],
        freelyPackedNat%[
            0x28100c91a2185000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000011440000000000000
          ],
        freelyPackedNat%[
            0x180000000000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]]⟩

/-- Chunk 2 of the table `candidate12OrthogonalFamily07BundledMultiplePackedV`. -/
private def candidate12OrthogonalFamily07BundledMultiplePackedVChunk2 : Signed :=
  ⟨[freelyPackedNat%[
        0x1000000a000000000000000000020000000040400100010000000800000,
        0x4200000000000040002006000000000004000000000000080000000000000000
      ],
        freelyPackedNat%[
            0x38010000002218032a008600214020000460200000004000110020000,
            0x0010001000080000001000000801100004000200000000128228046000000000
          ],
        freelyPackedNat%[
            0x2000000000200000000020000000040000000000000000000010,
            0x0000000000000100000000000000000000000000000000000000000000000000
          ],
        freelyPackedNat%[
            0x2000000000200400000000000000000000000000000000000000,
            0x0000000000000000000000000000000000000000000000000000000000000000
          ]],
      [freelyPackedNat%[
          0x2447eef1a8ffd9c7ac85bf59f79c2fdfb7fb1d9e3cf790b3a326478e768,
          0x9966ff6fe5c4be3ea74ff9e363becba31be2d5e36a6dfba55dd7f39fc87ddd69
        ],
        freelyPackedNat%[
            0x1845011090394420040040108009181a0010010308a009680008212080,
            0x800001c04000080004000010018009e010241006030000840144421dd8002008
          ],
        freelyPackedNat%[
            0x41004000280004004840100009085220900100000448480048200000,
            0x240004000051008020000008050000c0b0040104020200040040421010000000
          ],
        freelyPackedNat%[
            0x2004020004000040000008000000000000000000008080000040080,
            0x00000000000000008000000000000001100080100000060000000000fc000000
          ],
        freelyPackedNat%[
            0x1800000000000000000000000000000000000000008000000000000000,
            0x0000008000000000800040180000000000000010010004000000000090000000
          ],
        freelyPackedNat%[
            0x20000000000000000000000000000000000000000000000000,
            0x0000000000000000000000000400000000000000020000000000000000000000
          ]]⟩

private def candidate12OrthogonalFamily07BundledMultiplePackedV : BitPlane.Vector :=
  ⟨candidate12OrthogonalFamily07BundledMultiplePackedVChunk0,
   candidate12OrthogonalFamily07BundledMultiplePackedVChunk1,
   candidate12OrthogonalFamily07BundledMultiplePackedVChunk2,
    ⟨[],
      [freelyPackedNat%[
          0x3e7ffffbfcfffffffffffffffffffffffffffffffff7ff7f7fff7feffff,
          0xdfdfff7fffefffff7fffbfc7fbfffffecfff7febfcfffbffffffffff03ffdfff
        ]]⟩⟩

private def candidate12OrthogonalFamily07BundledMultiplePackedN : Words :=
  [freelyPackedNat%[
      0x2a200058f0fc0003c00000000000000000000003e9fb0f71fc0fdf93e18,
      0xbb93fdfc0f4fc5757d21b5ff7cb0001a8ee2f84becc8d7600000000f033be2ad
    ],
    freelyPackedNat%[
        0x37dfffef3f3ffffcfffffffffffffffffffffffcf71ff4fe9ff0fffc3ff,
        0x67efc3fff4b5fecadefecabf87dfffe575ffa7b6fbbf3c9ffffffffafefebf73
      ],
    freelyPackedNat%[
        0x6f555096a9a5555aaaaaaaaaaaaaaaaaaaaaaaa2a32ae923b5aad54eb6,
        0xb4b695556efa889056abaf6a55055549a5bb72ed4952a52aaaaaaaa856ad8bba
      ],
    freelyPackedNat%[
        0x2946662a70ec666633333333333333333333333034374b63c394ae78ad8,
        0xfb14fa9a7492b2d87c2d378d19a66672c91da49151a3358ccccccccc677932dc
      ],
    freelyPackedNat%[
        0x3712d2c6e9662d2d9969696969696969696969697a9dd258553245599b2,
        0xa93db4d6d98be989eb642ee2c882d2d6674b32620f29935a5a5a5a5ed0aa29b5
      ],
    freelyPackedNat%[
        0x16ae31aa27d1e31c8718e718e718e718e718e71b0783c5c7cf71e347d8e,
        0xe3338cb238a7e0f540c32c67b891ce285d0471c5f46fa819c639c63532ea843e
      ],
    freelyPackedNat%[
        0x35fe0f9e1ccc1f038f07e0f81f07e0f81f07e0f8ff883b40bf001f2fc61,
        0x3f1381f1fcf25d3b641e15a684d03e0371de57a127974fa7c1f83e070f632120
      ],
    freelyPackedNat%[
        0x2554aadfa59a55a915aab552aa554aad55aab55253312dea4a5d4dda8b5,
        0x11a93526aedb6e23898b98cb551554b399979d3645e571d56aad54a6ab8c3638
      ],
    freelyPackedNat%[
        0x29a73337361f66322633399ccc66733199ccc6639c3e31730c1e09e32c6,
        0x3e3dc7db30e38fc20e13e1339a16673c1e1819c785fe81f98cce673833f027c0
      ],
    freelyPackedNat%[
        0x332d692aad75d2966d696b4a5ad2d694b4a5ad295b9de3a7a6c2634ac55,
        0xd2c88e4a9d02e023e097de17cde2d2903f680cf887dd7c14a5a52d606bdfd008
      ],
    freelyPackedNat%[
        0x2dce732903f318d2ce718c639ce318c739c631ba01f9c27f04678b41d7,
        0xec0b9fa64003ffdc008fffc8400e31903ff7e40087fbffec639ce31fe4001008
      ],
    freelyPackedNat%[
        0x2f6b5c0156aa52a894a5294ad6b5ad6a5294a51bba22203b69b9549085,
        0xeefee848a202efdfeff42014120b5ac01f77eefffa2282094ad6b5a048201800
      ],
    freelyPackedNat%[
        0x3c0d9302bfd593655b26c9b264d9364d9364d93400026227ffb9ecb6fa8,
        0x00099859a203ffffff73dfcbcdf6c9afc00002008226821b264d9360d8200808
      ],
    freelyPackedNat%[
        0x3ffc70fd400070e008e1c78e1c38f1c38f1c38f000026227fffffbffe7f,
        0xfff467a45dfc0000001000004001c78000000600822682071e3c70e038201808
      ],
    freelyPackedNat%[
        0x3ffc0ffffffff01ff81fc07e03f80fc07f03f80ffffd9dd800000000000,
        0x00000000000000000010000040003f80000006008226821f01fc0fe0f8201808
      ],
    freelyPackedNat%[
        0x1095502aaaa5aaaa2aa9554aaad556aaa5552aa4442222449221549152,
        0x110a884aa201102010842014120aaad02088130000040015aaa9554050001000
      ],
    freelyPackedNat%[
        0xe6600000063300ccce6673331998ccc6663300000400000440600180,
        0x0003101300000000001800206003330000000400000000063331998060000000
      ],
    freelyPackedNat%[
        0x107800000083c000f0f8783c3e1e0f0f8783c00000000000000000000,
        0x000000000000000000000000000c3c0000000000000000183c3e1e0080000000
      ],
    freelyPackedNat%[
        0x1f80000000fc0000ff007fc03fe00ff007fc000000000000000000000,
        0x000000000000000000000000000fc000000000000000001fc03fe00000000000
      ],
    freelyPackedNat%[
        0xf00007fffc0000ffff800000000000000000000000,
        0x00000000000000000000000000000000000000000000001fffc0000000000000
      ],
    freelyPackedNat%[
        0x7ffffffff0000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000
      ],
    freelyPackedNat%[
        0xfffff8000000000000000000000000000000000000,
        0x0000000000000000000000000000000000000000000000000000000000000000
      ]]

private def candidate12OrthogonalFamily07BundledMultiplePackedE : ℕ :=
  freelyPackedNat%[
      0x8fff8155557ffd57fffffffffffffffffffffd2221311224b30ba48e9,
      0x0885cc2dd1008810084e101a3907ffe810440b804113410ffffffff07c100c04
    ]

private def candidate12OrthogonalFamily07BundledMultiplePackedS : List Bool :=
  [false, false, true, false, true, true, true, false, false, true, true, false, true,
    true, true]

/-- Chunk 0 of the table `candidate12OrthogonalFamily07BundledMultiplePackedOffset`. -/
private def candidate12OrthogonalFamily07BundledMultiplePackedOffsetChunk0 (r : Fin 1596) : ℕ :=
  if r.val < 199 then
        (if r.val < 99 then
          (if r.val < 49 then
            (if r.val < 24 then
              (#[0, 0, 1, 2, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 6, 7, 8, 8, 8, 9, 9, 9, 10,
                      13] :
                    Array (ℕ)).getD
                r.val 0
            else
              (#[13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 19, 19, 19, 20, 20, 20, 20,
                      22, 22, 22, 22, 22, 23, 23] :
                    Array (ℕ)).getD
                (r.val - 24) 0)
          else
            (if r.val < 74 then
              (#[23, 23, 24, 25, 25, 26, 26, 26, 26, 26, 32, 33, 33, 33, 33, 33, 33, 34,
                      34, 35, 35, 36, 69, 70, 70] :
                    Array (ℕ)).getD
                (r.val - 49) 0
            else
              (#[70, 70, 71, 71, 71, 72, 74, 74, 74, 74, 74, 74, 75, 76, 76, 76, 77, 78,
                      80, 80, 80, 83, 83, 83, 84] :
                    Array (ℕ)).getD
                (r.val - 74) 0))
        else
          (if r.val < 149 then
            (if r.val < 124 then
              (#[86, 86, 86, 86, 86, 87, 87, 88, 90, 91, 91, 92, 93, 93, 93, 94, 94, 94,
                      94, 96, 96, 96, 96, 96, 96] :
                    Array (ℕ)).getD
                (r.val - 99) 0
            else
              (#[96, 96, 96, 96, 97, 97, 98, 99, 99, 99, 99, 99, 100, 100, 100, 100, 100,
                      100, 100, 101, 101, 101, 101, 102, 102] :
                    Array (ℕ)).getD
                (r.val - 124) 0)
          else
            (if r.val < 174 then
              (#[102, 102, 102, 103, 103, 103, 107, 109, 109, 109, 109, 109, 109, 109,
                      109, 109, 109, 110, 110, 111, 111, 112, 113, 113, 113] :
                    Array (ℕ)).getD
                (r.val - 149) 0
            else
              (#[114, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 117,
                      117, 117, 118, 118, 118, 118, 120, 120, 120, 120, 120] :
                    Array (ℕ)).getD
                (r.val - 174) 0)))
      else
        (if r.val < 299 then
          (if r.val < 249 then
            (if r.val < 224 then
              (#[120, 120, 120, 120, 121, 122, 122, 123, 123, 123, 123, 123, 123, 124,
                      124, 124, 126, 126, 126, 126, 126, 126, 126, 126, 127] :
                    Array (ℕ)).getD
                (r.val - 199) 0
            else
              (#[128, 128, 128, 129, 130, 130, 130, 131, 133, 133, 133, 133, 133, 133,
                      133, 148, 148, 148, 149, 149, 150, 150, 150, 151, 151] :
                    Array (ℕ)).getD
                (r.val - 224) 0)
          else
            (if r.val < 274 then
              (#[151, 152, 154, 154, 154, 155, 155, 155, 155, 155, 155, 159, 159, 159,
                      160, 160, 160, 161, 161, 161, 161, 163, 163, 163, 163] :
                    Array (ℕ)).getD
                (r.val - 249) 0
            else
              (#[163, 163, 163, 163, 166, 166, 167, 167, 168, 168, 168, 168, 168, 168,
                      169, 169, 169, 169, 169, 169, 169, 169, 169, 169, 169] :
                    Array (ℕ)).getD
                (r.val - 274) 0))
        else
          (if r.val < 349 then
            (if r.val < 324 then
              (#[170, 170, 170, 170, 170, 171, 171, 171, 172, 174, 174, 174, 175, 175,
                      175, 175, 175, 175, 175, 176, 176, 177, 177, 177, 181] :
                    Array (ℕ)).getD
                (r.val - 299) 0
            else
              (#[181, 181, 182, 184, 184, 184, 184, 184, 185, 185, 185, 185, 185, 185,
                      185, 186, 186, 186, 187, 187, 187, 187, 189, 189, 189] :
                    Array (ℕ)).getD
                (r.val - 324) 0)
          else
            (if r.val < 374 then
              (#[189, 189, 189, 189, 189, 189, 189, 190, 190, 191, 192, 192, 192, 192,
                      192, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193] :
                    Array (ℕ)).getD
                (r.val - 349) 0
            else
              (#[193, 194, 194, 194, 194, 194, 195, 195, 195, 196, 198, 198, 198, 198,
                      198, 198, 198, 198, 198, 198, 199, 200, 201, 201, 201] :
                    Array (ℕ)).getD
                (r.val - 374) 0)))

/-- Chunk 1 of the table `candidate12OrthogonalFamily07BundledMultiplePackedOffset`. -/
private def candidate12OrthogonalFamily07BundledMultiplePackedOffsetChunk1 (r : Fin 1596) : ℕ :=
  if r.val < 598 then
        (if r.val < 498 then
          (if r.val < 448 then
            (if r.val < 423 then
              (#[202, 202, 202, 203, 205, 205, 205, 205, 205, 205, 205, 205, 205, 205,
                      205, 205, 206, 206, 206, 207, 207, 207, 207, 209] :
                    Array (ℕ)).getD
                (r.val - 399) 0
            else
              (#[209, 209, 209, 209, 209, 209, 209, 209, 209, 210, 210, 211, 211, 211,
                      211, 211, 211, 212, 212, 212, 213, 213, 213, 213, 213] :
                    Array (ℕ)).getD
                (r.val - 423) 0)
          else
            (if r.val < 473 then
              (#[213, 213, 213, 214, 214, 214, 214, 214, 215, 215, 215, 216, 218, 218,
                      218, 218, 218, 218, 218, 218, 218, 218, 219, 219, 220] :
                    Array (ℕ)).getD
                (r.val - 448) 0
            else
              (#[220, 220, 220, 220, 220, 220, 222, 222, 222, 222, 222, 222, 222, 222,
                      222, 222, 222, 222, 226, 226, 226, 229, 229, 229, 229] :
                    Array (ℕ)).getD
                (r.val - 473) 0))
        else
          (if r.val < 548 then
            (if r.val < 523 then
              (#[231, 231, 231, 231, 231, 231, 231, 231, 232, 232, 232, 232, 233, 233,
                      233, 233, 233, 233, 233, 233, 233, 233, 233, 233, 233] :
                    Array (ℕ)).getD
                (r.val - 498) 0
            else
              (#[233, 233, 233, 233, 234, 234, 234, 234, 234, 234, 234, 234, 234, 237,
                      237, 237, 237, 237, 237, 237, 237, 237, 237, 237, 237] :
                    Array (ℕ)).getD
                (r.val - 523) 0)
          else
            (if r.val < 573 then
              (#[238, 238, 238, 238, 238, 238, 242, 244, 244, 244, 244, 244, 245, 245,
                      245, 246, 246, 246, 246, 247, 247, 247, 247, 247, 247] :
                    Array (ℕ)).getD
                (r.val - 548) 0
            else
              (#[247, 249, 249, 249, 249, 249, 249, 249, 249, 249, 249, 249, 249, 250,
                      250, 250, 250, 250, 250, 250, 250, 250, 250, 250, 250] :
                    Array (ℕ)).getD
                (r.val - 573) 0)))
      else
        (if r.val < 698 then
          (if r.val < 648 then
            (if r.val < 623 then
              (#[250, 250, 250, 250, 250, 250, 250, 250, 250, 250, 250, 250, 250, 251,
                      253, 253, 254, 254, 254, 254, 254, 254, 254, 254, 254] :
                    Array (ℕ)).getD
                (r.val - 598) 0
            else
              (#[255, 256, 256, 256, 256, 256, 256, 256, 258, 258, 258, 258, 258, 258,
                      258, 258, 258, 258, 258, 258, 259, 259, 259, 259, 259] :
                    Array (ℕ)).getD
                (r.val - 623) 0)
          else
            (if r.val < 673 then
              (#[259, 259, 261, 261, 261, 261, 261, 261, 261, 261, 261, 265, 265, 265,
                      266, 266, 266, 266, 266, 266, 266, 266, 266, 266, 266] :
                    Array (ℕ)).getD
                (r.val - 648) 0
            else
              (#[266, 266, 266, 266, 266, 266, 266, 267, 267, 267, 267, 267, 267, 267,
                      267, 269, 269, 269, 269, 269, 269, 269, 269, 269, 269] :
                    Array (ℕ)).getD
                (r.val - 673) 0))
        else
          (if r.val < 748 then
            (if r.val < 723 then
              (#[269, 269, 270, 270, 270, 270, 270, 270, 270, 272, 272, 272, 273, 273,
                      273, 273, 273, 273, 273, 273, 273, 275, 275, 275, 279] :
                    Array (ℕ)).getD
                (r.val - 698) 0
            else
              (#[279, 279, 279, 281, 281, 281, 281, 281, 282, 282, 282, 282, 282, 282,
                      282, 283, 283, 283, 283, 283, 283, 283, 283, 283, 283] :
                    Array (ℕ)).getD
                (r.val - 723) 0)
          else
            (if r.val < 773 then
              (#[283, 283, 283, 283, 283, 283, 283, 283, 283, 283, 284, 284, 284, 284,
                      284, 284, 287, 287, 287, 287, 287, 287, 287, 287, 287] :
                    Array (ℕ)).getD
                (r.val - 748) 0
            else
              (#[287, 287, 287, 288, 288, 288, 291, 291, 291, 291, 293, 293, 293, 293,
                      293, 293, 293, 293, 293, 293, 293, 293, 294, 294, 294] :
                    Array (ℕ)).getD
                (r.val - 773) 0)))

/-- Chunk 2 of the table `candidate12OrthogonalFamily07BundledMultiplePackedOffset`. -/
private def candidate12OrthogonalFamily07BundledMultiplePackedOffsetChunk2 (r : Fin 1596) : ℕ :=
  if r.val < 997 then
        (if r.val < 897 then
          (if r.val < 847 then
            (if r.val < 822 then
              (#[294, 294, 294, 294, 296, 296, 296, 296, 296, 296, 296, 296, 296, 296,
                      296, 296, 297, 297, 297, 297, 297, 297, 297, 297] :
                    Array (ℕ)).getD
                (r.val - 798) 0
            else
              (#[297, 297, 297, 297, 297, 297, 297, 297, 297, 297, 297, 297, 297, 297,
                      297, 297, 297, 297, 299, 299, 300, 300, 300, 300, 300] :
                    Array (ℕ)).getD
                (r.val - 822) 0)
          else
            (if r.val < 872 then
              (#[300, 300, 300, 300, 300, 301, 301, 301, 301, 301, 301, 301, 303, 303,
                      303, 303, 303, 303, 303, 303, 303, 303, 303, 303, 304] :
                    Array (ℕ)).getD
                (r.val - 847) 0
            else
              (#[304, 304, 304, 304, 304, 304, 306, 306, 306, 306, 306, 306, 306, 306,
                      306, 306, 306, 306, 307, 307, 307, 307, 307, 307, 307] :
                    Array (ℕ)).getD
                (r.val - 872) 0))
        else
          (if r.val < 947 then
            (if r.val < 922 then
              (#[307, 307, 308, 308, 308, 308, 308, 308, 308, 308, 308, 308, 308, 308,
                      308, 308, 308, 308, 308, 310, 310, 310, 310, 310, 310] :
                    Array (ℕ)).getD
                (r.val - 897) 0
            else
              (#[310, 310, 310, 310, 311, 311, 312, 312, 312, 312, 312, 312, 312, 315,
                      315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315] :
                    Array (ℕ)).getD
                (r.val - 922) 0)
          else
            (if r.val < 972 then
              (#[316, 316, 316, 316, 316, 316, 316, 318, 318, 318, 318, 318, 319, 319,
                      319, 320, 320, 320, 320, 321, 321, 321, 321, 321, 321] :
                    Array (ℕ)).getD
                (r.val - 947) 0
            else
              (#[321, 321, 321, 321, 321, 321, 321, 321, 321, 321, 321, 321, 321, 321,
                      321, 321, 321, 321, 321, 321, 323, 323, 323, 323, 323] :
                    Array (ℕ)).getD
                (r.val - 972) 0)))
      else
        (if r.val < 1097 then
          (if r.val < 1047 then
            (if r.val < 1022 then
              (#[323, 323, 323, 323, 323, 323, 323, 324, 324, 324, 324, 324, 324, 325,
                      327, 327, 327, 327, 327, 328, 328, 328, 328, 328, 328] :
                    Array (ℕ)).getD
                (r.val - 997) 0
            else
              (#[328, 329, 329, 329, 329, 329, 329, 329, 331, 331, 331, 331, 331, 331,
                      331, 331, 331, 331, 331, 331, 332, 332, 332, 332, 332] :
                    Array (ℕ)).getD
                (r.val - 1022) 0)
          else
            (if r.val < 1072 then
              (#[332, 332, 332, 332, 332, 332, 332, 332, 332, 332, 332, 332, 332, 332,
                      332, 332, 332, 332, 332, 332, 332, 334, 334, 334, 334] :
                    Array (ℕ)).getD
                (r.val - 1047) 0
            else
              (#[334, 334, 334, 334, 334, 334, 334, 424, 424, 424, 424, 424, 424, 424,
                      424, 426, 426, 426, 426, 426, 426, 426, 426, 426, 426] :
                    Array (ℕ)).getD
                (r.val - 1072) 0))
        else
          (if r.val < 1147 then
            (if r.val < 1122 then
              (#[426, 426, 426, 426, 426, 426, 426, 426, 426, 428, 428, 428, 428, 428,
                      428, 428, 428, 428, 428, 428, 428, 428, 428, 428, 428] :
                    Array (ℕ)).getD
                (r.val - 1097) 0
            else
              (#[428, 428, 428, 428, 428, 428, 428, 428, 428, 428, 428, 428, 428, 428,
                      428, 428, 428, 428, 428, 428, 428, 428, 430, 430, 430] :
                    Array (ℕ)).getD
                (r.val - 1122) 0)
          else
            (if r.val < 1172 then
              (#[430, 430, 430, 430, 430, 430, 430, 430, 430, 430, 430, 430, 430, 430,
                      430, 430, 444, 444, 444, 444, 444, 444, 444, 444, 444] :
                    Array (ℕ)).getD
                (r.val - 1147) 0
            else
              (#[444, 444, 444, 446, 446, 446, 448, 448, 448, 448, 450, 450, 450, 450,
                      450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450] :
                    Array (ℕ)).getD
                (r.val - 1172) 0)))

/-- Chunk 3 of the table `candidate12OrthogonalFamily07BundledMultiplePackedOffset`. -/
private def candidate12OrthogonalFamily07BundledMultiplePackedOffsetChunk3 (r : Fin 1596) : ℕ :=
  if r.val < 1396 then
        (if r.val < 1296 then
          (if r.val < 1246 then
            (if r.val < 1221 then
              (#[450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450, 450,
                      450, 450, 450, 450, 450, 450, 450, 450, 450, 452] :
                    Array (ℕ)).getD
                (r.val - 1197) 0
            else
              (#[452, 452, 454, 454, 454, 454, 454, 454, 454, 454, 454, 454, 454, 454,
                      454, 454, 454, 454, 456, 456, 456, 456, 456, 456, 456] :
                    Array (ℕ)).getD
                (r.val - 1221) 0)
          else
            (if r.val < 1271 then
              (#[456, 456, 456, 456, 456, 456, 456, 456, 456, 456, 456, 456, 458, 458,
                      458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458] :
                    Array (ℕ)).getD
                (r.val - 1246) 0
            else
              (#[458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458,
                      458, 458, 458, 458, 458, 458, 458, 458, 458, 458, 458] :
                    Array (ℕ)).getD
                (r.val - 1271) 0))
        else
          (if r.val < 1346 then
            (if r.val < 1321 then
              (#[460, 460, 460, 460, 460, 460, 460, 460, 460, 460, 460, 460, 460, 460,
                      460, 460, 460, 460, 460, 462, 462, 462, 462, 463, 463] :
                    Array (ℕ)).getD
                (r.val - 1296) 0
            else
              (#[463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 463, 464,
                      464, 464, 464, 464, 464, 464, 464, 464, 464, 464, 464] :
                    Array (ℕ)).getD
                (r.val - 1321) 0)
          else
            (if r.val < 1371 then
              (#[464, 464, 464, 464, 464, 464, 464, 464, 464, 464, 464, 464, 464, 464,
                      464, 464, 464, 464, 464, 464, 464, 464, 464, 464, 464] :
                    Array (ℕ)).getD
                (r.val - 1346) 0
            else
              (#[464, 465, 465, 465, 465, 465, 465, 465, 465, 465, 465, 465, 465, 465,
                      465, 465, 465, 465, 465, 465, 466, 466, 466, 466, 466] :
                    Array (ℕ)).getD
                (r.val - 1371) 0)))
      else
        (if r.val < 1496 then
          (if r.val < 1446 then
            (if r.val < 1421 then
              (#[466, 466, 466, 466, 466, 466, 466, 466, 466, 466, 466, 466, 466, 466,
                      467, 467, 467, 467, 467, 481, 481, 481, 481, 481, 481] :
                    Array (ℕ)).getD
                (r.val - 1396) 0
            else
              (#[481, 481, 481, 481, 481, 481, 481, 481, 481, 481, 481, 481, 481, 481,
                      481, 481, 481, 481, 481, 481, 481, 481, 481, 481, 481] :
                    Array (ℕ)).getD
                (r.val - 1421) 0)
          else
            (if r.val < 1471 then
              (#[481, 481, 482, 482, 482, 482, 482, 482, 482, 482, 482, 482, 482, 482,
                      482, 482, 482, 482, 482, 482, 482, 483, 483, 483, 483] :
                    Array (ℕ)).getD
                (r.val - 1446) 0
            else
              (#[483, 483, 483, 483, 485, 485, 485, 485, 485, 485, 485, 485, 485, 485,
                      485, 486, 486, 486, 486, 486, 486, 486, 486, 486, 486] :
                    Array (ℕ)).getD
                (r.val - 1471) 0))
        else
          (if r.val < 1546 then
            (if r.val < 1521 then
              (#[486, 486, 486, 486, 486, 486, 486, 486, 486, 486, 486, 486, 486, 486,
                      486, 486, 486, 486, 486, 486, 486, 486, 486, 486, 486] :
                    Array (ℕ)).getD
                (r.val - 1496) 0
            else
              (#[486, 486, 487, 488, 488, 488, 488, 488, 488, 488, 488, 488, 488, 488,
                      488, 488, 488, 488, 488, 488, 488, 488, 489, 489, 489] :
                    Array (ℕ)).getD
                (r.val - 1521) 0)
          else
            (if r.val < 1571 then
              (#[489, 489, 489, 489, 489, 489, 489, 489, 489, 489, 489, 489, 489, 489,
                      489, 489, 490, 490, 490, 490, 490, 490, 490, 490, 490] :
                    Array (ℕ)).getD
                (r.val - 1546) 0
            else
              (#[490, 490, 490, 490, 490, 490, 490, 490, 490, 490, 490, 490, 490, 490,
                      490, 490, 490, 490, 490, 490, 490, 490, 490, 490, 490] :
                    Array (ℕ)).getD
                (r.val - 1571) 0)))

private def candidate12OrthogonalFamily07BundledMultiplePackedOffset (r : Fin 1596) : ℕ :=
  (if r.val < 798 then
    (if r.val < 399 then candidate12OrthogonalFamily07BundledMultiplePackedOffsetChunk0 r else
      candidate12OrthogonalFamily07BundledMultiplePackedOffsetChunk1 r) else
    (if r.val < 1197 then candidate12OrthogonalFamily07BundledMultiplePackedOffsetChunk2 r else
      candidate12OrthogonalFamily07BundledMultiplePackedOffsetChunk3 r))

private def candidate12OrthogonalFamily07BundledMultiplePackedRow (r : Fin 1596) : Prop :=
  nineteenNaturalMultipleGuard r = true →
    rangeCheck 19 1596 (candidate12OrthogonalFamily07BundledTail.multipleCost r) r.val
        (candidate12OrthogonalFamily07BundledMultiplePackedOffset r)
        candidate12OrthogonalFamily07BundledMultiplePackedE
        candidate12OrthogonalFamily07BundledMultiplePackedN =
      true

private instance (r : Fin 1596) :
    Decidable (candidate12OrthogonalFamily07BundledMultiplePackedRow r) := by
  unfold candidate12OrthogonalFamily07BundledMultiplePackedRow; infer_instance

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow00 :
    ∀ t : Fin 64,
      ∀ h : 0 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨0 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow01 :
    ∀ t : Fin 64,
      ∀ h : 64 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨64 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow02 :
    ∀ t : Fin 64,
      ∀ h : 128 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨128 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow03 :
    ∀ t : Fin 64,
      ∀ h : 192 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨192 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow04 :
    ∀ t : Fin 64,
      ∀ h : 256 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨256 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow05 :
    ∀ t : Fin 64,
      ∀ h : 320 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨320 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow06 :
    ∀ t : Fin 64,
      ∀ h : 384 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨384 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow07 :
    ∀ t : Fin 64,
      ∀ h : 448 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨448 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow08 :
    ∀ t : Fin 64,
      ∀ h : 512 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨512 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow09 :
    ∀ t : Fin 64,
      ∀ h : 576 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨576 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow10 :
    ∀ t : Fin 64,
      ∀ h : 640 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨640 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow11 :
    ∀ t : Fin 64,
      ∀ h : 704 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨704 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow12 :
    ∀ t : Fin 64,
      ∀ h : 768 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨768 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow13 :
    ∀ t : Fin 64,
      ∀ h : 832 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨832 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow14 :
    ∀ t : Fin 64,
      ∀ h : 896 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨896 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow15 :
    ∀ t : Fin 64,
      ∀ h : 960 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨960 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow16 :
    ∀ t : Fin 64,
      ∀ h : 1024 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨1024 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow17 :
    ∀ t : Fin 64,
      ∀ h : 1088 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨1088 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow18 :
    ∀ t : Fin 64,
      ∀ h : 1152 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨1152 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow19 :
    ∀ t : Fin 64,
      ∀ h : 1216 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨1216 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow20 :
    ∀ t : Fin 64,
      ∀ h : 1280 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨1280 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow21 :
    ∀ t : Fin 64,
      ∀ h : 1344 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨1344 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow22 :
    ∀ t : Fin 64,
      ∀ h : 1408 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨1408 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow23 :
    ∀ t : Fin 64,
      ∀ h : 1472 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨1472 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedRow24 :
    ∀ t : Fin 64,
      ∀ h : 1536 + t.val < 1596,
        candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨1536 + t.val, h⟩ :=
  by decide +kernel

private theorem candidate12OrthogonalFamily07BundledMultiplePackedCover (r : Fin 1596) :
    candidate12OrthogonalFamily07BundledMultiplePackedRow r :=
  by
  let b : Fin 25 := ⟨r.val / 64, by omega⟩
  let t : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  have he : 64 * b.val + t.val = r.val := Nat.div_add_mod _ _
  have allRows :
    ∀ k : Fin 25,
      ∀ t : Fin 64,
        ∀ h : 64 * k.val + t.val < 1596,
          candidate12OrthogonalFamily07BundledMultiplePackedRow ⟨64 * k.val + t.val, h⟩ :=
    by
    intro k
    fin_cases k
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow00
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow01
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow02
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow03
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow04
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow05
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow06
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow07
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow08
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow09
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow10
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow11
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow12
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow13
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow14
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow15
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow16
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow17
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow18
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow19
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow20
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow21
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow22
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow23
    · exact candidate12OrthogonalFamily07BundledMultiplePackedRow24
  have good := allRows b t (by rw [he]; exact r.isLt)
  simpa only [he] using good

theorem candidate12OrthogonalFamily07BundledMultiplePacked_initial (n : ℕ) (hn : 0 < n)
    (hg : nineteenNaturalMultipleGuard ⟨n % 1596, Nat.mod_lt _ (by decide)⟩ = true)
    (hb :
      n ≤
        candidate12OrthogonalFamily07BundledTail.multipleCost
          ⟨n % 1596, Nat.mod_lt _ (by decide)⟩) :
    Represents candidate12OrthogonalFamily07BundledMatrix.toQuadraticForm' (19 * n) := by
  exact
    represents_scaled_initial (C :=
      candidate12OrthogonalFamily07BundledMultiplePackedCoeff) (s := 19) (P := 1596)
      (by decide) candidate12OrthogonalFamily07BundledTail.multipleCost
      nineteenNaturalMultipleGuard
      candidate12OrthogonalFamily07BundledMultiplePackedOffset (v :=
      candidate12OrthogonalFamily07BundledMultiplePackedV) (target :=
      candidate12OrthogonalFamily07BundledMultiplePackedN) (edge :=
      candidate12OrthogonalFamily07BundledMultiplePackedE) (step :=
      candidate12OrthogonalFamily07BundledMultiplePackedS) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide)
      candidate12OrthogonalFamily07BundledMultiplePackedCover n hn hg hb

theorem candidate12OrthogonalFamily07Bundled_universal :
    Universal candidate12OrthogonalFamily07BundledMatrix.toQuadraticForm' :=
  candidate12OrthogonalFamily07BundledTail.universal_of_represented_initials
    candidate12OrthogonalFamily07BundledUnitPacked_initial
    candidate12OrthogonalFamily07BundledMultiplePacked_initial

theorem candidate12OrthogonalFamily07Bundled_universal_of_comp {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (_hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = candidate12OrthogonalFamily07BundledMatrix.toQuadraticForm') :
    Universal Q := by
  apply universal_of_comp f
  rw [hf]
  exact candidate12OrthogonalFamily07Bundled_universal

end Freely290
