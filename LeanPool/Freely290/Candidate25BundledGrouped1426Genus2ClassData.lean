/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.CompactGroupedCosetTransfer
public import LeanPool.Freely290.DetFiftyEightPeriodicFamily
public import LeanPool.Freely290.GroupedMaskChunkMembership

/-! # Candidate 25 bundled grouped 1426 genus 2 class data

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 2 code
genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q2Code (j : ℕ) : ℕ :=
  (#[0, 0] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 2 mask
set 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q2MaskSet0 : List ℕ :=
  [1973119245894283325, 1973119245894283326, 9223372036854775804]
/-- The residue classes or their indices for candidate 25 bundled grouped 1426 genus 2 q 2 set. -/
def candidate25BundledGrouped1426Genus2Q2Set (r : ℕ) : List ℕ :=
  match r with
  | 0 => candidate25BundledGrouped1426Genus2Q2MaskSet0
  | _ => []

/-- The residue classes or their indices for candidate 25 bundled grouped 1426 genus 2 q 2 classes.
-/
def candidate25BundledGrouped1426Genus2Q2Classes (r : ℕ) :=
  candidate25BundledGrouped1426Genus2Q2Set (candidate25BundledGrouped1426Genus2Q2Code r)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 2 words
genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q2Words (j : ℕ) : ℕ :=
  (#[90] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 2 masks
genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q2Masks (j : ℕ) : ℕ :=
  (#[1973119245894283325, 1973119245894283326, 9223372036854775804] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 2 mask
genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q2Mask (i : ℕ) :=
  candidate25BundledGrouped1426Genus2Q2Masks
    (((candidate25BundledGrouped1426Genus2Q2Words (i / 32)) >>> (2 * (i % 32))) % 4)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 2 choice
genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q2Choice : SplitPrimeChart 2 → ℕ
  | .inl (a, b) => candidate25BundledGrouped1426Genus2Q2Mask (2 * a.val + b.val)
  | .inr (.inl z) => candidate25BundledGrouped1426Genus2Q2Mask (4 + z.val)
  | .inr (.inr b) => candidate25BundledGrouped1426Genus2Q2Mask (if b then 6 else 7)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 code
genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23Code (j : ℕ) : ℕ :=
  (#[0, 1, 1, 1, 1, 2, 1, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 2, 1, 2, 2, 2, 2] : Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 mask
set 0 part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MaskSet0Part0 : Array ℕ :=
  #[0x1ffffff000007, 0x1ffffff00000b, 0x1ffffff000013, 0x1ffffff000023, 0x1ffffff000043,
    0x1ffffff000083, 0x1ffffff000103, 0x1ffffff000203, 0x1ffffff000403, 0x1ffffff000803,
    0x1ffffff001003, 0x1ffffff002003, 0x1ffffff004003, 0x1ffffff008003, 0x1ffffff010003,
    0x1ffffff020003, 0x1ffffff040003, 0x1ffffff080003, 0x1ffffff100003, 0x1ffffff200003,
    0x1ffffff400003, 0x1ffffff800003, 0x354bffffff000003, 0x4ab5ffffff000003]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 mask
set 0 chunks genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MaskSet0Chunks : Array (Array ℕ) :=
  #[candidate25BundledGrouped1426Genus2Q23MaskSet0Part0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 mask
set 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MaskSet0 : List ℕ :=
  groupedMaskChunkList candidate25BundledGrouped1426Genus2Q23MaskSet0Chunks

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 mask
set 1 part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MaskSet1Part0 : Array ℕ :=
  #[0x0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 mask
set 1 chunks genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MaskSet1Chunks : Array (Array ℕ) :=
  #[candidate25BundledGrouped1426Genus2Q23MaskSet1Part0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 mask
set 1 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MaskSet1 : List ℕ :=
  groupedMaskChunkList candidate25BundledGrouped1426Genus2Q23MaskSet1Chunks

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 mask
set 2 part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MaskSet2Part0 : Array ℕ :=
  #[0x1ffffff00000f, 0x1ffffff000017, 0x1ffffff00001b, 0x1ffffff000027, 0x1ffffff00002b,
    0x1ffffff000033, 0x1ffffff000047, 0x1ffffff00004b, 0x1ffffff000053, 0x1ffffff000063,
    0x1ffffff000087, 0x1ffffff00008b, 0x1ffffff000093, 0x1ffffff0000a3, 0x1ffffff0000c3,
    0x1ffffff000107, 0x1ffffff00010b, 0x1ffffff000113, 0x1ffffff000123, 0x1ffffff000143,
    0x1ffffff000183, 0x1ffffff000207, 0x1ffffff00020b, 0x1ffffff000213, 0x1ffffff000223,
    0x1ffffff000243, 0x1ffffff000283, 0x1ffffff000303, 0x1ffffff000407, 0x1ffffff00040b,
    0x1ffffff000413, 0x1ffffff000423]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 mask
set 2 part 1 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MaskSet2Part1 : Array ℕ :=
  #[0x1ffffff000443, 0x1ffffff000483, 0x1ffffff000503, 0x1ffffff000603, 0x1ffffff000807,
    0x1ffffff00080b, 0x1ffffff000813, 0x1ffffff000823, 0x1ffffff000843, 0x1ffffff000883,
    0x1ffffff000903, 0x1ffffff000a03, 0x1ffffff000c03, 0x1ffffff001007, 0x1ffffff00100b,
    0x1ffffff001013, 0x1ffffff001023, 0x1ffffff001043, 0x1ffffff001083, 0x1ffffff001103,
    0x1ffffff001203, 0x1ffffff001403, 0x1ffffff001803, 0x1ffffff002007, 0x1ffffff00200b,
    0x1ffffff002013, 0x1ffffff002023, 0x1ffffff002043, 0x1ffffff002083, 0x1ffffff002103,
    0x1ffffff002203, 0x1ffffff002403]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 mask
set 2 part 2 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MaskSet2Part2 : Array ℕ :=
  #[0x1ffffff002803, 0x1ffffff003003, 0x1ffffff004007, 0x1ffffff00400b, 0x1ffffff004013,
    0x1ffffff004023, 0x1ffffff004043, 0x1ffffff004083, 0x1ffffff004103, 0x1ffffff004203,
    0x1ffffff004403, 0x1ffffff004803, 0x1ffffff005003, 0x1ffffff006003, 0x1ffffff008007,
    0x1ffffff00800b, 0x1ffffff008013, 0x1ffffff008023, 0x1ffffff008043, 0x1ffffff008083,
    0x1ffffff008103, 0x1ffffff008203, 0x1ffffff008403, 0x1ffffff008803, 0x1ffffff009003,
    0x1ffffff00a003, 0x1ffffff00c003, 0x1ffffff010007, 0x1ffffff01000b, 0x1ffffff010013,
    0x1ffffff010023, 0x1ffffff010043]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 mask
set 2 part 3 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MaskSet2Part3 : Array ℕ :=
  #[0x1ffffff010083, 0x1ffffff010103, 0x1ffffff010203, 0x1ffffff010403, 0x1ffffff010803,
    0x1ffffff011003, 0x1ffffff012003, 0x1ffffff014003, 0x1ffffff018003, 0x1ffffff020007,
    0x1ffffff02000b, 0x1ffffff020013, 0x1ffffff020023, 0x1ffffff020043, 0x1ffffff020083,
    0x1ffffff020103, 0x1ffffff020203, 0x1ffffff020403, 0x1ffffff020803, 0x1ffffff021003,
    0x1ffffff022003, 0x1ffffff024003, 0x1ffffff028003, 0x1ffffff030003, 0x1ffffff040007,
    0x1ffffff04000b, 0x1ffffff040013, 0x1ffffff040023, 0x1ffffff040043, 0x1ffffff040083,
    0x1ffffff040103, 0x1ffffff040203]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 mask
set 2 part 4 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MaskSet2Part4 : Array ℕ :=
  #[0x1ffffff040403, 0x1ffffff040803, 0x1ffffff041003, 0x1ffffff042003, 0x1ffffff044003,
    0x1ffffff048003, 0x1ffffff050003, 0x1ffffff060003, 0x1ffffff080007, 0x1ffffff08000b,
    0x1ffffff080013, 0x1ffffff080023, 0x1ffffff080043, 0x1ffffff080083, 0x1ffffff080103,
    0x1ffffff080203, 0x1ffffff080403, 0x1ffffff080803, 0x1ffffff081003, 0x1ffffff082003,
    0x1ffffff084003, 0x1ffffff088003, 0x1ffffff090003, 0x1ffffff0a0003, 0x1ffffff0c0003,
    0x1ffffff100007, 0x1ffffff10000b, 0x1ffffff100013, 0x1ffffff100023, 0x1ffffff100043,
    0x1ffffff100083, 0x1ffffff100103]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 mask
set 2 part 5 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MaskSet2Part5 : Array ℕ :=
  #[0x1ffffff100203, 0x1ffffff100403, 0x1ffffff100803, 0x1ffffff101003, 0x1ffffff102003,
    0x1ffffff104003, 0x1ffffff108003, 0x1ffffff110003, 0x1ffffff120003, 0x1ffffff140003,
    0x1ffffff180003, 0x1ffffff200007, 0x1ffffff20000b, 0x1ffffff200013, 0x1ffffff200023,
    0x1ffffff200043, 0x1ffffff200083, 0x1ffffff200103, 0x1ffffff200203, 0x1ffffff200403,
    0x1ffffff200803, 0x1ffffff201003, 0x1ffffff202003, 0x1ffffff204003, 0x1ffffff208003,
    0x1ffffff210003, 0x1ffffff220003, 0x1ffffff240003, 0x1ffffff280003, 0x1ffffff300003,
    0x1ffffff400007, 0x1ffffff40000b]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 mask
set 2 part 6 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MaskSet2Part6 : Array ℕ :=
  #[0x1ffffff400013, 0x1ffffff400023, 0x1ffffff400043, 0x1ffffff400083, 0x1ffffff400103,
    0x1ffffff400203, 0x1ffffff400403, 0x1ffffff400803, 0x1ffffff401003, 0x1ffffff402003,
    0x1ffffff404003, 0x1ffffff408003, 0x1ffffff410003, 0x1ffffff420003, 0x1ffffff440003,
    0x1ffffff480003, 0x1ffffff500003, 0x1ffffff600003, 0x1ffffff800007, 0x1ffffff80000b,
    0x1ffffff800013, 0x1ffffff800023, 0x1ffffff800043, 0x1ffffff800083, 0x1ffffff800103,
    0x1ffffff800203, 0x1ffffff800403, 0x1ffffff800803, 0x1ffffff801003, 0x1ffffff802003,
    0x1ffffff804003, 0x1ffffff808003]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 mask
set 2 part 7 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MaskSet2Part7 : Array ℕ :=
  #[0x1ffffff810003, 0x1ffffff820003, 0x1ffffff840003, 0x1ffffff880003, 0x1ffffff900003,
    0x1ffffffa00003, 0x1ffffffc00003, 0x354bffffff000007, 0x354bffffff00000b,
    0x354bffffff000013, 0x354bffffff000023, 0x354bffffff000043, 0x354bffffff000083,
    0x354bffffff000103, 0x354bffffff000203, 0x354bffffff000403, 0x354bffffff000803,
    0x354bffffff001003, 0x354bffffff002003, 0x354bffffff004003, 0x354bffffff008003,
    0x354bffffff010003, 0x354bffffff020003, 0x354bffffff040003, 0x354bffffff080003,
    0x354bffffff100003, 0x354bffffff200003, 0x354bffffff400003, 0x354bffffff800003,
    0x4ab5ffffff000007, 0x4ab5ffffff00000b, 0x4ab5ffffff000013]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 mask
set 2 part 8 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MaskSet2Part8 : Array ℕ :=
  #[0x4ab5ffffff000023, 0x4ab5ffffff000043, 0x4ab5ffffff000083, 0x4ab5ffffff000103,
    0x4ab5ffffff000203, 0x4ab5ffffff000403, 0x4ab5ffffff000803, 0x4ab5ffffff001003,
    0x4ab5ffffff002003, 0x4ab5ffffff004003, 0x4ab5ffffff008003, 0x4ab5ffffff010003,
    0x4ab5ffffff020003, 0x4ab5ffffff040003, 0x4ab5ffffff080003, 0x4ab5ffffff100003,
    0x4ab5ffffff200003, 0x4ab5ffffff400003, 0x4ab5ffffff800003, 0x7fffffffff000003]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 mask
set 2 chunks genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MaskSet2Chunks : Array (Array ℕ) :=
  #[candidate25BundledGrouped1426Genus2Q23MaskSet2Part0,
    candidate25BundledGrouped1426Genus2Q23MaskSet2Part1,
    candidate25BundledGrouped1426Genus2Q23MaskSet2Part2,
    candidate25BundledGrouped1426Genus2Q23MaskSet2Part3,
    candidate25BundledGrouped1426Genus2Q23MaskSet2Part4,
    candidate25BundledGrouped1426Genus2Q23MaskSet2Part5,
    candidate25BundledGrouped1426Genus2Q23MaskSet2Part6,
    candidate25BundledGrouped1426Genus2Q23MaskSet2Part7,
    candidate25BundledGrouped1426Genus2Q23MaskSet2Part8]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 mask
set 2 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MaskSet2 : List ℕ :=
  groupedMaskChunkList candidate25BundledGrouped1426Genus2Q23MaskSet2Chunks

/-- The residue classes or their indices for candidate 25 bundled grouped 1426 genus 2 q 23 chunk
set.
-/
def candidate25BundledGrouped1426Genus2Q23ChunkSet : ℕ → Array (Array ℕ)
  | 0 => candidate25BundledGrouped1426Genus2Q23MaskSet0Chunks
  | 1 => candidate25BundledGrouped1426Genus2Q23MaskSet1Chunks
  | 2 => candidate25BundledGrouped1426Genus2Q23MaskSet2Chunks
  | _ => #[]

/-- The residue classes or their indices for candidate 25 bundled grouped 1426 genus 2 q 23 set.
-/
def candidate25BundledGrouped1426Genus2Q23Set (r : ℕ) : List ℕ :=
  groupedMaskChunkList (candidate25BundledGrouped1426Genus2Q23ChunkSet r)

/-- The residue classes or their indices for candidate 25 bundled grouped 1426 genus 2 q 23 classes.
-/
def candidate25BundledGrouped1426Genus2Q23Classes (r : ℕ) :=
  candidate25BundledGrouped1426Genus2Q23Set (candidate25BundledGrouped1426Genus2Q23Code r)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 words
genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23Words (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x42dba7,
            0xd6201636a13c0000036003061c0f0016c00e47d000ce0009c915a00160000000],
          freelyPackedNat%[0x3726466a,
            0x86500000b40000000000009c0000223800000002e00000740b51200000e80000],
          freelyPackedNat%[0x10,
            0x6600003000464a8b03e00000006a7f00000002399154ed002d8001995c100000],
          freelyPackedNat%[0xbf1,
            0x5002795cd9001e4a80000000008a2e0694a005e03a2e006f8d09efc00000e600],
          freelyPackedNat%[0x272f80ef,
            0x5001ac00801100000000000000288f80224004b8413000001083cc8250000114],
          freelyPackedNat%[0x12c31f27,
            0x70eadc00a400000000015802265e178018cb95480042000000000953e469e6d5],
          freelyPackedNat%[0x9400000a,
            0x600001d2320e34000006f000007b05801851900000000000000fe0c003680045],
          freelyPackedNat%[0x668010a0,
            0x06b800004d0131dee0029494c20087899583f00001400000000007234c1c0004],
          freelyPackedNat%[0x678f5b80,
            0x0002888d16363bc000081ac9e2000000134d3000000091049b64000280006a00],
          freelyPackedNat%[0x67270000,
            0x00025800001c0508600003d8000000399fe208e14c0000000000062000012711],
          freelyPackedNat%[0x400000,
            0x000154000031b5a3a005e8021475003a800824f96400c500000000000021062a],
          freelyPackedNat%[0x9,
            0xd8f00102d8000000000331d98600519e89090003c877296d800c000000017600],
          1868854885578000840089980787028222287801552700507525899217883069745417464832,
          839498424541033106654848833464052728143884746181270051114289571098416455238797,
          freelyPackedNat%[0x75c9c003,
            0x0002fcca5700801660071a3800001e0021a009180000865892c0000763500105],
          freelyPackedNat%[0xdc08001,
            0xf0000000000000110150002a580000000000355890005a340006efd691240000],
          freelyPackedNat%[0x5d440527,
            0xe003240000003d000004a00000005380000e10000000b5001c063266580072f8],
          2417852053579670277890560] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 masks
part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MasksPart0 : Array ℕ :=
  #[0, 562949936644103, 562949936644107, 562949936644111, 562949936644115,
    562949936644119, 562949936644123, 562949936644131, 562949936644135, 562949936644139,
    562949936644147, 562949936644163, 562949936644167, 562949936644171, 562949936644179,
    562949936644195, 562949936644227, 562949936644231, 562949936644235, 562949936644243,
    562949936644259, 562949936644291, 562949936644355, 562949936644359, 562949936644363,
    562949936644371, 562949936644387, 562949936644419, 562949936644483, 562949936644611,
    562949936644615, 562949936644619, 562949936644627, 562949936644643, 562949936644675,
    562949936644739, 562949936644867, 562949936645123, 562949936645127, 562949936645131,
    562949936645139, 562949936645155, 562949936645187, 562949936645251, 562949936645379,
    562949936645635, 562949936646147, 562949936646151, 562949936646155, 562949936646163,
    562949936646179, 562949936646211, 562949936646275, 562949936646403, 562949936646659,
    562949936647171, 562949936648195, 562949936648199, 562949936648203, 562949936648211,
    562949936648227, 562949936648259, 562949936648323, 562949936648451]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 masks
part 1 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MasksPart1 : Array ℕ :=
  #[562949936648707, 562949936649219, 562949936650243, 562949936652291, 562949936652295,
    562949936652299, 562949936652307, 562949936652323, 562949936652355, 562949936652419,
    562949936652547, 562949936652803, 562949936653315, 562949936654339, 562949936656387,
    562949936660483, 562949936660487, 562949936660491, 562949936660499, 562949936660515,
    562949936660547, 562949936660611, 562949936660739, 562949936660995, 562949936661507,
    562949936662531, 562949936664579, 562949936668675, 562949936676867, 562949936676871,
    562949936676875, 562949936676883, 562949936676899, 562949936676931, 562949936676995,
    562949936677123, 562949936677379, 562949936677891, 562949936678915, 562949936680963,
    562949936685059, 562949936693251, 562949936709635, 562949936709639, 562949936709643,
    562949936709651, 562949936709667, 562949936709699, 562949936709763, 562949936709891,
    562949936710147, 562949936710659, 562949936711683, 562949936713731, 562949936717827,
    562949936726019, 562949936742403, 562949936775171, 562949936775175, 562949936775179,
    562949936775187, 562949936775203, 562949936775235, 562949936775299]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 masks
part 2 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MasksPart2 : Array ℕ :=
  #[562949936775427, 562949936775683, 562949936776195, 562949936777219, 562949936779267,
    562949936783363, 562949936791555, 562949936807939, 562949936840707, 562949936906243,
    562949936906247, 562949936906251, 562949936906259, 562949936906275, 562949936906307,
    562949936906371, 562949936906499, 562949936906755, 562949936907267, 562949936908291,
    562949936910339, 562949936914435, 562949936922627, 562949936939011, 562949936971779,
    562949937037315, 562949937168387, 562949937168391, 562949937168395, 562949937168403,
    562949937168419, 562949937168451, 562949937168515, 562949937168643, 562949937168899,
    562949937169411, 562949937170435, 562949937172483, 562949937176579, 562949937184771,
    562949937201155, 562949937233923, 562949937299459, 562949937430531, 562949937692675,
    562949937692679, 562949937692683, 562949937692691, 562949937692707, 562949937692739,
    562949937692803, 562949937692931, 562949937693187, 562949937693699, 562949937694723,
    562949937696771, 562949937700867, 562949937709059, 562949937725443, 562949937758211,
    562949937823747, 562949937954819, 562949938216963, 562949938741251]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 masks
part 3 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MasksPart3 : Array ℕ :=
  #[562949938741255, 562949938741259, 562949938741267, 562949938741283, 562949938741315,
    562949938741379, 562949938741507, 562949938741763, 562949938742275, 562949938743299,
    562949938745347, 562949938749443, 562949938757635, 562949938774019, 562949938806787,
    562949938872323, 562949939003395, 562949939265539, 562949939789827, 562949940838403,
    562949940838407, 562949940838411, 562949940838419, 562949940838435, 562949940838467,
    562949940838531, 562949940838659, 562949940838915, 562949940839427, 562949940840451,
    562949940842499, 562949940846595, 562949940854787, 562949940871171, 562949940903939,
    562949940969475, 562949941100547, 562949941362691, 562949941886979, 562949942935555,
    562949945032707, 562949945032711, 562949945032715, 562949945032723, 562949945032739,
    562949945032771, 562949945032835, 562949945032963, 562949945033219, 562949945033731,
    562949945034755, 562949945036803, 562949945040899, 562949945049091, 562949945065475,
    562949945098243, 562949945163779, 562949945294851, 562949945556995, 562949946081283,
    562949947129859, 562949949227011, 3840444582223413251, 3840444582223413255]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 masks
part 4 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23MasksPart4 : Array ℕ :=
  #[3840444582223413259, 3840444582223413267, 3840444582223413283, 3840444582223413315,
    3840444582223413379, 3840444582223413507, 3840444582223413763, 3840444582223414275,
    3840444582223415299, 3840444582223417347, 3840444582223421443, 3840444582223429635,
    3840444582223446019, 3840444582223478787, 3840444582223544323, 3840444582223675395,
    3840444582223937539, 3840444582224461827, 3840444582225510403, 3840444582227607555,
    3840444582231801859, 5383490404551229443, 5383490404551229447, 5383490404551229451,
    5383490404551229459, 5383490404551229475, 5383490404551229507, 5383490404551229571,
    5383490404551229699, 5383490404551229955, 5383490404551230467, 5383490404551231491,
    5383490404551233539, 5383490404551237635, 5383490404551245827, 5383490404551262211,
    5383490404551294979, 5383490404551360515, 5383490404551491587, 5383490404551753731,
    5383490404552278019, 5383490404553326595, 5383490404555423747, 5383490404559618051,
    9223372036837998595]

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 masks
genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23Masks (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate25BundledGrouped1426Genus2Q23MasksPart0
    | 1 => candidate25BundledGrouped1426Genus2Q23MasksPart1
    | 2 => candidate25BundledGrouped1426Genus2Q23MasksPart2
    | 3 => candidate25BundledGrouped1426Genus2Q23MasksPart3
    | 4 => candidate25BundledGrouped1426Genus2Q23MasksPart4
    | _ => #[]
  part.getD (j % 64) 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 mask
genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23Mask (i : ℕ) :=
  candidate25BundledGrouped1426Genus2Q23Masks
    (((candidate25BundledGrouped1426Genus2Q23Words (i / 32)) >>> (9 * (i % 32))) % 512)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 23 choice
genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q23Choice : SplitPrimeChart 23 → ℕ
  | .inl (a, b) => candidate25BundledGrouped1426Genus2Q23Mask (23 * a.val + b.val)
  | .inr (.inl z) => candidate25BundledGrouped1426Genus2Q23Mask (529 + z.val)
  | .inr (.inr b) => candidate25BundledGrouped1426Genus2Q23Mask (if b then 552 else 553)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 code
genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31Code (j : ℕ) : ℕ :=
  (#[0, 1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 2, 2, 2, 1, 2, 1, 2, 1, 1, 1, 2, 2, 2, 2, 1, 2, 2,
          1, 2, 2] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 0 part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet0Part0 : Array ℕ :=
  #[0x1ffffff, 0x2ffffff, 0x4ffffff, 0x8ffffff, 0x10ffffff, 0x20ffffff, 0x40ffffff,
    0x80ffffff, 0x100ffffff, 0x200ffffff, 0x400ffffff, 0x800ffffff, 0x1000ffffff,
    0x2000ffffff, 0x4000ffffff, 0x8000ffffff, 0x10000ffffff, 0x20000ffffff, 0x40000ffffff,
    0x80000ffffff, 0x100000ffffff, 0x200000ffffff, 0x400000ffffff, 0x800000ffffff,
    0x1000000ffffff, 0x120000000ffffff, 0x240000000ffffff, 0x480000000ffffff,
    0x802000000ffffff, 0x1004000000ffffff, 0x2010000000ffffff, 0x4008000000ffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 0 chunks genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet0Chunks : Array (Array ℕ) :=
  #[candidate25BundledGrouped1426Genus2Q31MaskSet0Part0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet0 : List ℕ :=
  groupedMaskChunkList candidate25BundledGrouped1426Genus2Q31MaskSet0Chunks

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 1 part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet1Part0 : Array ℕ :=
  #[0x3ffffff, 0x5ffffff, 0x6ffffff, 0x9ffffff, 0xaffffff, 0xcffffff, 0x11ffffff,
    0x12ffffff, 0x14ffffff, 0x18ffffff, 0x21ffffff, 0x22ffffff, 0x24ffffff, 0x28ffffff,
    0x30ffffff, 0x41ffffff, 0x42ffffff, 0x44ffffff, 0x48ffffff, 0x50ffffff, 0x60ffffff,
    0x81ffffff, 0x82ffffff, 0x84ffffff, 0x88ffffff, 0x90ffffff, 0xa0ffffff, 0xc0ffffff,
    0x101ffffff, 0x102ffffff, 0x104ffffff, 0x108ffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 1 part 1 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet1Part1 : Array ℕ :=
  #[0x110ffffff, 0x120ffffff, 0x140ffffff, 0x180ffffff, 0x201ffffff, 0x202ffffff,
    0x204ffffff, 0x208ffffff, 0x210ffffff, 0x220ffffff, 0x240ffffff, 0x280ffffff,
    0x300ffffff, 0x401ffffff, 0x402ffffff, 0x404ffffff, 0x408ffffff, 0x410ffffff,
    0x420ffffff, 0x440ffffff, 0x480ffffff, 0x500ffffff, 0x600ffffff, 0x801ffffff,
    0x802ffffff, 0x804ffffff, 0x808ffffff, 0x810ffffff, 0x820ffffff, 0x840ffffff,
    0x880ffffff, 0x900ffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 1 part 2 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet1Part2 : Array ℕ :=
  #[0xa00ffffff, 0xc00ffffff, 0x1001ffffff, 0x1002ffffff, 0x1004ffffff, 0x1008ffffff,
    0x1010ffffff, 0x1020ffffff, 0x1040ffffff, 0x1080ffffff, 0x1100ffffff, 0x1200ffffff,
    0x1400ffffff, 0x1800ffffff, 0x2001ffffff, 0x2002ffffff, 0x2004ffffff, 0x2008ffffff,
    0x2010ffffff, 0x2020ffffff, 0x2040ffffff, 0x2080ffffff, 0x2100ffffff, 0x2200ffffff,
    0x2400ffffff, 0x2800ffffff, 0x3000ffffff, 0x4001ffffff, 0x4002ffffff, 0x4004ffffff,
    0x4008ffffff, 0x4010ffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 1 part 3 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet1Part3 : Array ℕ :=
  #[0x4020ffffff, 0x4040ffffff, 0x4080ffffff, 0x4100ffffff, 0x4200ffffff, 0x4400ffffff,
    0x4800ffffff, 0x5000ffffff, 0x6000ffffff, 0x8001ffffff, 0x8002ffffff, 0x8004ffffff,
    0x8008ffffff, 0x8010ffffff, 0x8020ffffff, 0x8040ffffff, 0x8080ffffff, 0x8100ffffff,
    0x8200ffffff, 0x8400ffffff, 0x8800ffffff, 0x9000ffffff, 0xa000ffffff, 0xc000ffffff,
    0x10001ffffff, 0x10002ffffff, 0x10004ffffff, 0x10008ffffff, 0x10010ffffff,
    0x10020ffffff, 0x10040ffffff, 0x10080ffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 1 part 4 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet1Part4 : Array ℕ :=
  #[0x10100ffffff, 0x10200ffffff, 0x10400ffffff, 0x10800ffffff, 0x11000ffffff,
    0x12000ffffff, 0x14000ffffff, 0x18000ffffff, 0x20001ffffff, 0x20002ffffff,
    0x20004ffffff, 0x20008ffffff, 0x20010ffffff, 0x20020ffffff, 0x20040ffffff,
    0x20080ffffff, 0x20100ffffff, 0x20200ffffff, 0x20400ffffff, 0x20800ffffff,
    0x21000ffffff, 0x22000ffffff, 0x24000ffffff, 0x28000ffffff, 0x30000ffffff,
    0x40001ffffff, 0x40002ffffff, 0x40004ffffff, 0x40008ffffff, 0x40010ffffff,
    0x40020ffffff, 0x40040ffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 1 part 5 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet1Part5 : Array ℕ :=
  #[0x40080ffffff, 0x40100ffffff, 0x40200ffffff, 0x40400ffffff, 0x40800ffffff,
    0x41000ffffff, 0x42000ffffff, 0x44000ffffff, 0x48000ffffff, 0x50000ffffff,
    0x60000ffffff, 0x80001ffffff, 0x80002ffffff, 0x80004ffffff, 0x80008ffffff,
    0x80010ffffff, 0x80020ffffff, 0x80040ffffff, 0x80080ffffff, 0x80100ffffff,
    0x80200ffffff, 0x80400ffffff, 0x80800ffffff, 0x81000ffffff, 0x82000ffffff,
    0x84000ffffff, 0x88000ffffff, 0x90000ffffff, 0xa0000ffffff, 0xc0000ffffff,
    0x100001ffffff, 0x100002ffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 1 part 6 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet1Part6 : Array ℕ :=
  #[0x100004ffffff, 0x100008ffffff, 0x100010ffffff, 0x100020ffffff, 0x100040ffffff,
    0x100080ffffff, 0x100100ffffff, 0x100200ffffff, 0x100400ffffff, 0x100800ffffff,
    0x101000ffffff, 0x102000ffffff, 0x104000ffffff, 0x108000ffffff, 0x110000ffffff,
    0x120000ffffff, 0x140000ffffff, 0x180000ffffff, 0x200001ffffff, 0x200002ffffff,
    0x200004ffffff, 0x200008ffffff, 0x200010ffffff, 0x200020ffffff, 0x200040ffffff,
    0x200080ffffff, 0x200100ffffff, 0x200200ffffff, 0x200400ffffff, 0x200800ffffff,
    0x201000ffffff, 0x202000ffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 1 part 7 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet1Part7 : Array ℕ :=
  #[0x204000ffffff, 0x208000ffffff, 0x210000ffffff, 0x220000ffffff, 0x240000ffffff,
    0x280000ffffff, 0x300000ffffff, 0x400001ffffff, 0x400002ffffff, 0x400004ffffff,
    0x400008ffffff, 0x400010ffffff, 0x400020ffffff, 0x400040ffffff, 0x400080ffffff,
    0x400100ffffff, 0x400200ffffff, 0x400400ffffff, 0x400800ffffff, 0x401000ffffff,
    0x402000ffffff, 0x404000ffffff, 0x408000ffffff, 0x410000ffffff, 0x420000ffffff,
    0x440000ffffff, 0x480000ffffff, 0x500000ffffff, 0x600000ffffff, 0x800001ffffff,
    0x800002ffffff, 0x800004ffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 1 part 8 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet1Part8 : Array ℕ :=
  #[0x800008ffffff, 0x800010ffffff, 0x800020ffffff, 0x800040ffffff, 0x800080ffffff,
    0x800100ffffff, 0x800200ffffff, 0x800400ffffff, 0x800800ffffff, 0x801000ffffff,
    0x802000ffffff, 0x804000ffffff, 0x808000ffffff, 0x810000ffffff, 0x820000ffffff,
    0x840000ffffff, 0x880000ffffff, 0x900000ffffff, 0xa00000ffffff, 0xc00000ffffff,
    0x1000001ffffff, 0x1000002ffffff, 0x1000004ffffff, 0x1000008ffffff, 0x1000010ffffff,
    0x1000020ffffff, 0x1000040ffffff, 0x1000080ffffff, 0x1000100ffffff, 0x1000200ffffff,
    0x1000400ffffff, 0x1000800ffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 1 part 9 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet1Part9 : Array ℕ :=
  #[0x1001000ffffff, 0x1002000ffffff, 0x1004000ffffff, 0x1008000ffffff, 0x1010000ffffff,
    0x1020000ffffff, 0x1040000ffffff, 0x1080000ffffff, 0x1100000ffffff, 0x1200000ffffff,
    0x1400000ffffff, 0x1800000ffffff, 0x120000001ffffff, 0x120000002ffffff,
    0x120000004ffffff, 0x120000008ffffff, 0x120000010ffffff, 0x120000020ffffff,
    0x120000040ffffff, 0x120000080ffffff, 0x120000100ffffff, 0x120000200ffffff,
    0x120000400ffffff, 0x120000800ffffff, 0x120001000ffffff, 0x120002000ffffff,
    0x120004000ffffff, 0x120008000ffffff, 0x120010000ffffff, 0x120020000ffffff,
    0x120040000ffffff, 0x120080000ffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 1 part 10 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet1Part10 : Array ℕ :=
  #[0x120100000ffffff, 0x120200000ffffff, 0x120400000ffffff, 0x120800000ffffff,
    0x121000000ffffff, 0x240000001ffffff, 0x240000002ffffff, 0x240000004ffffff,
    0x240000008ffffff, 0x240000010ffffff, 0x240000020ffffff, 0x240000040ffffff,
    0x240000080ffffff, 0x240000100ffffff, 0x240000200ffffff, 0x240000400ffffff,
    0x240000800ffffff, 0x240001000ffffff, 0x240002000ffffff, 0x240004000ffffff,
    0x240008000ffffff, 0x240010000ffffff, 0x240020000ffffff, 0x240040000ffffff,
    0x240080000ffffff, 0x240100000ffffff, 0x240200000ffffff, 0x240400000ffffff,
    0x240800000ffffff, 0x241000000ffffff, 0x480000001ffffff, 0x480000002ffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 1 part 11 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet1Part11 : Array ℕ :=
  #[0x480000004ffffff, 0x480000008ffffff, 0x480000010ffffff, 0x480000020ffffff,
    0x480000040ffffff, 0x480000080ffffff, 0x480000100ffffff, 0x480000200ffffff,
    0x480000400ffffff, 0x480000800ffffff, 0x480001000ffffff, 0x480002000ffffff,
    0x480004000ffffff, 0x480008000ffffff, 0x480010000ffffff, 0x480020000ffffff,
    0x480040000ffffff, 0x480080000ffffff, 0x480100000ffffff, 0x480200000ffffff,
    0x480400000ffffff, 0x480800000ffffff, 0x481000000ffffff, 0x802000001ffffff,
    0x802000002ffffff, 0x802000004ffffff, 0x802000008ffffff, 0x802000010ffffff,
    0x802000020ffffff, 0x802000040ffffff, 0x802000080ffffff, 0x802000100ffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 1 part 12 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet1Part12 : Array ℕ :=
  #[0x802000200ffffff, 0x802000400ffffff, 0x802000800ffffff, 0x802001000ffffff,
    0x802002000ffffff, 0x802004000ffffff, 0x802008000ffffff, 0x802010000ffffff,
    0x802020000ffffff, 0x802040000ffffff, 0x802080000ffffff, 0x802100000ffffff,
    0x802200000ffffff, 0x802400000ffffff, 0x802800000ffffff, 0x803000000ffffff,
    0x1004000001ffffff, 0x1004000002ffffff, 0x1004000004ffffff, 0x1004000008ffffff,
    0x1004000010ffffff, 0x1004000020ffffff, 0x1004000040ffffff, 0x1004000080ffffff,
    0x1004000100ffffff, 0x1004000200ffffff, 0x1004000400ffffff, 0x1004000800ffffff,
    0x1004001000ffffff, 0x1004002000ffffff, 0x1004004000ffffff, 0x1004008000ffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 1 part 13 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet1Part13 : Array ℕ :=
  #[0x1004010000ffffff, 0x1004020000ffffff, 0x1004040000ffffff, 0x1004080000ffffff,
    0x1004100000ffffff, 0x1004200000ffffff, 0x1004400000ffffff, 0x1004800000ffffff,
    0x1005000000ffffff, 0x2010000001ffffff, 0x2010000002ffffff, 0x2010000004ffffff,
    0x2010000008ffffff, 0x2010000010ffffff, 0x2010000020ffffff, 0x2010000040ffffff,
    0x2010000080ffffff, 0x2010000100ffffff, 0x2010000200ffffff, 0x2010000400ffffff,
    0x2010000800ffffff, 0x2010001000ffffff, 0x2010002000ffffff, 0x2010004000ffffff,
    0x2010008000ffffff, 0x2010010000ffffff, 0x2010020000ffffff, 0x2010040000ffffff,
    0x2010080000ffffff, 0x2010100000ffffff, 0x2010200000ffffff, 0x2010400000ffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 1 part 14 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet1Part14 : Array ℕ :=
  #[0x2010800000ffffff, 0x2011000000ffffff, 0x4008000001ffffff, 0x4008000002ffffff,
    0x4008000004ffffff, 0x4008000008ffffff, 0x4008000010ffffff, 0x4008000020ffffff,
    0x4008000040ffffff, 0x4008000080ffffff, 0x4008000100ffffff, 0x4008000200ffffff,
    0x4008000400ffffff, 0x4008000800ffffff, 0x4008001000ffffff, 0x4008002000ffffff,
    0x4008004000ffffff, 0x4008008000ffffff, 0x4008010000ffffff, 0x4008020000ffffff,
    0x4008040000ffffff, 0x4008080000ffffff, 0x4008100000ffffff, 0x4008200000ffffff,
    0x4008400000ffffff, 0x4008800000ffffff, 0x4009000000ffffff, 0x360000000ffffff,
    0x5a0000000ffffff, 0x6c0000000ffffff, 0x922000000ffffff, 0xa42000000ffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 1 part 15 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet1Part15 : Array ℕ :=
  #[0xc82000000ffffff, 0x1124000000ffffff, 0x1244000000ffffff, 0x1484000000ffffff,
    0x1806000000ffffff, 0x2130000000ffffff, 0x2250000000ffffff, 0x2490000000ffffff,
    0x2812000000ffffff, 0x3014000000ffffff, 0x4128000000ffffff, 0x4248000000ffffff,
    0x4488000000ffffff, 0x480a000000ffffff, 0x500c000000ffffff, 0x6018000000ffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 1 chunks genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet1Chunks : Array (Array ℕ) :=
  #[candidate25BundledGrouped1426Genus2Q31MaskSet1Part0,
    candidate25BundledGrouped1426Genus2Q31MaskSet1Part1,
    candidate25BundledGrouped1426Genus2Q31MaskSet1Part2,
    candidate25BundledGrouped1426Genus2Q31MaskSet1Part3,
    candidate25BundledGrouped1426Genus2Q31MaskSet1Part4,
    candidate25BundledGrouped1426Genus2Q31MaskSet1Part5,
    candidate25BundledGrouped1426Genus2Q31MaskSet1Part6,
    candidate25BundledGrouped1426Genus2Q31MaskSet1Part7,
    candidate25BundledGrouped1426Genus2Q31MaskSet1Part8,
    candidate25BundledGrouped1426Genus2Q31MaskSet1Part9,
    candidate25BundledGrouped1426Genus2Q31MaskSet1Part10,
    candidate25BundledGrouped1426Genus2Q31MaskSet1Part11,
    candidate25BundledGrouped1426Genus2Q31MaskSet1Part12,
    candidate25BundledGrouped1426Genus2Q31MaskSet1Part13,
    candidate25BundledGrouped1426Genus2Q31MaskSet1Part14,
    candidate25BundledGrouped1426Genus2Q31MaskSet1Part15]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 1 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet1 : List ℕ :=
  groupedMaskChunkList candidate25BundledGrouped1426Genus2Q31MaskSet1Chunks

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 2 part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet2Part0 : Array ℕ :=
  #[0x0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 2 chunks genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet2Chunks : Array (Array ℕ) :=
  #[candidate25BundledGrouped1426Genus2Q31MaskSet2Part0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
set 2 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MaskSet2 : List ℕ :=
  groupedMaskChunkList candidate25BundledGrouped1426Genus2Q31MaskSet2Chunks

/-- The residue classes or their indices for candidate 25 bundled grouped 1426 genus 2 q 31 chunk
set.
-/
def candidate25BundledGrouped1426Genus2Q31ChunkSet : ℕ → Array (Array ℕ)
  | 0 => candidate25BundledGrouped1426Genus2Q31MaskSet0Chunks
  | 1 => candidate25BundledGrouped1426Genus2Q31MaskSet1Chunks
  | 2 => candidate25BundledGrouped1426Genus2Q31MaskSet2Chunks
  | _ => #[]

/-- The residue classes or their indices for candidate 25 bundled grouped 1426 genus 2 q 31 set.
-/
def candidate25BundledGrouped1426Genus2Q31Set (r : ℕ) : List ℕ :=
  groupedMaskChunkList (candidate25BundledGrouped1426Genus2Q31ChunkSet r)

/-- The residue classes or their indices for candidate 25 bundled grouped 1426 genus 2 q 31 classes.
-/
def candidate25BundledGrouped1426Genus2Q31Classes (r : ℕ) :=
  candidate25BundledGrouped1426Genus2Q31Set (candidate25BundledGrouped1426Genus2Q31Code r)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 words
genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31Words (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x68df90007c3dc8f3,
            0x74005e00000000000006d0531219700000000000015f000a53190c2b80076d7c],
          freelyPackedNat%[0xe35,
            0xd1330e800000006e147000690010179000002020002c000000d8bb000ed00193],
          freelyPackedNat%[0x16c34d545d4007,
            0x8d0e0001483c9f0000000059680cb0006c090004e12b000002b400000000017e],
          freelyPackedNat%[0xdc1b800290384,
            0xc4006d482000700000008122000ef000000000025c0052de500000448007cdb3],
          freelyPackedNat%[0x79c40111ce50c006,
            0xe52631c00178f8001d8535a400000429fc0012e000002d800000002740000196],
          freelyPackedNat%[0x35be00000000000,
            0x00008200000019000830005500000000c40009c000bd000001cc000016e6bd7f],
          freelyPackedNat%[0x13918c002,
            0x68002400000000000006a4860e4621a84c7ac004a00000149001687d4fe3f190],
          freelyPackedNat%[0x710000053e090,
            0x0000754003380009c00469530020100104000b40b8003e5640000000198379d0],
          freelyPackedNat%[0x2fc004bc00118000,
            0x00000890f0002f001a200057000003a13d2e0c50296217000001d7001c90018d],
          freelyPackedNat%[0x76800000e90,
            0x000000094000003d800001df00000000b0001700001026c9882dbf6b11e41585],
          freelyPackedNat%[0x130001f6001520,
            0x00001d110000006ac00009fe528a950163421210a879001ba000da0000000189],
          freelyPackedNat%[0x1ac003440045c001,
            0x9c25001d66a0000011900058001730005d00000749c80fc7b3919d0740000191],
          freelyPackedNat%[0x4d80000000000001,
            0x1c000000000000830000016d2bd3200000001bb12c007c4fd001560003400192],
          freelyPackedNat%[0x1f70003c000005,
            0x40000019f5dc8e3acba300b907d460d5ca001090000038800694ab455e203981],
          freelyPackedNat%[0x4088700023798003,
            0xa876584000011c2f800704564f1f00000049c00000df000c800003000000018b],
          freelyPackedNat%[0x3cc0000125000a05,
            0x9400678047e8ac714004e8c9000001040000000818000019c0003155c0000194],
          freelyPackedNat%[0x265a8800,
            0x014c1a00071de900000168000000052000000e13fc007780000000000210018a],
          freelyPackedNat%[0x10359c00000003,
            0x09a76d8b2000000013e1dc0007800000003600000072668003b1290008b4fe0d],
          freelyPackedNat%[0x5800000000000007,
            0x0c00810854743e000f2150a8000e77b12a81c000009e0004d0000019551001ee],
          freelyPackedNat%[0x47c5f6f0007,
            0xbcfb560000007a5102b2580035c000000002428001ae00000000000012d22982],
          freelyPackedNat%[0xfa72c00000002,
            0xd4003280b114000007d13cd9001f4000000000000000000001380006e055bd7d],
          freelyPackedNat%[0x6dc0000000001aa7,
            0xc8000000018137001e1380990011b0015a0001869866000177a8005e4005398c],
          freelyPackedNat%[0x24dd4000002c4750,
            0x00070015e00043001131480000081284116b4000003d418005c8f40000000184],
          freelyPackedNat%[0x1160011166c000,
            0x000000000504a2354003d5f8248610008477166000005a4000020a000007098f],
          freelyPackedNat%[0x8d2dc0080c640,
            0x00007a037000d6128001400000000001b2554cf000124b000000007006d00195],
          freelyPackedNat%[0xd23c599000000,
            0x00000013456c001bc0042c00481710000000000001c47fc13734000000000180],
          freelyPackedNat%[0x5640022400434000,
            0x5800460d400000335fd145ed0000068400001c6000004d47e0a40074ca60c983],
          freelyPackedNat%[0x48c00839d9000000,
            0x003350800000000016b29c0000000245bd0015c014c300100000883b80000186],
          freelyPackedNat%[0x7000000d0004060,
            0x00e5000000017a0b40016d14001d10007803c00841450000000042000001258e],
          freelyPackedNat%[0x2a9b105400001073,
            0x6d3b001767760000000331cc0c0080008c000000000000000000002cc002f17b],
          freelyPackedNat%[0x1fc0000000000000,
            0x0000000c10000c0edb025400001e07ed5d0012428cf000000069cf3998800187],
          1024] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 masks
part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MasksPart0 : Array ℕ :=
  #[0, 33554431, 50331647, 67108863, 83886079, 100663295, 117440511, 150994943, 167772159,
    184549375, 218103807, 285212671, 301989887, 318767103, 352321535, 419430399,
    553648127, 570425343, 587202559, 620756991, 687865855, 822083583, 1090519039,
    1107296255, 1124073471, 1157627903, 1224736767, 1358954495, 1627389951, 2164260863,
    2181038079, 2197815295, 2231369727, 2298478591, 2432696319, 2701131775, 3238002687,
    4311744511, 4328521727, 4345298943, 4378853375, 4445962239, 4580179967, 4848615423,
    5385486335, 6459228159, 8606711807, 8623489023, 8640266239, 8673820671, 8740929535,
    8875147263, 9143582719, 9680453631, 10754195455, 12901679103, 17196646399,
    17213423615, 17230200831, 17263755263, 17330864127, 17465081855, 17733517311,
    18270388223]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 masks
part 1 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MasksPart1 : Array ℕ :=
  #[19344130047, 21491613695, 25786580991, 34376515583, 34393292799, 34410070015,
    34443624447, 34510733311, 34644951039, 34913386495, 35450257407, 36523999231,
    38671482879, 42966450175, 51556384767, 68736253951, 68753031167, 68769808383,
    68803362815, 68870471679, 69004689407, 69273124863, 69809995775, 70883737599,
    73031221247, 77326188543, 85916123135, 103095992319, 137455730687, 137472507903,
    137489285119, 137522839551, 137589948415, 137724166143, 137992601599, 138529472511,
    139603214335, 141750697983, 146045665279, 154635599871, 171815469055, 206175207423,
    274894684159, 274911461375, 274928238591, 274961793023, 275028901887, 275163119615,
    275431555071, 275968425983, 277042167807, 279189651455, 283484618751, 292074553343,
    309254422527, 343614160895, 412333637631, 549772591103, 549789368319, 549806145535,
    549839699967, 549906808831, 550041026559, 550309462015]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 masks
part 2 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MasksPart2 : Array ℕ :=
  #[550846332927, 551920074751, 554067558399, 558362525695, 566952460287, 584132329471,
    618492067839, 687211544575, 824650498047, 1099528404991, 1099545182207, 1099561959423,
    1099595513855, 1099662622719, 1099796840447, 1100065275903, 1100602146815,
    1101675888639, 1103823372287, 1108118339583, 1116708274175, 1133888143359,
    1168247881727, 1236967358463, 1374406311935, 1649284218879, 2199040032767,
    2199056809983, 2199073587199, 2199107141631, 2199174250495, 2199308468223,
    2199576903679, 2200113774591, 2201187516415, 2203335000063, 2207629967359,
    2216219901951, 2233399771135, 2267759509503, 2336478986239, 2473917939711,
    2748795846655, 3298551660543, 4398063288319, 4398080065535, 4398096842751,
    4398130397183, 4398197506047, 4398331723775, 4398600159231, 4399137030143,
    4400210771967, 4402358255615, 4406653222911, 4415243157503, 4432423026687,
    4466782765055, 4535502241791, 4672941195263, 4947819102207, 5497574916095,
    6597086543871, 8796109799423]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 masks
part 3 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MasksPart3 : Array ℕ :=
  #[8796126576639, 8796143353855, 8796176908287, 8796244017151, 8796378234879,
    8796646670335, 8797183541247, 8798257283071, 8800404766719, 8804699734015,
    8813289668607, 8830469537791, 8864829276159, 8933548752895, 9070987706367,
    9345865613311, 9895621427199, 10995133054975, 13194156310527, 17592202821631,
    17592219598847, 17592236376063, 17592269930495, 17592337039359, 17592471257087,
    17592739692543, 17593276563455, 17594350305279, 17596497788927, 17600792756223,
    17609382690815, 17626562559999, 17660922298367, 17729641775103, 17867080728575,
    18141958635519, 18691714449407, 19791226077183, 21990249332735, 26388295843839,
    35184388866047, 35184405643263, 35184422420479, 35184455974911, 35184523083775,
    35184657301503, 35184925736959, 35185462607871, 35186536349695, 35188683833343,
    35192978800639, 35201568735231, 35218748604415, 35253108342783, 35321827819519,
    35459266772991, 35734144679935, 36283900493823, 37383412121599, 39582435377151,
    43980481888255, 52776574910463, 70368760954879, 70368777732095]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 masks
part 4 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MasksPart4 : Array ℕ :=
  #[70368794509311, 70368828063743, 70368895172607, 70369029390335, 70369297825791,
    70369834696703, 70370908438527, 70373055922175, 70377350889471, 70385940824063,
    70403120693247, 70437480431615, 70506199908351, 70643638861823, 70918516768767,
    71468272582655, 72567784210431, 74766807465983, 79164853977087, 87960946999295,
    105553133043711, 140737505132543, 140737521909759, 140737538686975, 140737572241407,
    140737639350271, 140737773567999, 140738042003455, 140738578874367, 140739652616191,
    140741800099839, 140746095067135, 140754685001727, 140771864870911, 140806224609279,
    140874944086015, 141012383039487, 141287260946431, 141837016760319, 142936528388095,
    145135551643647, 149533598154751, 158329691176959, 175921877221375, 211106249310207,
    281474993487871, 281475010265087, 281475027042303, 281475060596735, 281475127705599,
    281475261923327, 281475530358783, 281476067229695, 281477140971519, 281479288455167,
    281483583422463, 281492173357055, 281509353226239, 281543712964607, 281612432441343,
    281749871394815, 282024749301759, 282574505115647, 283674016743423]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 masks
part 5 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MasksPart5 : Array ℕ :=
  #[285873039998975, 290271086510079, 299067179532287, 316659365576703, 351843737665535,
    422212481843199, 81064793309446143, 81064793326223359, 81064793343000575,
    81064793376555007, 81064793443663871, 81064793577881599, 81064793846317055,
    81064794383187967, 81064795456929791, 81064797604413439, 81064801899380735,
    81064810489315327, 81064827669184511, 81064862028922879, 81064930748399615,
    81065068187353087, 81065343065260031, 81065892821073919, 81066992332701695,
    81069191355957247, 81073589402468351, 81082385495490559, 81099977681534975,
    81135162053623807, 81205530797801471, 81346268286156799, 162129586602115071,
    162129586618892287, 162129586635669503, 162129586669223935, 162129586736332799,
    162129586870550527, 162129587138985983, 162129587675856895, 162129588749598719,
    162129590897082367, 162129595192049663, 162129603781984255, 162129620961853439,
    162129655321591807, 162129724041068543, 162129861480022015, 162130136357928959,
    162130686113742847, 162131785625370623, 162133984648626175, 162138382695137279,
    162147178788159487, 162164770974203903, 162199955346292735, 162270324090470399,
    162411061578825727, 243194379894783999, 324259173187452927, 324259173204230143,
    324259173221007359, 324259173254561791, 324259173321670655]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 masks
part 6 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MasksPart6 : Array ℕ :=
  #[324259173455888383, 324259173724323839, 324259174261194751, 324259175334936575,
    324259177482420223, 324259181777387519, 324259190367322111, 324259207547191295,
    324259241906929663, 324259310626406399, 324259448065359871, 324259722943266815,
    324260272699080703, 324261372210708479, 324263571233964031, 324267969280475135,
    324276765373497343, 324294357559541759, 324329541931630591, 324399910675808255,
    324540648164163583, 405323966480121855, 486388759772790783, 577023702273622015,
    577023702290399231, 577023702307176447, 577023702340730879, 577023702407839743,
    577023702542057471, 577023702810492927, 577023703347363839, 577023704421105663,
    577023706568589311, 577023710863556607, 577023719453491199, 577023736633360383,
    577023770993098751, 577023839712575487, 577023977151528959, 577024252029435903,
    577024801785249791, 577025901296877567, 577028100320133119, 577032498366644223,
    577041294459666431, 577058886645710847, 577094071017799679, 577164439761977343,
    577305177250332671, 658088495566290943, 739153288858959871, 901282875444297727,
    1154047404530466815, 1154047404547244031, 1154047404564021247, 1154047404597575679,
    1154047404664684543, 1154047404798902271, 1154047405067337727, 1154047405604208639,
    1154047406677950463, 1154047408825434111, 1154047413120401407, 1154047421710335999]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 masks
part 7 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MasksPart7 : Array ℕ :=
  #[1154047438890205183, 1154047473249943551, 1154047541969420287, 1154047679408373759,
    1154047954286280703, 1154048504042094591, 1154049603553722367, 1154051802576977919,
    1154056200623489023, 1154064996716511231, 1154082588902555647, 1154117773274644479,
    1154188142018822143, 1154328879507177471, 1235112197823135743, 1316176991115804671,
    1478306577701142527, 1731071106787311615, 2310346608857841663, 2310346608874618879,
    2310346608891396095, 2310346608924950527, 2310346608992059391, 2310346609126277119,
    2310346609394712575, 2310346609931583487, 2310346611005325311, 2310346613152808959,
    2310346617447776255, 2310346626037710847, 2310346643217580031, 2310346677577318399,
    2310346746296795135, 2310346883735748607, 2310347158613655551, 2310347708369469439,
    2310348807881097215, 2310351006904352767, 2310355404950863871, 2310364201043886079,
    2310381793229930495, 2310416977602019327, 2310487346346196991, 2310628083834552319,
    2391411402150510591, 2472476195443179519, 2634605782028517375, 2887370311114686463,
    3464394013371531263, 4613937818257850367, 4613937818274627583, 4613937818291404799,
    4613937818324959231, 4613937818392068095, 4613937818526285823, 4613937818794721279,
    4613937819331592191, 4613937820405334015, 4613937822552817663, 4613937826847784959,
    4613937835437719551, 4613937852617588735, 4613937886977327103, 4613937955696803839]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 masks
part 8 genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31MasksPart8 : Array ℕ :=
  #[4613938093135757311, 4613938368013664255, 4613938917769478143, 4613940017281105919,
    4613942216304361471, 4613946614350872575, 4613955410443894783, 4613973002629939199,
    4614008187002028031, 4614078555746205695, 4614219293234561023, 4695002611550519295,
    4776067404843188223, 4938196991428526079, 5190961520514695167, 5767985222771539967,
    6924284427098914815]

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 masks
genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31Masks (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate25BundledGrouped1426Genus2Q31MasksPart0
    | 1 => candidate25BundledGrouped1426Genus2Q31MasksPart1
    | 2 => candidate25BundledGrouped1426Genus2Q31MasksPart2
    | 3 => candidate25BundledGrouped1426Genus2Q31MasksPart3
    | 4 => candidate25BundledGrouped1426Genus2Q31MasksPart4
    | 5 => candidate25BundledGrouped1426Genus2Q31MasksPart5
    | 6 => candidate25BundledGrouped1426Genus2Q31MasksPart6
    | 7 => candidate25BundledGrouped1426Genus2Q31MasksPart7
    | 8 => candidate25BundledGrouped1426Genus2Q31MasksPart8
    | _ => #[]
  part.getD (j % 64) 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 mask
genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31Mask (i : ℕ) :=
  candidate25BundledGrouped1426Genus2Q31Masks
    (((candidate25BundledGrouped1426Genus2Q31Words (i / 32)) >>> (10 * (i % 32))) % 1024)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 2 q 31 choice
genus certificate.
-/
def candidate25BundledGrouped1426Genus2Q31Choice : SplitPrimeChart 31 → ℕ
  | .inl (a, b) => candidate25BundledGrouped1426Genus2Q31Mask (31 * a.val + b.val)
  | .inr (.inl z) => candidate25BundledGrouped1426Genus2Q31Mask (961 + z.val)
  | .inr (.inr b) => candidate25BundledGrouped1426Genus2Q31Mask (if b then 992 else 993)

end Freely290
