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

/-! # Candidate 25 bundled grouped 1426 genus 1 class data

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 2 code
genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q2Code (j : ℕ) : ℕ :=
  (#[0, 0] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 2 mask
set 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q2MaskSet0 : List ℕ :=
  [38535216509317617846987133288447, 39221479836973332625483054710783,
    39818785907102457153190881656831]
/-- The residue classes or their indices for candidate 25 bundled grouped 1426 genus 1 q 2 set. -/
def candidate25BundledGrouped1426Genus1Q2Set (r : ℕ) : List ℕ :=
  match r with
  | 0 => candidate25BundledGrouped1426Genus1Q2MaskSet0
  | _ => []

/-- The residue classes or their indices for candidate 25 bundled grouped 1426 genus 1 q 2 classes.
-/
def candidate25BundledGrouped1426Genus1Q2Classes (r : ℕ) :=
  candidate25BundledGrouped1426Genus1Q2Set (candidate25BundledGrouped1426Genus1Q2Code r)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 2 words
genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q2Words (j : ℕ) : ℕ :=
  (#[4392] : Array ℕ).getD j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 2 masks
genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q2Masks (j : ℕ) : ℕ :=
  (#[38535216509317617846987133288447, 39221479836973332625483054710783,
          39818785907102457153190881656831] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 2 mask
genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q2Mask (i : ℕ) :=
  candidate25BundledGrouped1426Genus1Q2Masks
    (((candidate25BundledGrouped1426Genus1Q2Words (i / 32)) >>> (2 * (i % 32))) % 4)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 2 choice
genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q2Choice : SplitPrimeChart 2 → ℕ
  | .inl (a, b) => candidate25BundledGrouped1426Genus1Q2Mask (2 * a.val + b.val)
  | .inr (.inl z) => candidate25BundledGrouped1426Genus1Q2Mask (4 + z.val)
  | .inr (.inr b) => candidate25BundledGrouped1426Genus1Q2Mask (if b then 6 else 7)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 code
genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23Code (j : ℕ) : ℕ :=
  (#[0, 1, 1, 1, 1, 2, 1, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 2, 1, 2, 2, 2, 2] : Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 mask
set 0 part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MaskSet0Part0 : Array ℕ :=
  #[0x7fffffffc0000001, 0x7fffffffc0000002, 0x7fffffffc0000004, 0x7fffffffc0000008,
    0x7fffffffc0000010, 0x7fffffffc0000020, 0x7fffffffc0000040, 0x7fffffffc0000080,
    0x7fffffffc0000100, 0x7fffffffc0000200, 0x7fffffffc0000400, 0x7fffffffc0000800,
    0x7fffffffc0001000, 0x7fffffffc0002000, 0x7fffffffc0004000, 0x7fffffffc0008000,
    0x7fffffffc0010000, 0x7fffffffc0020000, 0x9020414087fffffffc0840000,
    0x10840822107fffffffc0180000, 0x22084080417fffffffc6000000,
    0x4410210080ffffffffc9000000, 0x80408208247fffffffd0200000,
    0x100211041027fffffffe0400000]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 mask
set 0 chunks genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MaskSet0Chunks : Array (Array ℕ) :=
  #[candidate25BundledGrouped1426Genus1Q23MaskSet0Part0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 mask
set 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MaskSet0 : List ℕ :=
  groupedMaskChunkList candidate25BundledGrouped1426Genus1Q23MaskSet0Chunks

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 mask
set 1 part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MaskSet1Part0 : Array ℕ :=
  #[0x0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 mask
set 1 chunks genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MaskSet1Chunks : Array (Array ℕ) :=
  #[candidate25BundledGrouped1426Genus1Q23MaskSet1Part0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 mask
set 1 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MaskSet1 : List ℕ :=
  groupedMaskChunkList candidate25BundledGrouped1426Genus1Q23MaskSet1Chunks

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 mask
set 2 part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MaskSet2Part0 : Array ℕ :=
  #[0x7fffffffc0000003, 0x7fffffffc0000005, 0x7fffffffc0000006, 0x7fffffffc0000009,
    0x7fffffffc000000a, 0x7fffffffc000000c, 0x7fffffffc0000011, 0x7fffffffc0000012,
    0x7fffffffc0000014, 0x7fffffffc0000018, 0x7fffffffc0000021, 0x7fffffffc0000022,
    0x7fffffffc0000024, 0x7fffffffc0000028, 0x7fffffffc0000030, 0x7fffffffc0000041,
    0x7fffffffc0000042, 0x7fffffffc0000044, 0x7fffffffc0000048, 0x7fffffffc0000050,
    0x7fffffffc0000060, 0x7fffffffc0000081, 0x7fffffffc0000082, 0x7fffffffc0000084,
    0x7fffffffc0000088, 0x7fffffffc0000090, 0x7fffffffc00000a0, 0x7fffffffc00000c0,
    0x7fffffffc0000101, 0x7fffffffc0000102, 0x7fffffffc0000104, 0x7fffffffc0000108]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 mask
set 2 part 1 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MaskSet2Part1 : Array ℕ :=
  #[0x7fffffffc0000110, 0x7fffffffc0000120, 0x7fffffffc0000140, 0x7fffffffc0000180,
    0x7fffffffc0000201, 0x7fffffffc0000202, 0x7fffffffc0000204, 0x7fffffffc0000208,
    0x7fffffffc0000210, 0x7fffffffc0000220, 0x7fffffffc0000240, 0x7fffffffc0000280,
    0x7fffffffc0000300, 0x7fffffffc0000401, 0x7fffffffc0000402, 0x7fffffffc0000404,
    0x7fffffffc0000408, 0x7fffffffc0000410, 0x7fffffffc0000420, 0x7fffffffc0000440,
    0x7fffffffc0000480, 0x7fffffffc0000500, 0x7fffffffc0000600, 0x7fffffffc0000801,
    0x7fffffffc0000802, 0x7fffffffc0000804, 0x7fffffffc0000808, 0x7fffffffc0000810,
    0x7fffffffc0000820, 0x7fffffffc0000840, 0x7fffffffc0000880, 0x7fffffffc0000900]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 mask
set 2 part 2 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MaskSet2Part2 : Array ℕ :=
  #[0x7fffffffc0000a00, 0x7fffffffc0000c00, 0x7fffffffc0001001, 0x7fffffffc0001002,
    0x7fffffffc0001004, 0x7fffffffc0001008, 0x7fffffffc0001010, 0x7fffffffc0001020,
    0x7fffffffc0001040, 0x7fffffffc0001080, 0x7fffffffc0001100, 0x7fffffffc0001200,
    0x7fffffffc0001400, 0x7fffffffc0001800, 0x7fffffffc0002001, 0x7fffffffc0002002,
    0x7fffffffc0002004, 0x7fffffffc0002008, 0x7fffffffc0002010, 0x7fffffffc0002020,
    0x7fffffffc0002040, 0x7fffffffc0002080, 0x7fffffffc0002100, 0x7fffffffc0002200,
    0x7fffffffc0002400, 0x7fffffffc0002800, 0x7fffffffc0003000, 0x7fffffffc0004001,
    0x7fffffffc0004002, 0x7fffffffc0004004, 0x7fffffffc0004008, 0x7fffffffc0004010]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 mask
set 2 part 3 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MaskSet2Part3 : Array ℕ :=
  #[0x7fffffffc0004020, 0x7fffffffc0004040, 0x7fffffffc0004080, 0x7fffffffc0004100,
    0x7fffffffc0004200, 0x7fffffffc0004400, 0x7fffffffc0004800, 0x7fffffffc0005000,
    0x7fffffffc0006000, 0x7fffffffc0008001, 0x7fffffffc0008002, 0x7fffffffc0008004,
    0x7fffffffc0008008, 0x7fffffffc0008010, 0x7fffffffc0008020, 0x7fffffffc0008040,
    0x7fffffffc0008080, 0x7fffffffc0008100, 0x7fffffffc0008200, 0x7fffffffc0008400,
    0x7fffffffc0008800, 0x7fffffffc0009000, 0x7fffffffc000a000, 0x7fffffffc000c000,
    0x7fffffffc0010001, 0x7fffffffc0010002, 0x7fffffffc0010004, 0x7fffffffc0010008,
    0x7fffffffc0010010, 0x7fffffffc0010020, 0x7fffffffc0010040, 0x7fffffffc0010080]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 mask
set 2 part 4 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MaskSet2Part4 : Array ℕ :=
  #[0x7fffffffc0010100, 0x7fffffffc0010200, 0x7fffffffc0010400, 0x7fffffffc0010800,
    0x7fffffffc0011000, 0x7fffffffc0012000, 0x7fffffffc0014000, 0x7fffffffc0018000,
    0x7fffffffc0020001, 0x7fffffffc0020002, 0x7fffffffc0020004, 0x7fffffffc0020008,
    0x7fffffffc0020010, 0x7fffffffc0020020, 0x7fffffffc0020040, 0x7fffffffc0020080,
    0x7fffffffc0020100, 0x7fffffffc0020200, 0x7fffffffc0020400, 0x7fffffffc0020800,
    0x7fffffffc0021000, 0x7fffffffc0022000, 0x7fffffffc0024000, 0x7fffffffc0028000,
    0x7fffffffc0030000, 0x9020414087fffffffc0840001, 0x9020414087fffffffc0840002,
    0x9020414087fffffffc0840004, 0x9020414087fffffffc0840008, 0x9020414087fffffffc0840010,
    0x9020414087fffffffc0840020, 0x9020414087fffffffc0840040]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 mask
set 2 part 5 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MaskSet2Part5 : Array ℕ :=
  #[0x9020414087fffffffc0840080, 0x9020414087fffffffc0840100, 0x9020414087fffffffc0840200,
    0x9020414087fffffffc0840400, 0x9020414087fffffffc0840800, 0x9020414087fffffffc0841000,
    0x9020414087fffffffc0842000, 0x9020414087fffffffc0844000, 0x9020414087fffffffc0848000,
    0x9020414087fffffffc0850000, 0x9020414087fffffffc0860000,
    0x10840822107fffffffc0180001, 0x10840822107fffffffc0180002,
    0x10840822107fffffffc0180004, 0x10840822107fffffffc0180008,
    0x10840822107fffffffc0180010, 0x10840822107fffffffc0180020,
    0x10840822107fffffffc0180040, 0x10840822107fffffffc0180080,
    0x10840822107fffffffc0180100, 0x10840822107fffffffc0180200,
    0x10840822107fffffffc0180400, 0x10840822107fffffffc0180800,
    0x10840822107fffffffc0181000, 0x10840822107fffffffc0182000,
    0x10840822107fffffffc0184000, 0x10840822107fffffffc0188000,
    0x10840822107fffffffc0190000, 0x10840822107fffffffc01a0000,
    0x22084080417fffffffc6000001, 0x22084080417fffffffc6000002,
    0x22084080417fffffffc6000004]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 mask
set 2 part 6 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MaskSet2Part6 : Array ℕ :=
  #[0x22084080417fffffffc6000008, 0x22084080417fffffffc6000010,
    0x22084080417fffffffc6000020, 0x22084080417fffffffc6000040,
    0x22084080417fffffffc6000080, 0x22084080417fffffffc6000100,
    0x22084080417fffffffc6000200, 0x22084080417fffffffc6000400,
    0x22084080417fffffffc6000800, 0x22084080417fffffffc6001000,
    0x22084080417fffffffc6002000, 0x22084080417fffffffc6004000,
    0x22084080417fffffffc6008000, 0x22084080417fffffffc6010000,
    0x22084080417fffffffc6020000, 0x4410210080ffffffffc9000001,
    0x4410210080ffffffffc9000002, 0x4410210080ffffffffc9000004,
    0x4410210080ffffffffc9000008, 0x4410210080ffffffffc9000010,
    0x4410210080ffffffffc9000020, 0x4410210080ffffffffc9000040,
    0x4410210080ffffffffc9000080, 0x4410210080ffffffffc9000100,
    0x4410210080ffffffffc9000200, 0x4410210080ffffffffc9000400,
    0x4410210080ffffffffc9000800, 0x4410210080ffffffffc9001000,
    0x4410210080ffffffffc9002000, 0x4410210080ffffffffc9004000,
    0x4410210080ffffffffc9008000, 0x4410210080ffffffffc9010000]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 mask
set 2 part 7 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MaskSet2Part7 : Array ℕ :=
  #[0x4410210080ffffffffc9020000, 0x80408208247fffffffd0200001,
    0x80408208247fffffffd0200002, 0x80408208247fffffffd0200004,
    0x80408208247fffffffd0200008, 0x80408208247fffffffd0200010,
    0x80408208247fffffffd0200020, 0x80408208247fffffffd0200040,
    0x80408208247fffffffd0200080, 0x80408208247fffffffd0200100,
    0x80408208247fffffffd0200200, 0x80408208247fffffffd0200400,
    0x80408208247fffffffd0200800, 0x80408208247fffffffd0201000,
    0x80408208247fffffffd0202000, 0x80408208247fffffffd0204000,
    0x80408208247fffffffd0208000, 0x80408208247fffffffd0210000,
    0x80408208247fffffffd0220000, 0x100211041027fffffffe0400001,
    0x100211041027fffffffe0400002, 0x100211041027fffffffe0400004,
    0x100211041027fffffffe0400008, 0x100211041027fffffffe0400010,
    0x100211041027fffffffe0400020, 0x100211041027fffffffe0400040,
    0x100211041027fffffffe0400080, 0x100211041027fffffffe0400100,
    0x100211041027fffffffe0400200, 0x100211041027fffffffe0400400,
    0x100211041027fffffffe0400800, 0x100211041027fffffffe0401000]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 mask
set 2 part 8 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MaskSet2Part8 : Array ℕ :=
  #[0x100211041027fffffffe0402000, 0x100211041027fffffffe0404000,
    0x100211041027fffffffe0408000, 0x100211041027fffffffe0410000,
    0x100211041027fffffffe0420000, 0x19860c36187fffffffc09c0000,
    0x2b0a4494497fffffffc6840000, 0x328c48a2517fffffffc6180000,
    0x4d12251488ffffffffc9840000, 0x5494292290ffffffffc9180000,
    0x66186180c1ffffffffcf000000, 0x8942861c2c7fffffffd0a40000,
    0x90c48a2a347fffffffd0380000, 0xa248c288657fffffffd6200000,
    0xc450a308a4ffffffffd9200000, 0x1092314550a7fffffffe0c40000,
    0x110a51863127fffffffe0580000, 0x1222950c1437fffffffe6400000,
    0x14431314182ffffffffe9400000, 0x180619249267ffffffff0600000]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 mask
set 2 chunks genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MaskSet2Chunks : Array (Array ℕ) :=
  #[candidate25BundledGrouped1426Genus1Q23MaskSet2Part0,
    candidate25BundledGrouped1426Genus1Q23MaskSet2Part1,
    candidate25BundledGrouped1426Genus1Q23MaskSet2Part2,
    candidate25BundledGrouped1426Genus1Q23MaskSet2Part3,
    candidate25BundledGrouped1426Genus1Q23MaskSet2Part4,
    candidate25BundledGrouped1426Genus1Q23MaskSet2Part5,
    candidate25BundledGrouped1426Genus1Q23MaskSet2Part6,
    candidate25BundledGrouped1426Genus1Q23MaskSet2Part7,
    candidate25BundledGrouped1426Genus1Q23MaskSet2Part8]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 mask
set 2 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MaskSet2 : List ℕ :=
  groupedMaskChunkList candidate25BundledGrouped1426Genus1Q23MaskSet2Chunks

/-- The residue classes or their indices for candidate 25 bundled grouped 1426 genus 1 q 23 chunk
set.
-/
def candidate25BundledGrouped1426Genus1Q23ChunkSet : ℕ → Array (Array ℕ)
  | 0 => candidate25BundledGrouped1426Genus1Q23MaskSet0Chunks
  | 1 => candidate25BundledGrouped1426Genus1Q23MaskSet1Chunks
  | 2 => candidate25BundledGrouped1426Genus1Q23MaskSet2Chunks
  | _ => #[]

/-- The residue classes or their indices for candidate 25 bundled grouped 1426 genus 1 q 23 set.
-/
def candidate25BundledGrouped1426Genus1Q23Set (r : ℕ) : List ℕ :=
  groupedMaskChunkList (candidate25BundledGrouped1426Genus1Q23ChunkSet r)

/-- The residue classes or their indices for candidate 25 bundled grouped 1426 genus 1 q 23 classes.
-/
def candidate25BundledGrouped1426Genus1Q23Classes (r : ℕ) :=
  candidate25BundledGrouped1426Genus1Q23Set (candidate25BundledGrouped1426Genus1Q23Code r)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 words
genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23Words (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x4b0ac008,
            0x30000226ec001c400c70a001fe00000340000002e1f31834b8c0000000dc0000],
          freelyPackedNat%[0x3bc000,
            0x0001300106290c24c6e001f8000000174000002c7000000019176000011400c4],
          freelyPackedNat%[0x889ec00f,
            0x0589b4000096370000000128003266001ec004787c007a0000000007380000b2],
          freelyPackedNat%[0x2a44800d,
            0x4002cc0070490000087003200000000002a6000135c400278640000004591200],
          freelyPackedNat%[0x1d2000,
            0x00012400002b8055e0032801da00950591a000033c0c07000003b1f003d00000],
          freelyPackedNat%[0x12,
            0x41b171a0007c0000000001a22ead2c0019c00000004200000020800473686200],
          freelyPackedNat%[0x7046800b,
            0xf00000bc0000001e4000004000285e80100d85a91000002aba01301000000000],
          freelyPackedNat%[0x980000a,
            0xb7d29954a853a8942a04eb95529f5226938a3882fa4ed14da78001e871d83400],
          freelyPackedNat%[0x338f07e3,
            0x81c901e6de65480743d00254000043000000094c506a2d00001cc000003c0678],
          freelyPackedNat%[0x7aa5c660,
            0x05e30c011500000d600000020a000001000236f93a12942d1d50841210ec7cb7],
          freelyPackedNat%[0x1d60,
            0x023ad838002cac1b68b00000f8fe063b8000000000000000334586a908000027],
          freelyPackedNat%[0x1040,
            0x26c800e40081001a42e2400001228580000000026180d5408024600000005400],
          freelyPackedNat%[0x41c220,
            0xb000004ac60043c00003ecac00ae00374005f25800007700000006374800008c],
          freelyPackedNat%[0x928021a0,
            0x023098005100000011d000000000051bc00905d000f2340000000c121801fa50],
          freelyPackedNat%[0x358010,
            0x8000000091003c4fe1765984005300000006c6b98800007e2d000000024c001b],
          260532200783965222836925413672263786364939262772172529189631521212485511303168,
          freelyPackedNat%[0x1851,
            0xb000021800000a5582f0016c0066004781c007500000080000000e48531510b9],
          3198453285683317893497079] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 masks
part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MasksPart0 : Array ℕ :=
  #[0, 9223372035781033985, 9223372035781033986, 9223372035781033987, 9223372035781033988,
    9223372035781033989, 9223372035781033990, 9223372035781033992, 9223372035781033993,
    9223372035781033994, 9223372035781033996, 9223372035781034000, 9223372035781034001,
    9223372035781034002, 9223372035781034004, 9223372035781034008, 9223372035781034016,
    9223372035781034017, 9223372035781034018, 9223372035781034020, 9223372035781034024,
    9223372035781034032, 9223372035781034048, 9223372035781034049, 9223372035781034050,
    9223372035781034052, 9223372035781034056, 9223372035781034064, 9223372035781034080,
    9223372035781034112, 9223372035781034113, 9223372035781034114, 9223372035781034116,
    9223372035781034120, 9223372035781034128, 9223372035781034144, 9223372035781034176,
    9223372035781034240, 9223372035781034241, 9223372035781034242, 9223372035781034244,
    9223372035781034248, 9223372035781034256, 9223372035781034272, 9223372035781034304,
    9223372035781034368, 9223372035781034496, 9223372035781034497, 9223372035781034498,
    9223372035781034500, 9223372035781034504, 9223372035781034512, 9223372035781034528,
    9223372035781034560, 9223372035781034624, 9223372035781034752, 9223372035781035008,
    9223372035781035009, 9223372035781035010, 9223372035781035012, 9223372035781035016,
    9223372035781035024, 9223372035781035040, 9223372035781035072]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 masks
part 1 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MasksPart1 : Array ℕ :=
  #[9223372035781035136, 9223372035781035264, 9223372035781035520, 9223372035781036032,
    9223372035781036033, 9223372035781036034, 9223372035781036036, 9223372035781036040,
    9223372035781036048, 9223372035781036064, 9223372035781036096, 9223372035781036160,
    9223372035781036288, 9223372035781036544, 9223372035781037056, 9223372035781038080,
    9223372035781038081, 9223372035781038082, 9223372035781038084, 9223372035781038088,
    9223372035781038096, 9223372035781038112, 9223372035781038144, 9223372035781038208,
    9223372035781038336, 9223372035781038592, 9223372035781039104, 9223372035781040128,
    9223372035781042176, 9223372035781042177, 9223372035781042178, 9223372035781042180,
    9223372035781042184, 9223372035781042192, 9223372035781042208, 9223372035781042240,
    9223372035781042304, 9223372035781042432, 9223372035781042688, 9223372035781043200,
    9223372035781044224, 9223372035781046272, 9223372035781050368, 9223372035781050369,
    9223372035781050370, 9223372035781050372, 9223372035781050376, 9223372035781050384,
    9223372035781050400, 9223372035781050432, 9223372035781050496, 9223372035781050624,
    9223372035781050880, 9223372035781051392, 9223372035781052416, 9223372035781054464,
    9223372035781058560, 9223372035781066752, 9223372035781066753, 9223372035781066754,
    9223372035781066756, 9223372035781066760, 9223372035781066768, 9223372035781066784]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 masks
part 2 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MasksPart2 : Array ℕ :=
  #[9223372035781066816, 9223372035781066880, 9223372035781067008, 9223372035781067264,
    9223372035781067776, 9223372035781068800, 9223372035781070848, 9223372035781074944,
    9223372035781083136, 9223372035781099520, 9223372035781099521, 9223372035781099522,
    9223372035781099524, 9223372035781099528, 9223372035781099536, 9223372035781099552,
    9223372035781099584, 9223372035781099648, 9223372035781099776, 9223372035781100032,
    9223372035781100544, 9223372035781101568, 9223372035781103616, 9223372035781107712,
    9223372035781115904, 9223372035781132288, 9223372035781165056, 9223372035781165057,
    9223372035781165058, 9223372035781165060, 9223372035781165064, 9223372035781165072,
    9223372035781165088, 9223372035781165120, 9223372035781165184, 9223372035781165312,
    9223372035781165568, 9223372035781166080, 9223372035781167104, 9223372035781169152,
    9223372035781173248, 9223372035781181440, 9223372035781197824, 9223372035781230592,
    713677362955427169014414311424, 713677362955427169014414311425,
    713677362955427169014414311426, 713677362955427169014414311428,
    713677362955427169014414311432, 713677362955427169014414311440,
    713677362955427169014414311456, 713677362955427169014414311488,
    713677362955427169014414311552, 713677362955427169014414311680,
    713677362955427169014414311936, 713677362955427169014414312448,
    713677362955427169014414313472, 713677362955427169014414315520,
    713677362955427169014414319616, 713677362955427169014414327808,
    713677362955427169014414344192, 713677362955427169014414376960,
    713677362955427169014414442496, 1308512453796035562384844652544]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 masks
part 3 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MasksPart3 : Array ℕ :=
  #[1308512453796035562384844652545, 1308512453796035562384844652546,
    1308512453796035562384844652548, 1308512453796035562384844652552,
    1308512453796035562384844652560, 1308512453796035562384844652576,
    1308512453796035562384844652608, 1308512453796035562384844652672,
    1308512453796035562384844652800, 1308512453796035562384844653056,
    1308512453796035562384844653568, 1308512453796035562384844654592,
    1308512453796035562384844656640, 1308512453796035562384844660736,
    1308512453796035562384844668928, 1308512453796035562384844685312,
    1308512453796035562384844718080, 1308512453796035562384844783616,
    2022189816742239359363477929984, 2696311382487185119139063660544,
    2696311382487185119139063660545, 2696311382487185119139063660546,
    2696311382487185119139063660548, 2696311382487185119139063660552,
    2696311382487185119139063660560, 2696311382487185119139063660576,
    2696311382487185119139063660608, 2696311382487185119139063660672,
    2696311382487185119139063660800, 2696311382487185119139063661056,
    2696311382487185119139063661568, 2696311382487185119139063662592,
    2696311382487185119139063664640, 2696311382487185119139063668736,
    2696311382487185119139063676928, 2696311382487185119139063693312,
    2696311382487185119139063726080, 2696311382487185119139063791616,
    3409988745433388916117696937984, 4004823836273997309488127279104,
    5392506708058793745730959835136, 5392506708058793745730959835137,
    5392506708058793745730959835138, 5392506708058793745730959835140,
    5392506708058793745730959835144, 5392506708058793745730959835152,
    5392506708058793745730959835168, 5392506708058793745730959835200,
    5392506708058793745730959835264, 5392506708058793745730959835392,
    5392506708058793745730959835648, 5392506708058793745730959836160,
    5392506708058793745730959837184, 5392506708058793745730959839232,
    5392506708058793745730959843328, 5392506708058793745730959851520,
    5392506708058793745730959867904, 5392506708058793745730959900672,
    5392506708058793745730959966208, 6106184071004997542709593112576,
    6701019161845605936080023453696, 8088818090536755492834242461696,
    10161169041263189219811480567808, 10161169041263189219811480567809]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 masks
part 4 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23MasksPart4 : Array ℕ :=
  #[10161169041263189219811480567810, 10161169041263189219811480567812,
    10161169041263189219811480567816, 10161169041263189219811480567824,
    10161169041263189219811480567840, 10161169041263189219811480567872,
    10161169041263189219811480567936, 10161169041263189219811480568064,
    10161169041263189219811480568320, 10161169041263189219811480568832,
    10161169041263189219811480569856, 10161169041263189219811480571904,
    10161169041263189219811480576000, 10161169041263189219811480584192,
    10161169041263189219811480600576, 10161169041263189219811480633344,
    10161169041263189219811480698880, 10874846404209393016790113845248,
    11469681495050001410160544186368, 12857480423741150966914763194368,
    15553675749312759593506659368960, 20292642258788826891992644452352,
    20292642258788826891992644452353, 20292642258788826891992644452354,
    20292642258788826891992644452356, 20292642258788826891992644452360,
    20292642258788826891992644452368, 20292642258788826891992644452384,
    20292642258788826891992644452416, 20292642258788826891992644452480,
    20292642258788826891992644452608, 20292642258788826891992644452864,
    20292642258788826891992644453376, 20292642258788826891992644454400,
    20292642258788826891992644456448, 20292642258788826891992644460544,
    20292642258788826891992644468736, 20292642258788826891992644485120,
    20292642258788826891992644517888, 20292642258788826891992644583424,
    21006319621735030688971277729792, 21601154712575639082341708070912,
    22988953641266788639095927078912, 25685148966838397265687823253504,
    30453811300042792739768343986176]

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 masks
genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23Masks (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate25BundledGrouped1426Genus1Q23MasksPart0
    | 1 => candidate25BundledGrouped1426Genus1Q23MasksPart1
    | 2 => candidate25BundledGrouped1426Genus1Q23MasksPart2
    | 3 => candidate25BundledGrouped1426Genus1Q23MasksPart3
    | 4 => candidate25BundledGrouped1426Genus1Q23MasksPart4
    | _ => #[]
  part.getD (j % 64) 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 mask
genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23Mask (i : ℕ) :=
  candidate25BundledGrouped1426Genus1Q23Masks
    (((candidate25BundledGrouped1426Genus1Q23Words (i / 32)) >>> (9 * (i % 32))) % 512)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 23 choice
genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q23Choice : SplitPrimeChart 23 → ℕ
  | .inl (a, b) => candidate25BundledGrouped1426Genus1Q23Mask (23 * a.val + b.val)
  | .inr (.inl z) => candidate25BundledGrouped1426Genus1Q23Mask (529 + z.val)
  | .inr (.inr b) => candidate25BundledGrouped1426Genus1Q23Mask (if b then 552 else 553)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 code
genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31Code (j : ℕ) : ℕ :=
  (#[0, 1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 2, 2, 2, 1, 2, 1, 2, 1, 1, 1, 2, 2, 2, 2, 1, 2, 2,
          1, 2, 2] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 0 part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet0Part0 : Array ℕ :=
  #[0x7fffffff, 0xbfffffff, 0x13fffffff, 0x23fffffff, 0x43fffffff, 0x83fffffff,
    0x103fffffff, 0x203fffffff, 0x403fffffff, 0x803fffffff, 0x1003fffffff, 0x2003fffffff,
    0x4003fffffff, 0x8003fffffff, 0x10003fffffff, 0x20003fffffff, 0x40003fffffff,
    0x80003fffffff, 0x100003fffffff, 0x200003fffffff, 0x400003fffffff,
    0x100800400800003fffffff, 0x804000201000003fffffff, 0x8000400108000003fffffff,
    0x10000200030000003fffffff, 0x800000040082000003fffffff, 0x1000000080044000003fffffff,
    0xc2010003000000003fffffff, 0x124008004800000003fffffff, 0x601023000000000003fffffff,
    0xc000480108000000003fffffff, 0x12000240030000000003fffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 0 chunks genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet0Chunks : Array (Array ℕ) :=
  #[candidate25BundledGrouped1426Genus1Q31MaskSet0Part0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet0 : List ℕ :=
  groupedMaskChunkList candidate25BundledGrouped1426Genus1Q31MaskSet0Chunks

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 1 part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet1Part0 : Array ℕ :=
  #[0xffffffff, 0x17fffffff, 0x1bfffffff, 0x27fffffff, 0x2bfffffff, 0x33fffffff,
    0x47fffffff, 0x4bfffffff, 0x53fffffff, 0x63fffffff, 0x87fffffff, 0x8bfffffff,
    0x93fffffff, 0xa3fffffff, 0xc3fffffff, 0x107fffffff, 0x10bfffffff, 0x113fffffff,
    0x123fffffff, 0x143fffffff, 0x183fffffff, 0x207fffffff, 0x20bfffffff, 0x213fffffff,
    0x223fffffff, 0x243fffffff, 0x283fffffff, 0x303fffffff, 0x407fffffff, 0x40bfffffff,
    0x413fffffff, 0x423fffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 1 part 1 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet1Part1 : Array ℕ :=
  #[0x443fffffff, 0x483fffffff, 0x503fffffff, 0x603fffffff, 0x807fffffff, 0x80bfffffff,
    0x813fffffff, 0x823fffffff, 0x843fffffff, 0x883fffffff, 0x903fffffff, 0xa03fffffff,
    0xc03fffffff, 0x1007fffffff, 0x100bfffffff, 0x1013fffffff, 0x1023fffffff,
    0x1043fffffff, 0x1083fffffff, 0x1103fffffff, 0x1203fffffff, 0x1403fffffff,
    0x1803fffffff, 0x2007fffffff, 0x200bfffffff, 0x2013fffffff, 0x2023fffffff,
    0x2043fffffff, 0x2083fffffff, 0x2103fffffff, 0x2203fffffff, 0x2403fffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 1 part 2 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet1Part2 : Array ℕ :=
  #[0x2803fffffff, 0x3003fffffff, 0x4007fffffff, 0x400bfffffff, 0x4013fffffff,
    0x4023fffffff, 0x4043fffffff, 0x4083fffffff, 0x4103fffffff, 0x4203fffffff,
    0x4403fffffff, 0x4803fffffff, 0x5003fffffff, 0x6003fffffff, 0x8007fffffff,
    0x800bfffffff, 0x8013fffffff, 0x8023fffffff, 0x8043fffffff, 0x8083fffffff,
    0x8103fffffff, 0x8203fffffff, 0x8403fffffff, 0x8803fffffff, 0x9003fffffff,
    0xa003fffffff, 0xc003fffffff, 0x10007fffffff, 0x1000bfffffff, 0x10013fffffff,
    0x10023fffffff, 0x10043fffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 1 part 3 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet1Part3 : Array ℕ :=
  #[0x10083fffffff, 0x10103fffffff, 0x10203fffffff, 0x10403fffffff, 0x10803fffffff,
    0x11003fffffff, 0x12003fffffff, 0x14003fffffff, 0x18003fffffff, 0x20007fffffff,
    0x2000bfffffff, 0x20013fffffff, 0x20023fffffff, 0x20043fffffff, 0x20083fffffff,
    0x20103fffffff, 0x20203fffffff, 0x20403fffffff, 0x20803fffffff, 0x21003fffffff,
    0x22003fffffff, 0x24003fffffff, 0x28003fffffff, 0x30003fffffff, 0x40007fffffff,
    0x4000bfffffff, 0x40013fffffff, 0x40023fffffff, 0x40043fffffff, 0x40083fffffff,
    0x40103fffffff, 0x40203fffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 1 part 4 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet1Part4 : Array ℕ :=
  #[0x40403fffffff, 0x40803fffffff, 0x41003fffffff, 0x42003fffffff, 0x44003fffffff,
    0x48003fffffff, 0x50003fffffff, 0x60003fffffff, 0x80007fffffff, 0x8000bfffffff,
    0x80013fffffff, 0x80023fffffff, 0x80043fffffff, 0x80083fffffff, 0x80103fffffff,
    0x80203fffffff, 0x80403fffffff, 0x80803fffffff, 0x81003fffffff, 0x82003fffffff,
    0x84003fffffff, 0x88003fffffff, 0x90003fffffff, 0xa0003fffffff, 0xc0003fffffff,
    0x100007fffffff, 0x10000bfffffff, 0x100013fffffff, 0x100023fffffff, 0x100043fffffff,
    0x100083fffffff, 0x100103fffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 1 part 5 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet1Part5 : Array ℕ :=
  #[0x100203fffffff, 0x100403fffffff, 0x100803fffffff, 0x101003fffffff, 0x102003fffffff,
    0x104003fffffff, 0x108003fffffff, 0x110003fffffff, 0x120003fffffff, 0x140003fffffff,
    0x180003fffffff, 0x200007fffffff, 0x20000bfffffff, 0x200013fffffff, 0x200023fffffff,
    0x200043fffffff, 0x200083fffffff, 0x200103fffffff, 0x200203fffffff, 0x200403fffffff,
    0x200803fffffff, 0x201003fffffff, 0x202003fffffff, 0x204003fffffff, 0x208003fffffff,
    0x210003fffffff, 0x220003fffffff, 0x240003fffffff, 0x280003fffffff, 0x300003fffffff,
    0x400007fffffff, 0x40000bfffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 1 part 6 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet1Part6 : Array ℕ :=
  #[0x400013fffffff, 0x400023fffffff, 0x400043fffffff, 0x400083fffffff, 0x400103fffffff,
    0x400203fffffff, 0x400403fffffff, 0x400803fffffff, 0x401003fffffff, 0x402003fffffff,
    0x404003fffffff, 0x408003fffffff, 0x410003fffffff, 0x420003fffffff, 0x440003fffffff,
    0x480003fffffff, 0x500003fffffff, 0x600003fffffff, 0x100800400800007fffffff,
    0x10080040080000bfffffff, 0x100800400800013fffffff, 0x100800400800023fffffff,
    0x100800400800043fffffff, 0x100800400800083fffffff, 0x100800400800103fffffff,
    0x100800400800203fffffff, 0x100800400800403fffffff, 0x100800400800803fffffff,
    0x100800400801003fffffff, 0x100800400802003fffffff, 0x100800400804003fffffff,
    0x100800400808003fffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 1 part 7 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet1Part7 : Array ℕ :=
  #[0x100800400810003fffffff, 0x100800400820003fffffff, 0x100800400840003fffffff,
    0x100800400880003fffffff, 0x100800400900003fffffff, 0x100800400a00003fffffff,
    0x100800400c00003fffffff, 0x804000201000007fffffff, 0x80400020100000bfffffff,
    0x804000201000013fffffff, 0x804000201000023fffffff, 0x804000201000043fffffff,
    0x804000201000083fffffff, 0x804000201000103fffffff, 0x804000201000203fffffff,
    0x804000201000403fffffff, 0x804000201000803fffffff, 0x804000201001003fffffff,
    0x804000201002003fffffff, 0x804000201004003fffffff, 0x804000201008003fffffff,
    0x804000201010003fffffff, 0x804000201020003fffffff, 0x804000201040003fffffff,
    0x804000201080003fffffff, 0x804000201100003fffffff, 0x804000201200003fffffff,
    0x804000201400003fffffff, 0x8000400108000007fffffff, 0x800040010800000bfffffff,
    0x8000400108000013fffffff, 0x8000400108000023fffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 1 part 8 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet1Part8 : Array ℕ :=
  #[0x8000400108000043fffffff, 0x8000400108000083fffffff, 0x8000400108000103fffffff,
    0x8000400108000203fffffff, 0x8000400108000403fffffff, 0x8000400108000803fffffff,
    0x8000400108001003fffffff, 0x8000400108002003fffffff, 0x8000400108004003fffffff,
    0x8000400108008003fffffff, 0x8000400108010003fffffff, 0x8000400108020003fffffff,
    0x8000400108040003fffffff, 0x8000400108080003fffffff, 0x8000400108100003fffffff,
    0x8000400108200003fffffff, 0x8000400108400003fffffff, 0x10000200030000007fffffff,
    0x1000020003000000bfffffff, 0x10000200030000013fffffff, 0x10000200030000023fffffff,
    0x10000200030000043fffffff, 0x10000200030000083fffffff, 0x10000200030000103fffffff,
    0x10000200030000203fffffff, 0x10000200030000403fffffff, 0x10000200030000803fffffff,
    0x10000200030001003fffffff, 0x10000200030002003fffffff, 0x10000200030004003fffffff,
    0x10000200030008003fffffff, 0x10000200030010003fffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 1 part 9 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet1Part9 : Array ℕ :=
  #[0x10000200030020003fffffff, 0x10000200030040003fffffff, 0x10000200030080003fffffff,
    0x10000200030100003fffffff, 0x10000200030200003fffffff, 0x10000200030400003fffffff,
    0x800000040082000007fffffff, 0x80000004008200000bfffffff, 0x800000040082000013fffffff,
    0x800000040082000023fffffff, 0x800000040082000043fffffff, 0x800000040082000083fffffff,
    0x800000040082000103fffffff, 0x800000040082000203fffffff, 0x800000040082000403fffffff,
    0x800000040082000803fffffff, 0x800000040082001003fffffff, 0x800000040082002003fffffff,
    0x800000040082004003fffffff, 0x800000040082008003fffffff, 0x800000040082010003fffffff,
    0x800000040082020003fffffff, 0x800000040082040003fffffff, 0x800000040082080003fffffff,
    0x800000040082100003fffffff, 0x800000040082200003fffffff, 0x800000040082400003fffffff,
    0x1000000080044000007fffffff, 0x100000008004400000bfffffff,
    0x1000000080044000013fffffff, 0x1000000080044000023fffffff,
    0x1000000080044000043fffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 1 part 10 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet1Part10 : Array ℕ :=
  #[0x1000000080044000083fffffff, 0x1000000080044000103fffffff,
    0x1000000080044000203fffffff, 0x1000000080044000403fffffff,
    0x1000000080044000803fffffff, 0x1000000080044001003fffffff,
    0x1000000080044002003fffffff, 0x1000000080044004003fffffff,
    0x1000000080044008003fffffff, 0x1000000080044010003fffffff,
    0x1000000080044020003fffffff, 0x1000000080044040003fffffff,
    0x1000000080044080003fffffff, 0x1000000080044100003fffffff,
    0x1000000080044200003fffffff, 0x1000000080044400003fffffff,
    0xc2010003000000007fffffff, 0xc201000300000000bfffffff, 0xc2010003000000013fffffff,
    0xc2010003000000023fffffff, 0xc2010003000000043fffffff, 0xc2010003000000083fffffff,
    0xc2010003000000103fffffff, 0xc2010003000000203fffffff, 0xc2010003000000403fffffff,
    0xc2010003000000803fffffff, 0xc2010003000001003fffffff, 0xc2010003000002003fffffff,
    0xc2010003000004003fffffff, 0xc2010003000008003fffffff, 0xc2010003000010003fffffff,
    0xc2010003000020003fffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 1 part 11 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet1Part11 : Array ℕ :=
  #[0xc2010003000040003fffffff, 0xc2010003000080003fffffff, 0xc2010003000100003fffffff,
    0xc2010003000200003fffffff, 0xc2010003000400003fffffff, 0x124008004800000007fffffff,
    0x12400800480000000bfffffff, 0x124008004800000013fffffff, 0x124008004800000023fffffff,
    0x124008004800000043fffffff, 0x124008004800000083fffffff, 0x124008004800000103fffffff,
    0x124008004800000203fffffff, 0x124008004800000403fffffff, 0x124008004800000803fffffff,
    0x124008004800001003fffffff, 0x124008004800002003fffffff, 0x124008004800004003fffffff,
    0x124008004800008003fffffff, 0x124008004800010003fffffff, 0x124008004800020003fffffff,
    0x124008004800040003fffffff, 0x124008004800080003fffffff, 0x124008004800100003fffffff,
    0x124008004800200003fffffff, 0x124008004800400003fffffff, 0x601023000000000007fffffff,
    0x60102300000000000bfffffff, 0x601023000000000013fffffff, 0x601023000000000023fffffff,
    0x601023000000000043fffffff, 0x601023000000000083fffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 1 part 12 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet1Part12 : Array ℕ :=
  #[0x601023000000000103fffffff, 0x601023000000000203fffffff, 0x601023000000000403fffffff,
    0x601023000000000803fffffff, 0x601023000000001003fffffff, 0x601023000000002003fffffff,
    0x601023000000004003fffffff, 0x601023000000008003fffffff, 0x601023000000010003fffffff,
    0x601023000000020003fffffff, 0x601023000000040003fffffff, 0x601023000000080003fffffff,
    0x601023000000100003fffffff, 0x601023000000200003fffffff, 0x601023000000400003fffffff,
    0xc000480108000000007fffffff, 0xc00048010800000000bfffffff,
    0xc000480108000000013fffffff, 0xc000480108000000023fffffff,
    0xc000480108000000043fffffff, 0xc000480108000000083fffffff,
    0xc000480108000000103fffffff, 0xc000480108000000203fffffff,
    0xc000480108000000403fffffff, 0xc000480108000000803fffffff,
    0xc000480108000001003fffffff, 0xc000480108000002003fffffff,
    0xc000480108000004003fffffff, 0xc000480108000008003fffffff,
    0xc000480108000010003fffffff, 0xc000480108000020003fffffff,
    0xc000480108000040003fffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 1 part 13 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet1Part13 : Array ℕ :=
  #[0xc000480108000080003fffffff, 0xc000480108000100003fffffff,
    0xc000480108000200003fffffff, 0xc000480108000400003fffffff,
    0x12000240030000000007fffffff, 0x1200024003000000000bfffffff,
    0x12000240030000000013fffffff, 0x12000240030000000023fffffff,
    0x12000240030000000043fffffff, 0x12000240030000000083fffffff,
    0x12000240030000000103fffffff, 0x12000240030000000203fffffff,
    0x12000240030000000403fffffff, 0x12000240030000000803fffffff,
    0x12000240030000001003fffffff, 0x12000240030000002003fffffff,
    0x12000240030000004003fffffff, 0x12000240030000008003fffffff,
    0x12000240030000010003fffffff, 0x12000240030000020003fffffff,
    0x12000240030000040003fffffff, 0x12000240030000080003fffffff,
    0x12000240030000100003fffffff, 0x12000240030000200003fffffff,
    0x12000240030000400003fffffff, 0x904800601800003fffffff, 0x8100c00508800003fffffff,
    0x8804400309000003fffffff, 0x10100a00430800003fffffff, 0x10804200231000003fffffff,
    0x18000600138000003fffffff, 0x800100840482800003fffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 1 part 14 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet1Part14 : Array ℕ :=
  #[0x800804040283000003fffffff, 0x80800044018a000003fffffff, 0x8100002400b2000003fffffff,
    0x1000100880444800003fffffff, 0x1000804080245000003fffffff,
    0x100800048014c000003fffffff, 0x1010000280074000003fffffff,
    0x18000000c00c6000003fffffff, 0xc2110803400800003fffffff, 0xc2814003201000003fffffff,
    0xca010403108000003fffffff, 0xd2010203030000003fffffff, 0x124108804c00800003fffffff,
    0x12480c004a01000003fffffff, 0x12c008404908000003fffffff, 0x134008204830000003fffffff,
    0x601123800400800003fffffff, 0x601827000201000003fffffff, 0x609023400108000003fffffff,
    0x611023200030000003fffffff, 0x8c2010043082000003fffffff, 0x924008044882000003fffffff,
    0xe01023040082000003fffffff, 0x10c2010083044000003fffffff,
    0x1124008084844000003fffffff, 0x1601023080044000003fffffff,
    0xc000580908400800003fffffff, 0xc000c84108201000003fffffff,
    0xc008480508108000003fffffff, 0xc010480308030000003fffffff,
    0xc800480148082000003fffffff, 0xd000480188044000003fffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 1 part 15 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet1Part15 : Array ℕ :=
  #[0x12000340830400800003fffffff, 0x12000a44030201000003fffffff,
    0x12008240430108000003fffffff, 0x12010240230030000003fffffff,
    0x12800240070082000003fffffff, 0x130002400b0044000003fffffff,
    0x1e6018007800000003fffffff, 0x6c3033003000000003fffffff, 0x72502b004800000003fffffff,
    0xc0c249010b000000003fffffff, 0xc12448810c800000003fffffff,
    0xc6014a3108000000003fffffff, 0x120c2250033000000003fffffff,
    0x12124248034800000003fffffff, 0x12601263030000000003fffffff,
    0x1e0006c0138000000003fffffff]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 1 chunks genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet1Chunks : Array (Array ℕ) :=
  #[candidate25BundledGrouped1426Genus1Q31MaskSet1Part0,
    candidate25BundledGrouped1426Genus1Q31MaskSet1Part1,
    candidate25BundledGrouped1426Genus1Q31MaskSet1Part2,
    candidate25BundledGrouped1426Genus1Q31MaskSet1Part3,
    candidate25BundledGrouped1426Genus1Q31MaskSet1Part4,
    candidate25BundledGrouped1426Genus1Q31MaskSet1Part5,
    candidate25BundledGrouped1426Genus1Q31MaskSet1Part6,
    candidate25BundledGrouped1426Genus1Q31MaskSet1Part7,
    candidate25BundledGrouped1426Genus1Q31MaskSet1Part8,
    candidate25BundledGrouped1426Genus1Q31MaskSet1Part9,
    candidate25BundledGrouped1426Genus1Q31MaskSet1Part10,
    candidate25BundledGrouped1426Genus1Q31MaskSet1Part11,
    candidate25BundledGrouped1426Genus1Q31MaskSet1Part12,
    candidate25BundledGrouped1426Genus1Q31MaskSet1Part13,
    candidate25BundledGrouped1426Genus1Q31MaskSet1Part14,
    candidate25BundledGrouped1426Genus1Q31MaskSet1Part15]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 1 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet1 : List ℕ :=
  groupedMaskChunkList candidate25BundledGrouped1426Genus1Q31MaskSet1Chunks

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 2 part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet2Part0 : Array ℕ :=
  #[0x0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 2 chunks genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet2Chunks : Array (Array ℕ) :=
  #[candidate25BundledGrouped1426Genus1Q31MaskSet2Part0]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
set 2 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MaskSet2 : List ℕ :=
  groupedMaskChunkList candidate25BundledGrouped1426Genus1Q31MaskSet2Chunks

/-- The residue classes or their indices for candidate 25 bundled grouped 1426 genus 1 q 31 chunk
set.
-/
def candidate25BundledGrouped1426Genus1Q31ChunkSet : ℕ → Array (Array ℕ)
  | 0 => candidate25BundledGrouped1426Genus1Q31MaskSet0Chunks
  | 1 => candidate25BundledGrouped1426Genus1Q31MaskSet1Chunks
  | 2 => candidate25BundledGrouped1426Genus1Q31MaskSet2Chunks
  | _ => #[]

/-- The residue classes or their indices for candidate 25 bundled grouped 1426 genus 1 q 31 set.
-/
def candidate25BundledGrouped1426Genus1Q31Set (r : ℕ) : List ℕ :=
  groupedMaskChunkList (candidate25BundledGrouped1426Genus1Q31ChunkSet r)

/-- The residue classes or their indices for candidate 25 bundled grouped 1426 genus 1 q 31 classes.
-/
def candidate25BundledGrouped1426Genus1Q31Classes (r : ℕ) :=
  candidate25BundledGrouped1426Genus1Q31Set (candidate25BundledGrouped1426Genus1Q31Code r)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 words
genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31Words (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x35018006fc008,
            0x15780000000000000f742c8700000000000009568000364007915f2c0000017c],
          freelyPackedNat%[0x12c72000d5050522,
            0x25a70000000139001f8000000014f0016a00000000ce45510741dd00000174fb],
          freelyPackedNat%[0xb407d060,
            0xd94e080c7474210b4db19023075bc3c0407e5832459f288244d4577681e20568],
          freelyPackedNat%[0xdc7f000000ea2,
            0xcc92744004b43b5bc00000006480014c0000000214e50b8003160951de000000],
          freelyPackedNat%[0x1b84300000580000,
            0x4800000b90018532d231f0000000053400000002a4f96c931000ff000007c000],
          freelyPackedNat%[0x7b80000000000006,
            0x2d0055db081c0039800000000001300000001c600000000000e400194c9471df],
          freelyPackedNat%[0x39dea6f800000000,
            0x0000024000007170800000d247e0c42400274003804c4f998000003b95600000],
          freelyPackedNat%[0xf377856000000,
            0x00004cc8b688000005b000ec000002d55800088000197c800001890017700000],
          freelyPackedNat%[0x1e6494008,
            0x28370015d588e10008200000000003451b000b65fd2e001c5668000000000200],
          freelyPackedNat%[0x10005a400758007,
            0x2800000622619900000000006ed8d00000450d3584002e0381a4000000a53000],
          freelyPackedNat%[0x46001eb6,
            0x3d220fd5b43c005f4007f4002685a00000554c0514000000024daa2000000113],
          freelyPackedNat%[0xf98e00000000007,
            0x54001e000000f866c300017200000000001e9f700000000f600000001bd2ec00],
          freelyPackedNat%[0x10500201500000,
            0x01ed000c27308f6a400270000000000008725343f80032121001718380013d50],
          freelyPackedNat%[0x1b800000134000,
            0x00ba79c0082ca74042c00045000000bc73001530000019c0001c005ec003f400],
          freelyPackedNat%[0x5e80015543000000,
            0x00750a5d22f800341af000000e8e9000005e4000018100000000cf499a600000],
          freelyPackedNat%[0x107000001,
            0x8c00000a478800658b26d44701402834e3000000006672c00128000000000000],
          freelyPackedNat%[0x7c4004f400001c00,
            0x01903e800001ec0008a6b8cc4a0001b1300000057000001fe00000000e46ad20],
          freelyPackedNat%[0x15a64c000416e1,
            0xde03000000000074c001080000142000180000017c3c00166000001d00009400],
          freelyPackedNat%[0x13700000001022,
            0x94000000000017001e88099d1d970720002b8000000000028438f46d0002359e],
          freelyPackedNat%[0x6b40000000335273,
            0x7c00001c4004005280076c0051000000594785e0015900000000003598800000],
          freelyPackedNat%[0x73479524002846a0,
            0xd000000265b40000000001e36b00064460000007cc00608002b070000005ac8c],
          freelyPackedNat%[0x2f5a4000a87e8eb0,
            0x01124580000000001860013c76449000000000032917000000000042a0400000],
          freelyPackedNat%[0x27973000de0,
            0x00445f800001fb001ce00000265ef4300000000001cf52083000d70000000000],
          freelyPackedNat%[0xab6959570c002,
            0xb4001fc1a3f118000004e975000008400000000000003d4c1490000001c00136],
          freelyPackedNat%[0x2a80000000000500,
            0x00000011100000000001b4000c89768dd810416000005180009c000004e42000],
          freelyPackedNat%[0x1ff241a1350000,
            0x00005b000000002dd41578f1001b7000007a4000007d62800819b65d12b65000],
          freelyPackedNat%[0x4b0003a06b544000,
            0x000083c000ac0000000368bc17000259b358ddc00000000000000014400000a0],
          freelyPackedNat%[0x185650308e6702a0,
            0x3c7e0cc5402d034c86f601f63111a2c4483b41575c0e3614b06c3d0012f298c3],
          freelyPackedNat%[0x160112fd2a000000,
            0x00ef00187000000016400154000000009465dc7821e1000000c53f0009f035b9],
          freelyPackedNat%[0xc0043400631b10,
            0x000000000001386e8dd0000000000000c646400218007957628c00001f40007b],
          freelyPackedNat%[0xaf00000001f50,
            0x00003890459c000013b6a1293c800001527048400000610000000026c0075068],
          1058] :
        Array ℕ).getD
    j 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 masks
part 0 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MasksPart0 : Array ℕ :=
  #[0, 2147483647, 3221225471, 4294967295, 5368709119, 6442450943, 7516192767, 9663676415,
    10737418239, 11811160063, 13958643711, 18253611007, 19327352831, 20401094655,
    22548578303, 26843545599, 35433480191, 36507222015, 37580963839, 39728447487,
    44023414783, 52613349375, 69793218559, 70866960383, 71940702207, 74088185855,
    78383153151, 86973087743, 104152956927, 138512695295, 139586437119, 140660178943,
    142807662591, 147102629887, 155692564479, 172872433663, 207232172031, 275951648767,
    277025390591, 278099132415, 280246616063, 284541583359, 293131517951, 310311387135,
    344671125503, 413390602239, 550829555711, 551903297535, 552977039359, 555124523007,
    559419490303, 568009424895, 585189294079, 619549032447, 688268509183, 825707462655,
    1100585369599, 1101659111423, 1102732853247, 1104880336895, 1109175304191,
    1117765238783, 1134945107967, 1169304846335]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 masks
part 1 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MasksPart1 : Array ℕ :=
  #[1238024323071, 1375463276543, 1650341183487, 2200096997375, 2201170739199,
    2202244481023, 2204391964671, 2208686931967, 2217276866559, 2234456735743,
    2268816474111, 2337535950847, 2474974904319, 2749852811263, 3299608625151,
    4399120252927, 4400193994751, 4401267736575, 4403415220223, 4407710187519,
    4416300122111, 4433479991295, 4467839729663, 4536559206399, 4673998159871,
    4948876066815, 5498631880703, 6598143508479, 8797166764031, 8798240505855,
    8799314247679, 8801461731327, 8805756698623, 8814346633215, 8831526502399,
    8865886240767, 8934605717503, 9072044670975, 9346922577919, 9896678391807,
    10996190019583, 13195213275135, 17593259786239, 17594333528063, 17595407269887,
    17597554753535, 17601849720831, 17610439655423, 17627619524607, 17661979262975,
    17730698739711, 17868137693183, 18143015600127, 18692771414015, 19792283041791,
    21991306297343, 26389352808447, 35185445830655, 35186519572479, 35187593314303,
    35189740797951, 35194035765247, 35202625699839, 35219805569023]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 masks
part 2 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MasksPart2 : Array ℕ :=
  #[35254165307391, 35322884784127, 35460323737599, 35735201644543, 36284957458431,
    37384469086207, 39583492341759, 43981538852863, 52777631875071, 70369817919487,
    70370891661311, 70371965403135, 70374112886783, 70378407854079, 70386997788671,
    70404177657855, 70438537396223, 70507256872959, 70644695826431, 70919573733375,
    71469329547263, 72568841175039, 74767864430591, 79165910941695, 87962003963903,
    105554190008319, 140738562097151, 140739635838975, 140740709580799, 140742857064447,
    140747152031743, 140755741966335, 140772921835519, 140807281573887, 140876001050623,
    141013440004095, 141288317911039, 141838073724927, 142937585352703, 145136608608255,
    149534655119359, 158330748141567, 175922934185983, 211107306274815, 281476050452479,
    281477124194303, 281478197936127, 281480345419775, 281484640387071, 281493230321663,
    281510410190847, 281544769929215, 281613489405951, 281750928359423, 282025806266367,
    282575562080255, 283675073708031, 285874096963583, 290272143474687, 299068236496895,
    316660422541311, 351844794630143, 422213538807807, 562951027163135]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 masks
part 3 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MasksPart3 : Array ℕ :=
  #[562952100904959, 562953174646783, 562955322130431, 562959617097727, 562968207032319,
    562985386901503, 563019746639871, 563088466116607, 563225905070079, 563500782977023,
    564050538790911, 565150050418687, 567349073674239, 571747120185343, 580543213207551,
    598135399251967, 633319771340799, 703688515518463, 844426003873791, 1125900980584447,
    1125902054326271, 1125903128068095, 1125905275551743, 1125909570519039,
    1125918160453631, 1125935340322815, 1125969700061183, 1126038419537919,
    1126175858491391, 1126450736398335, 1127000492212223, 1128100003839999,
    1130299027095551, 1134697073606655, 1143493166628863, 1161085352673279,
    1196269724762111, 1266638468939775, 1407375957295103, 1688850934005759,
    19380596659634843271823359, 19380596659634844345565183, 19380596659634845419307007,
    19380596659634847566790655, 19380596659634851861757951, 19380596659634860451692543,
    19380596659634877631561727, 19380596659634911991300095, 19380596659634980710776831,
    19380596659635118149730303, 19380596659635393027637247, 19380596659635942783451135,
    19380596659637042295078911, 19380596659639241318334463, 19380596659643639364845567,
    19380596659652435457867775, 19380596659670027643912191, 19380596659705212016001023,
    19380596659775580760178687, 19380596659916318248534015, 19380596660197793225244671,
    19380596660760743178665983, 155044738675922801570873343, 155044738675922802644615167]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 masks
part 4 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MasksPart4 : Array ℕ :=
  #[155044738675922803718356991, 155044738675922805865840639, 155044738675922810160807935,
    155044738675922818750742527, 155044738675922835930611711, 155044738675922870290350079,
    155044738675922939009826815, 155044738675923076448780287, 155044738675923351326687231,
    155044738675923901082501119, 155044738675925000594128895, 155044738675927199617384447,
    155044738675931597663895551, 155044738675940393756917759, 155044738675957985942962175,
    155044738675993170315051007, 155044738676063539059228671, 155044738676204276547583999,
    155044738676485751524294655, 155044738677048701477715967, 174425335335557643768954879,
    2475898969225642331078655999, 2475898969225642332152397823,
    2475898969225642333226139647, 2475898969225642335373623295,
    2475898969225642339668590591, 2475898969225642348258525183,
    2475898969225642365438394367, 2475898969225642399798132735,
    2475898969225642468517609471, 2475898969225642605956562943,
    2475898969225642880834469887, 2475898969225643430590283775,
    2475898969225644530101911551, 2475898969225646729125167103,
    2475898969225651127171678207, 2475898969225659923264700415,
    2475898969225677515450744831, 2475898969225712699822833663,
    2475898969225783068567011327, 2475898969225923806055366655,
    2475898969226205281032077311, 2475898969226768230985498623,
    2495279565885277173276737535, 2630943707901565131575787519,
    4951769602090659622074449919, 4951769602090659623148191743,
    4951769602090659624221933567, 4951769602090659626369417215,
    4951769602090659630664384511, 4951769602090659639254319103,
    4951769602090659656434188287, 4951769602090659690793926655,
    4951769602090659759513403391, 4951769602090659896952356863,
    4951769602090660171830263807, 4951769602090660721586077695,
    4951769602090661821097705471, 4951769602090664020120961023,
    4951769602090668418167472127, 4951769602090677214260494335,
    4951769602090694806446538751, 4951769602090729990818627583,
    4951769602090800359562805247]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 masks
part 5 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MasksPart5 : Array ℕ :=
  #[4951769602090941097051160575, 4951769602091222572027871231,
    4951769602091785521981292543, 4971150198750294464272531455,
    5106814340766582422571581439, 7427668571316301952079364095,
    60041300886500790183984627711, 60041300886500790185058369535,
    60041300886500790186132111359, 60041300886500790188279595007,
    60041300886500790192574562303, 60041300886500790201164496895,
    60041300886500790218344366079, 60041300886500790252704104447,
    60041300886500790321423581183, 60041300886500790458862534655,
    60041300886500790733740441599, 60041300886500791283496255487,
    60041300886500792383007883263, 60041300886500794582031138815,
    60041300886500798980077649919, 60041300886500807776170672127,
    60041300886500825368356716543, 60041300886500860552728805375,
    60041300886500930921472983039, 60041300886501071658961338367,
    60041300886501353133938049023, 60041300886501916083891470335,
    60060681483160425026182709247, 60196345625176712984481759231,
    62517199855726432513989541887, 64993070488591449804985335807,
    90370227413752915714990145535, 90370227413752915716063887359,
    90370227413752915717137629183, 90370227413752915719285112831,
    90370227413752915723580080127, 90370227413752915732170014719,
    90370227413752915749349883903, 90370227413752915783709622271,
    90370227413752915852429099007, 90370227413752915989868052479,
    90370227413752916264745959423, 90370227413752916814501773311,
    90370227413752917914013401087, 90370227413752920113036656639,
    90370227413752924511083167743, 90370227413752933307176189951,
    90370227413752950899362234367, 90370227413752986083734323199,
    90370227413753056452478500863, 90370227413753197189966856191,
    90370227413753478664943566847, 90370227413754041614896988159,
    90389608010412550557188227071, 90525272152428838515487277055,
    92846126382978558044995059711, 95321997015843575335990853631,
    150411528300253705897901031423, 475681104620637777632381894655,
    475681104620637777633455636479, 475681104620637777634529378303,
    475681104620637777636676861951, 475681104620637777640971829247]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 masks
part 6 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MasksPart6 : Array ℕ :=
  #[475681104620637777649561763839, 475681104620637777666741633023,
    475681104620637777701101371391, 475681104620637777769820848127,
    475681104620637777907259801599, 475681104620637778182137708543,
    475681104620637778731893522431, 475681104620637779831405150207,
    475681104620637782030428405759, 475681104620637786428474916863,
    475681104620637795224567939071, 475681104620637812816753983487,
    475681104620637848001126072319, 475681104620637918369870249983,
    475681104620638059107358605311, 475681104620638340582335315967,
    475681104620638903532288737279, 475700485217297412474579976191,
    475836149359313700432879026175, 478157003589863419962386808831,
    480632874222728437253382602751, 535722405507138567815292780543,
    566051332034390693346298298367, 633825301295291789418394812415,
    633825301295291789419468554239, 633825301295291789420542296063,
    633825301295291789422689779711, 633825301295291789426984747007,
    633825301295291789435574681599, 633825301295291789452754550783,
    633825301295291789487114289151, 633825301295291789555833765887,
    633825301295291789693272719359, 633825301295291789968150626303,
    633825301295291790517906440191, 633825301295291791617418067967,
    633825301295291793816441323519, 633825301295291798214487834623,
    633825301295291807010580856831, 633825301295291824602766901247,
    633825301295291859787138990079, 633825301295291930155883167743,
    633825301295292070893371523071, 633825301295292352368348233727,
    633825301295292915318301655039, 633844681891951424260592893951,
    633980346033967712218891943935, 636301200264517431748399726591,
    638777070897382449039395520511, 693866602181792579601305698303,
    724195528709044705132311216127, 1109506405915929567049702965247,
    1267650602589718887707260747775, 1267650602589718887708334489599,
    1267650602589718887709408231423, 1267650602589718887711555715071,
    1267650602589718887715850682367, 1267650602589718887724440616959,
    1267650602589718887741620486143, 1267650602589718887775980224511,
    1267650602589718887844699701247, 1267650602589718887982138654719,
    1267650602589718888257016561663, 1267650602589718888806772375551]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 masks
part 7 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MasksPart7 : Array ℕ :=
  #[1267650602589718889906284003327, 1267650602589718892105307258879,
    1267650602589718896503353769983, 1267650602589718905299446792191,
    1267650602589718922891632836607, 1267650602589718958076004925439,
    1267650602589719028444749103103, 1267650602589719169182237458431,
    1267650602589719450657214169087, 1267650602589720013607167590399,
    1267669983186378522549458829311, 1267805647328394810507757879295,
    1270126501558944530037265661951, 1272602372191809547328261455871,
    1327691903476219677890171633663, 1358020830003471803421177151487,
    1743331707210356665338568900607, 1901475903885010677124581818367,
    15211894250267705506721412677631, 15211894250267705506722486419455,
    15211894250267705506723560161279, 15211894250267705506725707644927,
    15211894250267705506730002612223, 15211894250267705506738592546815,
    15211894250267705506755772415999, 15211894250267705506790132154367,
    15211894250267705506858851631103, 15211894250267705506996290584575,
    15211894250267705507271168491519, 15211894250267705507820924305407,
    15211894250267705508920435933183, 15211894250267705511119459188735,
    15211894250267705515517505699839, 15211894250267705524313598722047,
    15211894250267705541905784766463, 15211894250267705577090156855295,
    15211894250267705647458901032959, 15211894250267705788196389388287,
    15211894250267706069671366098943, 15211894250267706632621319520255,
    15211913630864365141563610759167, 15212049295006381429521909809151,
    15214370149236931149051417591807, 15216846019869796166342413385727,
    15271935551154206296904323563519, 15302264477681458422435329081343,
    15687575354888343284352720830463, 15845719551562997296138733748223,
    16479544852857424394427599683583, 22817754326323079069130079338495,
    22817754326323079069131153080319, 22817754326323079069132226822143,
    22817754326323079069134374305791, 22817754326323079069138669273087,
    22817754326323079069147259207679, 22817754326323079069164439076863,
    22817754326323079069198798815231, 22817754326323079069267518291967,
    22817754326323079069404957245439, 22817754326323079069679835152383,
    22817754326323079070229590966271, 22817754326323079071329102594047,
    22817754326323079073528125849599, 22817754326323079077926172360703]
/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 masks
part 8 genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31MasksPart8 : Array ℕ :=
  #[22817754326323079086722265382911, 22817754326323079104314451427327,
    22817754326323079139498823516159, 22817754326323079209867567693823,
    22817754326323079350605056049151, 22817754326323079632080032759807,
    22817754326323080195029986181119, 22817773706919738703972277420031,
    22817909371061754991930576470015, 22820230225292304711460084252671,
    22822706095925169728751080046591, 22877795627209579859312990224383,
    22908124553736831984843995742207, 23293435430943716846761387491327,
    23451579627618370858547400409087, 24085404928912797956836266344447,
    38029648576590784575850418274303]

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 masks
genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31Masks (j : ℕ) : ℕ :=
  let part :=
    match j / 64 with
    | 0 => candidate25BundledGrouped1426Genus1Q31MasksPart0
    | 1 => candidate25BundledGrouped1426Genus1Q31MasksPart1
    | 2 => candidate25BundledGrouped1426Genus1Q31MasksPart2
    | 3 => candidate25BundledGrouped1426Genus1Q31MasksPart3
    | 4 => candidate25BundledGrouped1426Genus1Q31MasksPart4
    | 5 => candidate25BundledGrouped1426Genus1Q31MasksPart5
    | 6 => candidate25BundledGrouped1426Genus1Q31MasksPart6
    | 7 => candidate25BundledGrouped1426Genus1Q31MasksPart7
    | 8 => candidate25BundledGrouped1426Genus1Q31MasksPart8
    | _ => #[]
  part.getD (j % 64) 0

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 mask
genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31Mask (i : ℕ) :=
  candidate25BundledGrouped1426Genus1Q31Masks
    (((candidate25BundledGrouped1426Genus1Q31Words (i / 32)) >>> (10 * (i % 32))) % 1024)

/-- The residue or lattice data checked by the candidate 25 bundled grouped 1426 genus 1 q 31 choice
genus certificate.
-/
def candidate25BundledGrouped1426Genus1Q31Choice : SplitPrimeChart 31 → ℕ
  | .inl (a, b) => candidate25BundledGrouped1426Genus1Q31Mask (31 * a.val + b.val)
  | .inr (.inl z) => candidate25BundledGrouped1426Genus1Q31Mask (961 + z.val)
  | .inr (.inr b) => candidate25BundledGrouped1426Genus1Q31Mask (if b then 992 else 993)

end Freely290
