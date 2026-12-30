/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.SplitPrimeWindowCatalogue
public import LeanPool.Freely290.SplitPrime28Depth16D5D9AllMask
public import LeanPool.Freely290.Candidate28FullUpgradeTargets
public import LeanPool.Freely290.SharedBinaryWindowBasisR256Via512

/-! # Split prime 28 depth 16 d5 d9 all mask window r256 group 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- Chunk 0 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group02Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group02RowsChunk0 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, 0, -4, 5, -2, 10⟩, 2356,
      ![![1, 0, 0, 22], ![0, 1, 0, 19], ![0, 0, 1, 6], ![0, 0, 0, 19]], 58900,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (1, 2), (0, 2), (-2, 1),
        (2, 2), (-1, 2), (3, 1), (3, 0), (3, 2), (-2, 2), (-3, 1), (0, 3), (2, 3), (4, 1),
        (4, 0), (4, 2), (-4, 1), (-2, 3), (4, 3), (2, 4), (4, 4), (-2, 4), (6, 2), (2, 5),
        (-4, 3), (6, 3), (4, 5)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x84002c020604a0080c020424044a04808428024204840c400280,
              0x24200a00848024020004a4080c028424204804840428024204a00c4802002400,
              0x0e4080802c020204840804028424244a04848420024004a40c08028024200840
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40000000400000000000400000000000000000000000,
              0x0000400000000000400000000000000000004000000000000000000000000000,
              0x4000000000004000000040000000000000000000000000000000000000004000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000040000000000000000000000000000000000000004000000,
              0x0000000000000400000000000000000000000000000000000000040000000400
            ]⟩,
        ⟨5,
          freelyPackedNat%[
              0x400000000000000,
              0x0000000000000000000000000000000000000000000004000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 1 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group02Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group02RowsChunk1 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, 0, 0, 5, -3, 10⟩, 2413,
      ![![1, 0, 0, 33], ![0, 1, 0, 0], ![0, 0, 1, 9], ![0, 0, 0, 19]], 38608,
      [(0, 0), (1, 0), (1, 1), (0, 1), (-1, 1), (2, 1), (2, 0), (1, 2), (0, 2), (2, 2),
        (-2, 1), (3, 1), (3, 0), (-1, 2), (3, 2), (1, 3), (2, 3), (-3, 1), (4, 1),
        (-2, 2), (0, 3), (4, 2), (4, 0), (-3, 2), (5, 2), (1, 4)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x80000402420480080c020004044844008400064204040c000200,
              0x04004c0080000402440484080c020004004844000400064204000c0802000400,
              0x4c40800004024204840804020404044804008400024004040c08020004004c40
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x400280004002000000004200002008000280000008000400080,
              0x20000200040020000000200000008420000000840028000000a0004004002000,
              0x0200000028000400000000008020000200840020000000a00000048020000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000040000000000000000000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x20000000800000000000000000000020000000000000000000000000000000,
              0x0000008000000000000000000000200000000000000000000000000000200000
            ]⟩]⟩

/-- Chunk 2 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group02Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group02RowsChunk2 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, 0, -4, 5, -1, 10⟩, 2451,
      ![![1, 0, 0, 21], ![0, 1, 0, 19], ![0, 0, 1, 4], ![0, 0, 0, 19]], 61275,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (0, 2), (1, 2), (-2, 1),
        (-1, 2), (2, 2), (3, 0), (3, 1), (-2, 2), (-3, 1), (3, 2), (1, 3), (0, 3), (2, 3),
        (-1, 3), (4, 1), (4, 0), (-3, 2), (4, 2), (3, 3), (-4, 1), (-2, 3), (1, 4),
        (0, 4)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x8400040246048000400204240442408084200642048404400280,
              0x04204600848004024404840000028424004040840420024204a0044006000400,
              0x4640808004024604840040028424044200848420024004a40400028004204440
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x280000002008080000000008040000080000000008000000,
              0x2000080000002000000020080800000020080400000800000000080800002000,
              0x0800000028000000000800000000200804000000000000000808040020000800
            ]⟩,
        ⟨5,
          freelyPackedNat%[
              0x40000000000000000000000000000000000,
              0x0000000000000000000000000400000000000000000004000000000000000000,
              0x0000000000000000000004000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 3 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group02Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group02RowsChunk3 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, 0, -4, 5, 0, 10⟩, 2508,
      ![![1, 0, 0, 20], ![0, 1, 0, 19], ![0, 0, 1, 2], ![0, 0, 0, 19]], 40128,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (1, 2), (-1, 2),
        (2, 2), (3, 0), (3, 1), (-2, 2), (-3, 1), (0, 3), (2, 3), (4, 1), (-4, 1),
        (-2, 3), (4, 2), (-4, 2), (2, 4), (4, 3), (-2, 4), (-4, 3), (6, 0), (4, 4),
        (6, 2)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x2c00460080004c020404040a400084200402008404000280,
              0x04200c00048024004400a4000c02040420084000042804020080040802000400,
              0x0e00008024004600840004028404240800048420000000a40408060004200c00
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x8000000200042008000000200040008000080200000008400000,
              0x2000420080000002000400080000802000400084000002000020084000002000,
              0x4000800008020004000840000020004200800000020000000800008020004040
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000000000000000000000000040000000000040000000000,
              0x0000000000000000000000000000000000000400000000000400000004000000,
              0x0000000000000000000000000000000004000000000004000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x40000000000000,
              0x0000000000000000000000000000000000000000000000400000000000000000,
              0x0040000000000000000000000000000000000000004000000000000000000000
            ]⟩]⟩

/-- Chunk 4 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group02Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group02RowsChunk4 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, 0, 0, -4, 5, -4, 10⟩, 2584,
      ![![1, 0, 0, 4], ![0, 1, 0, 19], ![0, 0, 1, 8], ![0, 0, 0, 19]], 64600,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (1, 2), (0, 2), (-2, 1), (3, 1),
        (3, 0), (-1, 2), (3, 2), (-3, 1), (1, 3), (-2, 2), (4, 1), (0, 3), (4, 0),
        (-4, 1), (-2, 3), (3, 4), (0, 4), (-4, 2), (6, 0), (-4, 3), (0, 5), (-4, 4),
        (8, 2), (8, 1), (0, 6), (-8, 1), (-4, 5), (0, 8)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x84002c024600a0084c020420004a448084280242048008400280,
              0x24204a00848024024400a4080c028420204844800428024204a00c4806002400,
              0x4a4080802c024600840844028420204a04808420024004a00808068024204c40
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40000000000040000000000000000000400000000,
              0x0000000000000000000400000000000400000004000000000000000000000000,
              0x0000000000000004000000000004000000040000000000040000000000000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000000000000000004000000,
              0x0000040000000000000000000000000000000000000000000000000000000000,
              0x0400000000000000000000000000040000000000000000000400000000000000
            ]⟩,
        ⟨5,
          freelyPackedNat%[
              0x400000000000000,
              0x0000000000000000000000000000000000000000000004000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 5 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group02Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group02RowsChunk5 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -1, 0, 0, 5, -6, 10⟩, 2717,
      ![![1, 0, 0, 16], ![0, 1, 0, 0], ![0, 0, 1, 13], ![0, 0, 0, 19]], 43472,
      [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (-1, 1), (1, 2), (2, 2), (3, 1),
        (0, 2), (-2, 1), (3, 0), (-1, 2), (4, 1), (4, 2), (2, 3), (-3, 1), (1, 3), (4, 0),
        (-2, 2), (4, 3), (0, 3), (5, 2), (5, 1), (5, 3), (-4, 1), (5, 0), (-3, 2),
        (2, 4)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x84000802060400084c000400044a440080080642040408400200,
              0x0000460084000402040484080c00840400404404000806020400084804000000,
              0x4e40800008024604040844028400044204048000020004040808040004004440
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x24000000a000000200040000008004200000008004000080,
              0x24200800008020000000200000020000200800000420004000a0040002000400,
              0x0000008024000000800000000024200800000420004000a00400028000200800
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000000000,
              0x0000000000000000400000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x200000000000000000000000000000,
              0x0000000000000000000000000000002000000080000000000000000000002000,
              0x0000000000000000000000000000000000800000000000000000000020000000
            ]⟩]⟩

/-- Chunk 6 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group02Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group02RowsChunk6 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, 0, 0, 5, 1, 10⟩, 2793,
      ![![1, 0, 0, 29], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 19]], 44688,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (1, 2),
        (-1, 2), (3, 0), (2, 2), (3, 1), (-3, 1), (0, 3), (3, 2), (1, 3), (-1, 3),
        (-3, 2), (4, 1), (-4, 1), (-2, 3), (-4, 2), (-5, 1), (-1, 4)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x40024004400a0000c0004040400400084200440008404400000,
              0x04200c0000802400440084000c008404200040040420044000a0040004000400,
              0x0c4000802c004400840044000404240000008420004000840400008004200c40
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x8000080200040008000000200042048000080202040008000080,
              0x2000020084000002000420080000002000400480000802000400084800002000,
              0x0200800000020204000800008020004204840000020004200800040020000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000000000000000000000000000000000,
              0x0000400000000000000000000000000000000000000000000000000000000000,
              0x4000000000000000000000000000000000000000000000000000000000004000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x2000000000200000008000000000000000000000200,
              0x0000000000000000000000000002000000080000000000020000000002000000,
              0x0000000000000000000000020000000800000000000000000008020000000000
            ]⟩]⟩

/-- Chunk 7 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group02Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group02RowsChunk7 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, 0, 0, -4, 5, -2, 10⟩, 2812,
      ![![1, 0, 0, 2], ![0, 1, 0, 19], ![0, 0, 1, 4], ![0, 0, 0, 19]], 44992,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (1, 2),
        (-1, 2), (2, 2), (3, 0), (3, 1), (-3, 1), (-2, 2), (0, 3), (4, 0), (2, 3),
        (-4, 1), (-2, 3), (-4, 2), (0, 4), (2, 4), (-2, 4), (6, 1), (-4, 3), (-6, 1),
        (2, 5), (0, 5)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x84002c024404a00844020424000a048000280600048008000280,
              0x24004e00840024024404a00804028424000804840428060004a0080006002400,
              0x4e0080002c024404800844028424000a04840020020004a00c00068024004c00
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x2000000080000000040400080000042000400000000,
              0x0020000000800000000000000800000020404000000000420000000800000000,
              0x0040008000000200000000000000204000008000004000040008000000200040
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000004000000000004000000,
              0x0000000000000000000004000000000000000000000000000000040000000000,
              0x0000000000000000040000000000040000000400000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x400000,
              0x0000000000000000000000000000000000000000000000000000004000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group02Rows :
    Fin 8 → SplitPrimeWindowRow :=
  ![splitPrime28Depth16D5D9AllMaskWindowR256Group02RowsChunk0,
    splitPrime28Depth16D5D9AllMaskWindowR256Group02RowsChunk1,
    splitPrime28Depth16D5D9AllMaskWindowR256Group02RowsChunk2,
    splitPrime28Depth16D5D9AllMaskWindowR256Group02RowsChunk3,
    splitPrime28Depth16D5D9AllMaskWindowR256Group02RowsChunk4,
    splitPrime28Depth16D5D9AllMaskWindowR256Group02RowsChunk5,
    splitPrime28Depth16D5D9AllMaskWindowR256Group02RowsChunk6,
    splitPrime28Depth16D5D9AllMaskWindowR256Group02RowsChunk7]

private def splitPrime28Depth16D5D9AllMaskWindowR256Group02Index : Fin 8 → Fin 259 :=
  ![171, 177, 178, 182, 189, 196, 204, 205]

private theorem splitPrime28Depth16D5D9AllMaskWindowR256Group02Valid :
    ∀ i,
      (splitPrime28Depth16D5D9AllMaskWindowR256Group02Rows i).check
          (candidate28FullUpgradeQuadTarget
            (splitPrime28Depth16D5D9AllMaskWindowR256Group02Index i))
          candidate28FullSeedMatrix 720 splitPrime28Depth16D5D9AllMaskRequired
          splitPrime28Depth16D5D9AllMaskDoubled sharedBinaryWindowBasisR256Via512 false =
        true :=
  by decide +kernel

private theorem splitPrime28Depth16D5D9AllMaskWindowR256Group02Guard (n : ℕ)
    (hs : Squarefree n) (_ : false = true → n % 16 = 14) :
    splitPrime28Depth16D5D9AllMaskRequired.testBit (n % 720) = true :=
  by
  let r : Fin 720 := ⟨n % 720, Nat.mod_lt _ (by decide)⟩
  have hsf : Squarefree (Nat.gcd r.val 720) :=
    by
    dsimp [r]
    rw [← Nat.gcd_rec]
    exact hs.squarefree_of_dvd (Nat.gcd_dvd_right 720 n)
  exact
    (splitPrime28Depth16D5D9AllMaskGuardValid r).trans
      (splitPrime28Depth16D5D9AllMaskGuard_of_squarefree r hsf)

private theorem splitPrime28Depth16D5D9AllMaskWindowR256Group02Rep (i : Fin 8) (n : ℕ)
    (hs : Squarefree n) (hz : false = true → n % 16 = 14) (he : n ∉ critical) :
    Represents
      (candidate28FullUpgradeQuadTarget
          (splitPrime28Depth16D5D9AllMaskWindowR256Group02Index i)).toQuadraticForm'
      n :=
  SplitPrimeWindowRow.represents splitPrime28Depth16D5D9
    splitPrime28Depth16D5D9AllMaskRequired splitPrime28Depth16D5D9AllMaskDoubled false
    splitPrime28Depth16D5D9AllMaskWindowR256Group02Guard
    splitPrime28Depth16D5D9AllMaskValues sharedBinaryWindowBasisR256Via512
    (splitPrime28Depth16D5D9AllMaskWindowR256Group02Rows i)
    (splitPrime28Depth16D5D9AllMaskWindowR256Group02Valid i) hs hz he

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group02At171 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 171).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group02Rep 0 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group02At177 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 177).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group02Rep 1 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group02At178 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 178).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group02Rep 2 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group02At182 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 182).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group02Rep 3 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group02At189 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 189).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group02Rep 4 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group02At196 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 196).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group02Rep 5 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group02At204 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 204).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group02Rep 6 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group02At205 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 205).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group02Rep 7 n hs (by simp) he)
    hc f hf

end Freely290
