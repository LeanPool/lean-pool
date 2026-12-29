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

/-! # Split prime 28 depth 16 d5 d9 all mask window r256 group 01

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- Chunk 0 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group01Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group01RowsChunk0 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, 0, -4, 5, -1, 10⟩, 1957,
      ![![1, 0, 0, 31], ![0, 1, 0, 19], ![0, 0, 1, 5], ![0, 0, 0, 19]], 31312,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (0, 2), (1, 2), (-2, 1),
        (2, 2), (-1, 2), (3, 1), (3, 0), (1, 3), (3, 2), (-2, 2), (0, 3), (-3, 1), (2, 3),
        (4, 0), (4, 2), (-3, 2)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x4000c024404000844020404004a048000080640048008400280,
              0x04004e0004000402440400080402040400480484040806400480084006000400,
              0x4e0000000c024404000844020404004a04840000024004800c00068004004c00
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x8000200002008000080000200400000084200002000404000000,
              0x2020000080802000000084000800002020000000002000020000040800002000,
              0x0040808020000200840000000020240000008420000000040008000020200040
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000000000000000000000,
              0x0000000000000000000000000000000000004000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x2000000000000000000000000000000000000000,
              0x0000000000000000000020000000800000000000000000000020000000000000,
              0x0000000000000000000000008000000000000000000000200000000000000000
            ]⟩]⟩

/-- Chunk 1 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group01Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group01RowsChunk1 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, 0, -4, 5, 0, 10⟩, 2033,
      ![![1, 0, 0, 30], ![0, 1, 0, 19], ![0, 0, 1, 3], ![0, 0, 0, 19]], 32528,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (0, 2), (1, 2), (-2, 1),
        (-1, 2), (2, 2), (3, 0), (3, 1), (-2, 2), (1, 3), (0, 3), (-3, 1), (3, 2),
        (-1, 3), (2, 3), (-3, 2), (4, 1), (-2, 3), (4, 2), (1, 4)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x840024004004a000440000240408440084280440008404400080,
              0x04204400048024004000a40004008004200840840428044004a0044804002400,
              0x0440008024004000840844008004244800048420004000a40408048004200440
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x80206000008080004000042008000000202040008000000,
              0x20000a0080000002040400080802042000400400000002020000080000000000,
              0x0200800008020604000000000420000204800000020004000800020020000000
            ]⟩,
        ⟨3, 0x4000000000000000000000000000000000000000000000000000000000004000⟩,
        ⟨4,
          freelyPackedNat%[
              0x200000000000000000000000000000200,
              0x0000000000000000000000000000000000000000000000000000000002000000,
              0x0800000000000000000000020000000000000000000000000000000000000800
            ]⟩]⟩

/-- Chunk 2 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group01Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group01RowsChunk2 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, 0, -4, 5, -4, 10⟩, 2052,
      ![![1, 0, 0, 24], ![0, 1, 0, 19], ![0, 0, 1, 10], ![0, 0, 0, 19]], 32832,
      [(0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (-1, 1), (2, 0), (1, 2), (2, 2), (0, 2),
        (3, 1), (-2, 1), (3, 2), (-1, 2), (2, 3), (1, 3), (0, 3), (4, 2), (-2, 2), (4, 0),
        (4, 3), (2, 4), (-4, 1), (4, 4), (6, 2), (6, 1), (4, 5)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x840008020404200804000420004204800408060004000c400080,
              0x20000600840000020404200804008420004004840408060004200c4004002000,
              0x0600800008020404000804008420004204840400020004200c00048020000400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x200042008000080200040008400080200042008400000200,
              0x0020080000802000400080000802000420084000002000420080000802000000,
              0x0840008020004200800000020004200800008020004000840008020000200840
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000000000400000000000000000000000000,
              0x0400000000000400000004000000000000000000000000000000000000000400,
              0x0000000004000000040000000000040000000000000000000000000004000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x400000000000000000000000000000000000,
              0x0000400000000000000000000000000000000000000000000000000000000000,
              0x4000000000000000000040000000000000000000000000000000000000004000
            ]⟩]⟩

/-- Chunk 3 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group01Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group01RowsChunk3 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, 0, -4, 5, 1, 10⟩, 2071,
      ![![1, 0, 0, 29], ![0, 1, 0, 19], ![0, 0, 1, 1], ![0, 0, 0, 19]], 51775,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (0, 2), (2, 1), (-2, 1), (1, 2),
        (-1, 2), (2, 2), (3, 0), (-2, 2), (3, 1), (-3, 1), (0, 3), (1, 3), (-1, 3),
        (3, 2), (2, 3), (-3, 2), (-2, 3), (4, 0), (0, 4), (-4, 2)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x4002c00420420084c000424044844000428024004040c400200,
              0x24204a0004002400440424080c000424204844040428024004200c4802002400,
              0x4a4000002c004204040844000424244804040420024004240c08020024204c40
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x8000000204008000000200000002008080000002008000000080,
              0x0000040080800002000080000002800000000080000000020080000004000000,
              0x0000808000020400800000028000000200808000000000800000048000000000
            ]⟩,
        ⟨3, 0x400000000000000000000000000000000000000000000000000000000000000⟩,
        ⟨5,
          freelyPackedNat%[
              0x400000000000000,
              0x0000000000000000000000000000000000000000000004000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 4 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group01Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group01RowsChunk4 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -4, 0, 0, 5, 1, 10⟩, 2147,
      ![![1, 0, 0, 39], ![0, 1, 0, 0], ![0, 0, 1, 2], ![0, 0, 0, 19]], 34352,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (0, 2), (-2, 1), (1, 2),
        (-1, 2), (2, 2), (3, 0), (3, 1), (-2, 2), (-3, 1), (0, 3), (1, 3), (3, 2), (2, 3),
        (-3, 2), (4, 0), (4, 1), (0, 4)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x8400040206048000440004240442448080200602040400400080,
              0x00204600848000024404040004028420004044840000060204a0004004000400,
              0x4640808000020604040044008420044204848000024004240000068000204440
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x280040002008080200000008000004080000008004000200,
              0x04000800000024000000a00008000004200800000428000000000c0802000000,
              0x080000002c004000800000020004200800000420000000800408000024000800
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000,
              0x0000000000000000000000000000000000000000000000400000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x8000000,
              0x2000000000000000000000080000000000000000000000000000000000002000,
              0x0000000000000000000800000000000000000000000000000800000000000000
            ]⟩]⟩

/-- Chunk 5 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group01Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group01RowsChunk5 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, 0, 0, -4, 5, -6, 10⟩, 2204,
      ![![1, 0, 0, 6], ![0, 1, 0, 19], ![0, 0, 1, 12], ![0, 0, 0, 19]], 55100,
      [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (-1, 1), (1, 2), (2, 2), (0, 2),
        (3, 1), (-2, 1), (3, 2), (3, 0), (-1, 2), (2, 3), (4, 1), (3, 3), (0, 3), (-2, 2),
        (4, 0), (2, 4), (-4, 1), (-2, 3), (0, 4), (6, 2), (6, 3), (6, 1), (6, 4), (6, 0)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x840028024604a00848020424040a448084280602048408000280,
              0x24204a00848024024404a40808028424200844840428060204a0080806002400,
              0x4a00808028024604840844028424240a04848420020004a40808068024204800
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40000000000040000000400000,
              0x0000000000000000000000000000000000400000000000400000004000000000,
              0x0040000000000000000000000000004000000000004000000000000000000040
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000004000000,
              0x0000040000000000000000000000000000000000000000000000040000000000,
              0x0400000004000000000000000000000000000000000000000400000000000400
            ]⟩,
        ⟨5,
          freelyPackedNat%[
              0x40000000000000000000000000000000000,
              0x0000000000000000000000000400000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 6 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group01Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group01RowsChunk6 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, 0, 0, 5, -4, 10⟩, 2223,
      ![![1, 0, 0, 34], ![0, 1, 0, 0], ![0, 0, 1, 11], ![0, 0, 0, 19]], 35568,
      [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (-1, 1), (2, 0), (1, 2), (2, 2), (0, 2),
        (3, 1), (-2, 1), (3, 2), (3, 0), (-1, 2), (2, 3), (1, 3), (4, 1), (3, 3), (-3, 1),
        (0, 3), (-2, 2), (4, 0), (4, 3), (-1, 3), (3, 4)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x2400440000000c0204040408400004200442000404000000,
              0x04200c0000002400440004000c02040420084000042004420000040800000400,
              0x0c40000024004400040004020404240800000420004000040408000004200c40
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x8400080200042008400000200002048000080200040008000080,
              0x2000420084000002000420080000802000000484000802000420080004002000,
              0x4200800008020004000840008020000204840000020004200800048020004000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000000000400000,
              0x0000000000000000000000000000000000400000000000000000004000000000,
              0x0000000000000000000000000000004000000000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x2008000000000000000000080000000008000000200,
              0x0000000000800000000080000000000000000000000000000080000002000000,
              0x0000008000000200800000000000000000008000000000800000020000000000
            ]⟩]⟩

/-- Chunk 7 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group01Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group01RowsChunk7 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, 0, 0, 5, -6, 10⟩, 2318,
      ![![1, 0, 0, 26], ![0, 1, 0, 0], ![0, 0, 1, 14], ![0, 0, 0, 19]], 37088,
      [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (-1, 1), (2, 2), (1, 2), (3, 1),
        (0, 2), (3, 2), (-2, 1), (3, 0), (-1, 2), (4, 2), (4, 1), (2, 3), (3, 3), (4, 3),
        (4, 0), (0, 3), (-2, 2), (2, 4), (4, 4), (6, 2), (6, 3), (6, 0), (8, 3)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x4002c020200a0000c020004040a008084280402048404000280,
              0x24200e00048024000000a4080c028004200800040428060200a0040806000400,
              0x0e0080802c000204840004028024240a04048420000000a40c08068004200c00
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x8000000044000008400004200040440000000200000008400000,
              0x0000400080000002040000000000042000404480000000400400084000002000,
              0x4040000000020400000840000400004000800000020004000000000020004040
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000000,
              0x0000000000000000000400000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x40000000000000,
              0x0000000000000000400000000000000000000000000000000000000000000000,
              0x0000000000004000000000000000000000000000004000000000000000000000
            ]⟩]⟩

private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group01Rows :
    Fin 8 → SplitPrimeWindowRow :=
  ![splitPrime28Depth16D5D9AllMaskWindowR256Group01RowsChunk0,
    splitPrime28Depth16D5D9AllMaskWindowR256Group01RowsChunk1,
    splitPrime28Depth16D5D9AllMaskWindowR256Group01RowsChunk2,
    splitPrime28Depth16D5D9AllMaskWindowR256Group01RowsChunk3,
    splitPrime28Depth16D5D9AllMaskWindowR256Group01RowsChunk4,
    splitPrime28Depth16D5D9AllMaskWindowR256Group01RowsChunk5,
    splitPrime28Depth16D5D9AllMaskWindowR256Group01RowsChunk6,
    splitPrime28Depth16D5D9AllMaskWindowR256Group01RowsChunk7]

private def splitPrime28Depth16D5D9AllMaskWindowR256Group01Index : Fin 8 → Fin 259 :=
  ![142, 149, 152, 153, 158, 162, 164, 169]

private theorem splitPrime28Depth16D5D9AllMaskWindowR256Group01Valid :
    ∀ i,
      (splitPrime28Depth16D5D9AllMaskWindowR256Group01Rows i).check
          (candidate28FullUpgradeQuadTarget
            (splitPrime28Depth16D5D9AllMaskWindowR256Group01Index i))
          candidate28FullSeedMatrix 720 splitPrime28Depth16D5D9AllMaskRequired
          splitPrime28Depth16D5D9AllMaskDoubled sharedBinaryWindowBasisR256Via512 false =
        true :=
  by decide +kernel

private theorem splitPrime28Depth16D5D9AllMaskWindowR256Group01Guard (n : ℕ)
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

private theorem splitPrime28Depth16D5D9AllMaskWindowR256Group01Rep (i : Fin 8) (n : ℕ)
    (hs : Squarefree n) (hz : false = true → n % 16 = 14) (he : n ∉ critical) :
    Represents
      (candidate28FullUpgradeQuadTarget
          (splitPrime28Depth16D5D9AllMaskWindowR256Group01Index i)).toQuadraticForm'
      n :=
  SplitPrimeWindowRow.represents splitPrime28Depth16D5D9
    splitPrime28Depth16D5D9AllMaskRequired splitPrime28Depth16D5D9AllMaskDoubled false
    splitPrime28Depth16D5D9AllMaskWindowR256Group01Guard
    splitPrime28Depth16D5D9AllMaskValues sharedBinaryWindowBasisR256Via512
    (splitPrime28Depth16D5D9AllMaskWindowR256Group01Rows i)
    (splitPrime28Depth16D5D9AllMaskWindowR256Group01Valid i) hs hz he

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group01At142 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 142).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group01Rep 0 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group01At149 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 149).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group01Rep 1 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group01At152 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 152).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group01Rep 2 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group01At153 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 153).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group01Rep 3 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group01At158 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 158).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group01Rep 4 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group01At162 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 162).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group01Rep 5 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group01At164 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 164).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group01Rep 6 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group01At169 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 169).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group01Rep 7 n hs (by simp) he)
    hc f hf

end Freely290
