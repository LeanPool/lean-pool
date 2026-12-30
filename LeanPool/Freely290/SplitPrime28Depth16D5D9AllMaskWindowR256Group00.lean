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

/-! # Split prime 28 depth 16 d5 d9 all mask window r256 group 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- Chunk 0 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group00Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group00RowsChunk0 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -4, 0, -6, 5, 0, 10⟩, 1862,
      ![![1, 0, 0, 80], ![0, 1, 0, 57], ![0, 0, 1, 8], ![0, 0, 0, 38]], 29792,
      [(0, 0), (0, 1), (1, 0), (1, 1), (0, 2), (1, 2), (-1, 1), (1, 3), (0, 3), (-1, 2),
        (2, 2), (2, 1), (2, 0), (2, 3), (1, 4), (0, 4), (-2, 1), (2, 4), (-2, 2), (2, 5)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x84002802060420080c000420040a048080080602040408000280,
              0x20200600848004020404a4080c00842420000484002806020420080804002000,
              0x0e00808008020604040804028420240204848000020004a40808048024200400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40040008000400200000000400004200040008004400000,
              0x0400080000002000400000000002000000484000040000400080044002000400,
              0x0040000024004000800040000000000800000420004000000400020000004840
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000004000000000000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x40000000000000000000000000,
              0x0000400000000000000000000000000000000000000000000000000000000000,
              0x4000000000000000000000000000004000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 1 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group00Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group00RowsChunk1 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -5, 0, 0, 5, 1, 10⟩, 1311,
      ![![1, 0, 0, 49], ![0, 1, 0, 0], ![0, 0, 1, 3], ![0, 0, 0, 19]], 32775,
      [(0, 0), (0, 1), (1, 0), (1, 1), (-1, 1), (0, 2), (1, 2), (2, 0), (2, 1), (-1, 2),
        (-2, 1), (2, 2), (1, 3), (0, 3), (-2, 2), (3, 1), (-1, 3), (3, 0), (2, 3), (3, 2),
        (-3, 1), (1, 4), (0, 4), (-2, 3), (3, 3), (-3, 2), (4, 1)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x4002c024404200848020424044a40000428004204040c400000,
              0x24204c00040024024404240808020424204840040428044204200c4800002400,
              0x4c4000002c024404040840020424244a00040420004004240c08040024204c40
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x8000000002008000000000000000048080000200008000000280,
              0x0000020080800000000080000000800000000480000002000080000006000000,
              0x0200808000000200800000008000000004808000020000800000028000000000
            ]⟩,
        ⟨5,
          freelyPackedNat%[
              0x40000000000000000000400000000000000,
              0x0000000000000000000000000400000000000000000000000000000000000000,
              0x0000000000000000000004000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 2 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group00Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group00RowsChunk2 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -5, 0, 0, 5, 2, 10⟩, 1349,
      ![![1, 0, 0, 48], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 19]], 33725,
      [(0, 0), (0, 1), (1, 0), (1, 1), (-1, 1), (0, 2), (2, 0), (1, 2), (-1, 2), (2, 1),
        (-2, 1), (2, 2), (0, 3), (-2, 2), (1, 3), (-1, 3), (3, 0), (3, 1), (-3, 1),
        (2, 3), (3, 2), (-2, 3), (0, 4), (-3, 2)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x40008024604000848020404044a448004080642048408400280,
              0x04004a0004800402440404080802040400484484040806420480084806000400,
              0x4a40008008024604040844020404044a04840400024004840808068004004840
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x800024000000a000000000200000000080200000000004000000,
              0x20200000800020000000a0000400802020000000002000000020040000002000,
              0x0000800024000000800000008020200000008020000000200400000020200000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000000000000000000000000,
              0x0400000000000000000000000000000000000000000000000000000000000400
            ]⟩,
        ⟨5,
          freelyPackedNat%[
              0x40000000000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 3 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group00Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group00RowsChunk3 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, 0, -4, 5, -6, 10⟩, 1596,
      ![![1, 0, 0, 26], ![0, 1, 0, 19], ![0, 0, 1, 14], ![0, 0, 0, 19]], 39900,
      [(0, 0), (1, 0), (0, 1), (2, 1), (2, 0), (-1, 1), (0, 2), (3, 1), (-2, 1), (3, 0),
        (-1, 2), (4, 2), (4, 1), (0, 3), (-3, 1), (-2, 2), (4, 0), (5, 2), (6, 3),
        (-4, 1), (0, 4), (6, 2), (6, 1), (-4, 2), (6, 0), (0, 5), (-2, 4), (8, 3),
        (-4, 3)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x84002c024604a00848020424040a40808428060204840c000280,
              0x24204e00848024024404a40808028424200840840428020204a00c0806002400,
              0x4e0080802c024604840840028424240a00848420020004a40c08028024204c00
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40000000000040000000400000,
              0x0000000000000000000000000000000000400000000000400000004000000000,
              0x0040000000000000000000000000004000000000004000000000000000000040
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000000000000,
              0x0000000000000000000000000000000000000400000000000000000000000000,
              0x0000000000000000000000000000000004000000000000000000040000000000
            ]⟩,
        ⟨5,
          freelyPackedNat%[
              0x40000000000000000000000000000000000,
              0x0000000000000000000000000400000000000000000004000000000000000000,
              0x0000000000000000000004000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 4 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group00Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group00RowsChunk4 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, 0, 0, -4, 5, -8, 10⟩, 1672,
      ![![1, 0, 0, 8], ![0, 1, 0, 19], ![0, 0, 1, 16], ![0, 0, 0, 19]], 26752,
      [(0, 0), (1, 0), (0, 1), (2, 1), (2, 0), (-1, 1), (3, 1), (0, 2), (-2, 1), (3, 0),
        (4, 2), (4, 1), (-1, 2), (5, 2), (0, 3), (-3, 1), (4, 0), (-2, 2), (-4, 1),
        (0, 4), (-4, 2), (8, 3), (0, 5), (-4, 3), (8, 1)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x84002c024400a00844020420004a04800028064004800c400280,
              0x24004e00840024024400a00804028420004804800028064004a0084006002400,
              0x4e0080002c024400800844028420004a04800420024004a00800068024004c00
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x2040000080000040000400080000002000400000000,
              0x0020000000800000000400000800000420004000000000020000000800000000,
              0x0040008000000204000000000004200000008000000000040008000000200040
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000004000000000000000000,
              0x0000000000000000000004000000000000000000040000000000040000000000,
              0x0000000000000000040000000000040000000000000000000400000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x4000000000000000000000000,
              0x0000000000000000000000000000000000040000000000000000000000000000
            ]⟩]⟩

/-- Chunk 5 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group00Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group00RowsChunk5 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -4, 0, 0, 5, -3, 10⟩, 1691,
      ![![1, 0, 0, 43], ![0, 1, 0, 0], ![0, 0, 1, 10], ![0, 0, 0, 19]], 42275,
      [(0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (-1, 1), (2, 0), (1, 2), (2, 2), (0, 2),
        (3, 1), (-2, 1), (3, 2), (-1, 2), (2, 3), (3, 0), (1, 3), (3, 3), (0, 3), (4, 2),
        (4, 1), (-2, 2), (-1, 3), (2, 4), (4, 0), (5, 2), (0, 4)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x840024024204a000400204040442448084000642048404400280,
              0x24004200848024024004a4000002840420404084040006420480044006002400,
              0x4240808024024204840044028404244200848400024004840400068024004040
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x80004000008080000200008000000280000000008000000,
              0x0020080000000000040000080c00002000080400002800000020080800000000,
              0x0800000008000400000800000020000804000020000000200808000000200800
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000000000000000000000000,
              0x0400000000000000000000000000000000000000000000000000000000000400
            ]⟩,
        ⟨5,
          freelyPackedNat%[
              0x40000000000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 6 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group00Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group00RowsChunk6 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, 0, -4, 5, -2, 10⟩, 1843,
      ![![1, 0, 0, 32], ![0, 1, 0, 19], ![0, 0, 1, 7], ![0, 0, 0, 19]], 29488,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 1), (2, 0), (1, 2), (0, 2), (2, 2),
        (-2, 1), (-1, 2), (3, 1), (3, 0), (3, 2), (1, 3), (2, 3), (0, 3), (-2, 2),
        (-3, 1), (3, 3), (-1, 3), (4, 1), (4, 2), (4, 0), (1, 4)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x8000040246048000040200240440448084200642048404000200,
              0x0420440080800402400484000402042400404480042006420480040002000400,
              0x4440808004024204840004020024044004808420024004840400020004204440
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40028000000200840000400000a000000080000000008000080,
              0x20000a0004002000040020080000800000080004000800000020080004002000,
              0x0a00000028000400000840008400000a00040000000000200800048020000800
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000,
              0x0000000000000000000000000000000000000000000000000000004000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x80000000000000000000000000000000000,
              0x0000000000000000000000000800000020000000000000000000000800000000,
              0x0000000000000000000000000000200000000000000000000008000000000000
            ]⟩]⟩

/-- Chunk 7 of the table `splitPrime28Depth16D5D9AllMaskWindowR256Group00Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group00RowsChunk7 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -4, 0, 0, 5, -2, 10⟩, 1862,
      ![![1, 0, 0, 42], ![0, 1, 0, 0], ![0, 0, 1, 8], ![0, 0, 0, 19]], 29792,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 1), (2, 0), (1, 2), (0, 2), (2, 2),
        (-2, 1), (-1, 2), (3, 0), (1, 3), (2, 3), (0, 3), (-2, 2), (-3, 1), (4, 1),
        (4, 2), (-1, 3), (4, 0), (4, 3), (2, 4), (-2, 3), (-4, 1), (4, 4), (6, 0)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x84002802060420080c000420040a048080080602040408000280,
              0x20200600848004020404a4080c00842420000484002806020420080804002000,
              0x0e00808008020604040804028420240204848000020004a40808048024200400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40040008000400200000000400004200040008004400000,
              0x0400080000002000400000000002000000484000040000400080044002000400,
              0x0040000024004000800040000000000800000420004000000400020000004840
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000004000000000000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x40000000000000000000000000,
              0x0000400000000000000000000000000000000000000000000000000000000000,
              0x4000000000000000000000000000004000000000000000000000000000000000
            ]⟩]⟩

private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR256Group00Rows :
    Fin 8 → SplitPrimeWindowRow :=
  ![splitPrime28Depth16D5D9AllMaskWindowR256Group00RowsChunk0,
    splitPrime28Depth16D5D9AllMaskWindowR256Group00RowsChunk1,
    splitPrime28Depth16D5D9AllMaskWindowR256Group00RowsChunk2,
    splitPrime28Depth16D5D9AllMaskWindowR256Group00RowsChunk3,
    splitPrime28Depth16D5D9AllMaskWindowR256Group00RowsChunk4,
    splitPrime28Depth16D5D9AllMaskWindowR256Group00RowsChunk5,
    splitPrime28Depth16D5D9AllMaskWindowR256Group00RowsChunk6,
    splitPrime28Depth16D5D9AllMaskWindowR256Group00RowsChunk7]

private def splitPrime28Depth16D5D9AllMaskWindowR256Group00Index : Fin 8 → Fin 259 :=
  ![35, 96, 99, 115, 122, 125, 135, 137]

private theorem splitPrime28Depth16D5D9AllMaskWindowR256Group00Valid :
    ∀ i,
      (splitPrime28Depth16D5D9AllMaskWindowR256Group00Rows i).check
          (candidate28FullUpgradeQuadTarget
            (splitPrime28Depth16D5D9AllMaskWindowR256Group00Index i))
          candidate28FullSeedMatrix 720 splitPrime28Depth16D5D9AllMaskRequired
          splitPrime28Depth16D5D9AllMaskDoubled sharedBinaryWindowBasisR256Via512 false =
        true :=
  by decide +kernel

private theorem splitPrime28Depth16D5D9AllMaskWindowR256Group00Guard (n : ℕ)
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

private theorem splitPrime28Depth16D5D9AllMaskWindowR256Group00Rep (i : Fin 8) (n : ℕ)
    (hs : Squarefree n) (hz : false = true → n % 16 = 14) (he : n ∉ critical) :
    Represents
      (candidate28FullUpgradeQuadTarget
          (splitPrime28Depth16D5D9AllMaskWindowR256Group00Index i)).toQuadraticForm'
      n :=
  SplitPrimeWindowRow.represents splitPrime28Depth16D5D9
    splitPrime28Depth16D5D9AllMaskRequired splitPrime28Depth16D5D9AllMaskDoubled false
    splitPrime28Depth16D5D9AllMaskWindowR256Group00Guard
    splitPrime28Depth16D5D9AllMaskValues sharedBinaryWindowBasisR256Via512
    (splitPrime28Depth16D5D9AllMaskWindowR256Group00Rows i)
    (splitPrime28Depth16D5D9AllMaskWindowR256Group00Valid i) hs hz he

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group00At035 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 35).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group00Rep 0 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group00At096 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 96).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group00Rep 1 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group00At099 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 99).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group00Rep 2 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group00At115 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 115).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group00Rep 3 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group00At122 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 122).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group00Rep 4 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group00At125 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 125).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group00Rep 5 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group00At135 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 135).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group00Rep 6 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR256Group00At137 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 137).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR256Group00Rep 7 n hs (by simp) he)
    hc f hf

end Freely290
