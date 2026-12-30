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
public import LeanPool.Freely290.SharedBinaryWindowBasisR512

/-! # Split prime 28 depth 16 d5 d9 all mask window r512 group 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- Chunk 0 of the table `splitPrime28Depth16D5D9AllMaskWindowR512Group00Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR512Group00RowsChunk0 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -4, 0, -2, 5, -4, 10⟩, 5206,
      ![![1, 0, 0, 88], ![0, 1, 0, 19], ![0, 0, 1, 24], ![0, 0, 0, 38]], 130150,
      [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (1, 2), (2, 2), (-1, 1), (2, 0), (0, 2),
        (3, 2), (3, 1), (2, 3), (-2, 1), (1, 3), (-1, 2), (3, 3), (3, 0), (4, 2), (0, 3),
        (4, 3), (4, 1), (2, 4), (3, 4), (-2, 2), (4, 4), (4, 0), (0, 4)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x84002c020204a0080c020424040a04808428020204840c000280,
              0x24200e00848024020004a4080c028424200804840428020204a00c0802002400,
              0x0a0080802c020604840804028424240a04848420020004a40c08028024200800
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x44000000400000000040400000000040000000400000,
              0x0000400000000000440000000000000000404000000000400000004004000000,
              0x4440000000004000000040000000004000000000004000000000040000004040
            ]⟩,
        ⟨3, 0x400⟩,
        ⟨5,
          freelyPackedNat%[
              0x400000000000000,
              0x0000000000000000000000000000000000000000000004000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 1 of the table `splitPrime28Depth16D5D9AllMaskWindowR512Group00Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR512Group00RowsChunk1 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -4, 0, -2, 5, -2, 10⟩, 6726,
      ![![1, 0, 0, 84], ![0, 1, 0, 19], ![0, 0, 1, 16], ![0, 0, 0, 38]], 168150,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 1), (2, 0), (1, 2), (0, 2), (2, 2),
        (-2, 1), (-1, 2), (3, 1), (3, 2), (3, 0), (1, 3), (2, 3), (0, 3), (-2, 2),
        (-3, 1), (4, 2), (4, 1), (2, 4), (4, 0), (4, 3), (0, 4), (-2, 3), (2, 5), (4, 5)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x84002c020604a00808020424040a00808428060204840c000280,
              0x24200e00848024020404a40808028424200800840428020204a00c0806002400,
              0x0e0080802c020604840800028424240a00848420020004a40c08028024200c00
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40000000400000000040440000000040000000400000,
              0x0000400000000000400000000000000000404400000000400000004000000000,
              0x4040000000004000000040000000004004000000004000000000040000004040
            ]⟩,
        ⟨5,
          freelyPackedNat%[
              0x40000000000000000000000000000000000,
              0x0000000000000000000000000400000000000000000004000000000000000000,
              0x0000000000000000000004000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 2 of the table `splitPrime28Depth16D5D9AllMaskWindowR512Group00Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR512Group00RowsChunk2 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, 0, 0, 5, -1, 10⟩, 2679,
      ![![1, 0, 0, 31], ![0, 1, 0, 0], ![0, 0, 1, 5], ![0, 0, 0, 19]], 66975,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (0, 2), (1, 2), (-2, 1),
        (2, 2), (-1, 2), (3, 1), (3, 0), (-3, 1), (3, 2), (-2, 2), (1, 3), (0, 3), (2, 3),
        (4, 0), (-1, 3), (-3, 2), (3, 3), (1, 4), (2, 4)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x40028004604200848000424044844000428024004040c400200,
              0x24204e00040020004404240808000424204844040428064004200c4806002400,
              0x4e40000028004604040840000424204804040420024004240c08060024204c40
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x8000040200008000000200000002008080000002008000000080,
              0x0000000080800402000080000002800000000080000000020080000000000000,
              0x0000808004020000800000028000040200808000000000800000008000000000
            ]⟩,
        ⟨5,
          freelyPackedNat%[
              0x40000000000000000000400000000000000,
              0x0000000000000000000000000400000000000000000000000000000000000000,
              0x0000000000000000000004000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 3 of the table `splitPrime28Depth16D5D9AllMaskWindowR512Group00Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR512Group00RowsChunk3 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, 0, 0, 5, -4, 10⟩, 2774,
      ![![1, 0, 0, 24], ![0, 1, 0, 0], ![0, 0, 1, 10], ![0, 0, 0, 19]], 69350,
      [(0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (2, 0), (-1, 1), (1, 2), (2, 2), (0, 2),
        (3, 1), (-2, 1), (3, 0), (3, 2), (-1, 2), (4, 1), (-3, 1), (2, 3), (4, 2),
        (-2, 2), (4, 0), (0, 3), (4, 3), (-4, 1), (2, 4), (-2, 3), (4, 4), (0, 4), (6, 2),
        (-4, 2), (2, 5)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x840028020604a0080c020424040a048084280602048408000280,
              0x24200a00848020020404a40808028424200804840428060204a0080806002400,
              0x0a0080802c020604840800028424240a04848420020004a40808068024200800
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40040000000400000000040400000000040000004400000,
              0x0000400000000400400000000000000000404000000000400000044000000000,
              0x4040000000004000000044000000004000000000004000000400000000004040
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000000000000000000000000,
              0x0400000000000000000000000000000000000000000000000000000000000400
            ]⟩,
        ⟨5,
          freelyPackedNat%[
              0x400000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 4 of the table `splitPrime28Depth16D5D9AllMaskWindowR512Group00Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR512Group00RowsChunk4 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, 0, 0, -4, 5, -1, 10⟩, 2869,
      ![![1, 0, 0, 1], ![0, 1, 0, 19], ![0, 0, 1, 2], ![0, 0, 0, 19]], 71725,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (1, 2),
        (-1, 2), (3, 0), (2, 2), (3, 1), (-3, 1), (-2, 2), (3, 2), (0, 3), (1, 3), (4, 0),
        (-1, 3), (-3, 2), (2, 3), (-2, 3), (4, 2), (3, 3), (-4, 2), (5, 0), (1, 4),
        (-1, 4)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x4000c02460400084c020404004a44800408024204840c400280,
              0x04004a0004800402440404080c02040400484484040802420480084806000400,
              0x4e4000800c024604040844020404004a04840400024004840808068004004840
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x800020000000a000000000200400000080200000000000000000,
              0x20200000800020000000a0000000802020000000002000000020040000002000,
              0x0000800020000000800000008020240000008020000000200400000020200400
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨5,
          freelyPackedNat%[
              0x400000000000000,
              0x0000000000000000000000000000000000000000000004000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 5 of the table `splitPrime28Depth16D5D9AllMaskWindowR512Group00Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR512Group00RowsChunk5 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, 0, 0, 0, 5, -6, 10⟩, 2926,
      ![![1, 0, 0, 6], ![0, 1, 0, 0], ![0, 0, 1, 12], ![0, 0, 0, 19]], 73150,
      [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (-1, 1), (1, 2), (2, 2), (3, 1),
        (0, 2), (-2, 1), (3, 0), (3, 2), (-1, 2), (4, 1), (4, 2), (-3, 1), (2, 3), (4, 0),
        (-2, 2), (0, 3), (4, 3), (-4, 1), (2, 4), (6, 2), (4, 4), (-2, 3), (6, 3), (0, 4),
        (-4, 2), (6, 0), (6, 4), (4, 5), (2, 5), (-6, 1), (6, 5), (0, 5)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x84002c020204a0080c020424040a04808428020204840c000280,
              0x24200a00848024020404a4080c028424200804840428020204a00c0802002400,
              0x0a0080802c020204840804028424240a04848420020004a40c08028024200c00
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x44000000400000000040400000000040000000400000,
              0x0000440000000000400000000000000000404000000000400000004004000000,
              0x4040000000004400000040000000004000000000004000000000040000004040
            ]⟩,
        ⟨3, 0x400000000000000000000000000000000000000000000000000000000000000⟩,
        ⟨5,
          freelyPackedNat%[
              0x400000000000000,
              0x0000000000000000000000000000000000000000000004000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 6 of the table `splitPrime28Depth16D5D9AllMaskWindowR512Group00Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR512Group00RowsChunk6 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -1, 0, 0, 5, -2, 10⟩, 3401,
      ![![1, 0, 0, 12], ![0, 1, 0, 0], ![0, 0, 1, 5], ![0, 0, 0, 19]], 85025,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (1, 2),
        (3, 0), (3, 1), (2, 2), (-1, 2), (-3, 1), (3, 2), (-2, 2), (4, 0), (4, 1), (1, 3),
        (0, 3), (2, 3), (4, 2), (-4, 1), (-3, 2), (5, 0), (5, 2), (1, 4)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x84002c004004a00048000424044044808420044004840c400080,
              0x24204800848024004004a40008008424204040840420044004a00c4004002400,
              0x484080802c004004840044008424244000848420004004a40c00048024204840
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x20600000800020000000a000000080202000000000200,
              0x0000020000000002040000080402000000080400000802020000000802000000,
              0x0200000000020600000800020000000a04000000020000000008020000000000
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

/-- Chunk 7 of the table `splitPrime28Depth16D5D9AllMaskWindowR512Group00Rows`. -/
private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR512Group00RowsChunk7 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, 0, 0, 0, 5, -3, 10⟩, 3439,
      ![![1, 0, 0, 3], ![0, 1, 0, 0], ![0, 0, 1, 6], ![0, 0, 0, 19]], 85975,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (1, 2), (0, 2),
        (3, 0), (3, 1), (2, 2), (-1, 2), (-3, 1), (3, 2), (-2, 2), (4, 1), (4, 0), (1, 3),
        (0, 3), (2, 3), (4, 2), (-3, 2), (-1, 3), (5, 0), (-2, 3), (5, 2), (2, 4)],
      [⟨0,
          freelyPackedNat%[
              0x6a6e82cca8e24ae4a2ec6a8acaa4a26a68c6e82caa4ae2a6e86c,
              0xcace20ae4a6ec2e8a8ea4a66a2cc6ac2caa4aa6a6a86c8ace24ae0a6e86e8ace,
              0xa0a66a6cc2ec28aa4ae6a2e868caca24aa4a6ac6e8acea4a62a6c86ec2caa0ae
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x4002c02440420084c020424004a440004280042040408400000,
              0x2420480004002402440424080c020424204844040428004204200c4804002400,
              0x484000002c024404040844020424204a04040420004004240808040024204c40
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x8000000002008000000000000400008080000200008004000280,
              0x0000060080800000000080000000800000000080000002000080000002000000,
              0x0200808000000200800000008000040000808000020000800400028000000000
            ]⟩,
        ⟨3, 0x400000000000000000000000000000000000000000000000000000000000000⟩,
        ⟨5,
          freelyPackedNat%[
              0x400000000000000,
              0x0000000000000000000000000000000000000000000004000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

private noncomputable def splitPrime28Depth16D5D9AllMaskWindowR512Group00Rows :
    Fin 8 → SplitPrimeWindowRow :=
  ![splitPrime28Depth16D5D9AllMaskWindowR512Group00RowsChunk0,
    splitPrime28Depth16D5D9AllMaskWindowR512Group00RowsChunk1,
    splitPrime28Depth16D5D9AllMaskWindowR512Group00RowsChunk2,
    splitPrime28Depth16D5D9AllMaskWindowR512Group00RowsChunk3,
    splitPrime28Depth16D5D9AllMaskWindowR512Group00RowsChunk4,
    splitPrime28Depth16D5D9AllMaskWindowR512Group00RowsChunk5,
    splitPrime28Depth16D5D9AllMaskWindowR512Group00RowsChunk6,
    splitPrime28Depth16D5D9AllMaskWindowR512Group00RowsChunk7]

private def splitPrime28Depth16D5D9AllMaskWindowR512Group00Index : Fin 8 → Fin 259 :=
  ![94, 123, 194, 203, 208, 213, 245, 249]

private theorem splitPrime28Depth16D5D9AllMaskWindowR512Group00Valid :
    ∀ i,
      (splitPrime28Depth16D5D9AllMaskWindowR512Group00Rows i).check
          (candidate28FullUpgradeQuadTarget
            (splitPrime28Depth16D5D9AllMaskWindowR512Group00Index i))
          candidate28FullSeedMatrix 720 splitPrime28Depth16D5D9AllMaskRequired
          splitPrime28Depth16D5D9AllMaskDoubled sharedBinaryWindowBasisR512 false =
        true :=
  by decide +kernel

private theorem splitPrime28Depth16D5D9AllMaskWindowR512Group00Guard (n : ℕ)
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

private theorem splitPrime28Depth16D5D9AllMaskWindowR512Group00Rep (i : Fin 8) (n : ℕ)
    (hs : Squarefree n) (hz : false = true → n % 16 = 14) (he : n ∉ critical) :
    Represents
      (candidate28FullUpgradeQuadTarget
          (splitPrime28Depth16D5D9AllMaskWindowR512Group00Index i)).toQuadraticForm'
      n :=
  SplitPrimeWindowRow.represents splitPrime28Depth16D5D9
    splitPrime28Depth16D5D9AllMaskRequired splitPrime28Depth16D5D9AllMaskDoubled false
    splitPrime28Depth16D5D9AllMaskWindowR512Group00Guard
    splitPrime28Depth16D5D9AllMaskValues sharedBinaryWindowBasisR512
    (splitPrime28Depth16D5D9AllMaskWindowR512Group00Rows i)
    (splitPrime28Depth16D5D9AllMaskWindowR512Group00Valid i) hs hz he

theorem splitPrime28Depth16D5D9AllMaskWindowR512Group00At094 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 94).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR512Group00Rep 0 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR512Group00At123 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 123).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR512Group00Rep 1 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR512Group00At194 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 194).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR512Group00Rep 2 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR512Group00At203 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 203).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR512Group00Rep 3 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR512Group00At208 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 208).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR512Group00Rep 4 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR512Group00At213 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 213).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR512Group00Rep 5 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR512Group00At245 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 245).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR512Group00Rep 6 n hs (by simp) he)
    hc f hf

theorem splitPrime28Depth16D5D9AllMaskWindowR512Group00At249 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate28FullUpgradeQuadTarget 249).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime28Depth16D5D9AllMaskWindowR512Group00Rep 7 n hs (by simp) he)
    hc f hf

end Freely290
