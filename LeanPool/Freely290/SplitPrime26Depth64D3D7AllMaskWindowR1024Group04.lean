/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.SplitPrimeWindowCatalogue
public import LeanPool.Freely290.SplitPrime26Depth64D3D7AllMask
public import LeanPool.Freely290.Candidate26FullUpgradeTargets
public import LeanPool.Freely290.SharedBinaryWindowBasisR1024

/-! # Split prime 26 depth 64 d3 d7 all mask window r1024 group 04

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- Chunk 0 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group04Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group04RowsChunk0 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -1, -2, -1, 5, -1, 10⟩, 43418,
      ![![1, 0, 0, 42], ![0, 1, 0, 25], ![0, 0, 1, 16], ![0, 0, 0, 68]], 390762,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (1, 2),
        (3, 0), (3, 1), (-1, 2), (2, 2), (-3, 1), (-2, 2), (3, 2), (4, 0), (4, 1), (1, 3),
        (-4, 1), (0, 3), (4, 2), (2, 3), (-1, 3), (5, 1), (3, 3), (-2, 3), (-5, 1),
        (-3, 3), (6, 1), (5, 3)],
      [⟨0,
          freelyPackedNat%[
              0xaeceace6aeeea6ee,
              0x2caeaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee6,
              0x8aeeaeceace6aeeea6ee2caeaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6c,
              0xaeeaacee8e6eaeea2ee68aeeaeceace6aeeea6ee2caeaaecaece2eeeaa6ea6ca,
              0xaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee68aeeaeceace6aeeea6ee2cae,
              0xaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee68aee
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x4020020840004800,
              0xc24044024020c000408048244040600248000048408240044200608040008008,
              0x60004020020840004800c24040024020c0004480482040406002480000484082,
              0x4004420060804004800864004020020840004800c24044024020c00040804824,
              0x404060024800004840824004420060804004800860004020020840004800c240,
              0x40024020c0004480482440406002480000484082400042006080400480086400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x400000000000,
              0x0000000000000000040000000000000000000000000000000000000000044000,
              0x0400000040000000000000000400000000000000000400000000000000000000,
              0x0000000000000000400000000000400000000000000000000000000004000000,
              0x0000000000000000000000000000000000004000040000004000000000000000,
              0x0400000000000000000000000000000000000000000400000000000040000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000040000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000004000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000040000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 1 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group04Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group04RowsChunk1 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, 0, -2, -2, 5, 0, 10⟩, 10914,
      ![![1, 0, 0, 2], ![0, 1, 0, 19], ![0, 0, 1, 4], ![0, 0, 0, 34]], 534786,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (3, 0),
        (1, 2), (3, 1), (-1, 2), (2, 2), (-3, 1), (-2, 2), (4, 0), (3, 2), (4, 1),
        (-4, 1), (-3, 2), (0, 3), (1, 3), (-1, 3), (2, 3), (4, 2), (-2, 3), (-4, 2),
        (4, 3), (0, 4), (6, 0), (6, 1), (-6, 1), (6, 2)],
      [⟨0,
          freelyPackedNat%[
              0xaeceace6aeeea6ee,
              0x2caeaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee6,
              0x8aeeaeceace6aeeea6ee2caeaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6c,
              0xaeeaacee8e6eaeea2ee68aeeaeceace6aeeea6ee2caeaaecaece2eeeaa6ea6ca,
              0xaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee68aeeaeceace6aeeea6ee2cae,
              0xaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee68aee
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x4020420040000800,
              0xc04044020020400040804800404060024000400840804000420060000000c008,
              0x44004020420040000800c0404002002040004080480440406002400040084080,
              0x4004420060000000c00844004020420040000800c04044020020400040804800,
              0x404060024000400840804000420060000000c00840004020420040000800c040,
              0x44020020400040804804404060024000400840804004420060000000c0084400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x800004000,
              0x0200000000008000040000200000000008000000000200040000008040040000,
              0x2000000000080000400002000400000080000400002000000000080000000002,
              0x0000000000804004000020000000000800004000020000000000800004000020,
              0x0000000008000000000200040000008040040000200000000008000040000200,
              0x0000000080000400002000000000080000000002000000000080400400002000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000040000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000400000,
              0x0000000000000000000000000000000000000000000000000000000000000004,
              0x0000000000000040000000000000000000000000040000000000000000000000,
              0x0000000000000000000000000000000000400000000000000000000000000000
            ]⟩,
        ⟨7,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000400000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000004000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000400000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 2 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group04Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group04RowsChunk2 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -1, -2, -1, 5, 0, 10⟩, 44234,
      ![![1, 0, 0, 38], ![0, 1, 0, 21], ![0, 0, 1, 8], ![0, 0, 0, 68]], 398106,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (3, 0),
        (1, 2), (3, 1), (-1, 2), (-3, 1), (2, 2), (-2, 2), (4, 0), (3, 2), (4, 1),
        (-4, 1), (-3, 2), (0, 3), (1, 3), (-1, 3), (2, 3), (-2, 3), (5, 1), (3, 3),
        (-3, 3), (2, 4)],
      [⟨0,
          freelyPackedNat%[
              0xaeceace6aeeea6ee,
              0x2caeaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee6,
              0x8aeeaeceace6aeeea6ee2caeaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6c,
              0xaeeaacee8e6eaeea2ee68aeeaeceace6aeeea6ee2caeaaecaece2eeeaa6ea6ca,
              0xaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee68aeeaeceace6aeeea6ee2cae,
              0xaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee68aee
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x4020420840004800,
              0x824040024020c00044804824004060024800004840824000420060804004c008,
              0x64004020420840004800824044024020c0004080482400406002480000484082,
              0x4004420060804000c00860004020420840004800824040024020c00044804820,
              0x004060024800004840824004420060804004c008640040204208400048008240,
              0x44024020c00040804824004060024800004840824004420060804004c0086000
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x4000040000000000000000004000000000000000000000040000000000000000,
              0x0000000000000000000040000000000000000400000040000000000000000000,
              0x0000000000000004000004000000000000000000400004000000000000000004,
              0x4000000000000000000000000000000000000000000000000000000000004000,
              0x0000000000000400000040000000000000000000000000000000000000000400
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000040000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000004000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000040000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 3 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group04Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group04RowsChunk3 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -1, -2, 0, 5, 0, 10⟩, 11254,
      ![![1, 0, 0, 18], ![0, 1, 0, 1], ![0, 0, 1, 2], ![0, 0, 0, 34]], 405144,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (3, 0),
        (1, 2), (-1, 2), (3, 1), (-3, 1), (2, 2), (-2, 2), (4, 0), (3, 2), (4, 1),
        (-4, 1), (-3, 2), (0, 3), (1, 3), (-1, 3), (2, 3), (4, 2), (5, 0), (-2, 3),
        (-4, 2), (5, 1), (3, 3), (5, 2), (4, 3), (-5, 2), (6, 0), (0, 4), (1, 4), (-4, 3),
        (-1, 4), (-2, 4), (7, 0)],
      [⟨0,
          freelyPackedNat%[
              0xaeceace6aeeea6ee,
              0x2caeaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee6,
              0x8aeeaeceace6aeeea6ee2caeaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6c,
              0xaeeaacee8e6eaeea2ee68aeeaeceace6aeeea6ee2caeaaecaece2eeeaa6ea6ca,
              0xaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee68aeeaeceace6aeeea6ee2cae,
              0xaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee68aee
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x4020020800004800,
              0xc20004024020c00004800824400020024800004840824004420020804004c008,
              0x64000020420800004800824044024020c0000480482440402002080040084082,
              0x4004020060804004c00824004020420800000800c20044024020800004804824,
              0x400020024800404840820004420060804004800864004020420800004800c240,
              0x44020020c00004804824004020024800400800824004420060800004c0086400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x400040000000,
              0x0000000000000000400040000000000000004000000000000000400000000000,
              0x0000400000004000000040000000000000004000000000000000400000000000,
              0x0000400000000000000040000000000040004000000000000000400040000000,
              0x0000000000000000000040000000000000004000000000000000400000000000,
              0x0000400000004000000040000000000000000000000000000000400000000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40400000000000000000000040400000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000004000000000000000,
              0x0000000000000000000000000000000000000000004000000000000000000000,
              0x0040400000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000004000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x400000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000400000000000000000000000000000
            ]⟩,
        ⟨6, 0x4000000000000000000000000000000000000000⟩]⟩

/-- Chunk 4 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group04Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group04RowsChunk4 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, 0, -2, -1, 5, -1, 10⟩, 45050,
      ![![1, 0, 0, 6], ![0, 1, 0, 23], ![0, 0, 1, 12], ![0, 0, 0, 68]], 405450,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (3, 0), (0, 2),
        (1, 2), (3, 1), (-1, 2), (2, 2), (-3, 1), (-2, 2), (4, 0), (3, 2), (4, 1),
        (-4, 1), (-3, 2), (0, 3), (1, 3), (2, 3), (-1, 3), (5, 0), (5, 1), (3, 3),
        (-2, 3), (-5, 1), (4, 3), (6, 1)],
      [⟨0,
          freelyPackedNat%[
              0xaeceace6aeeea6ee,
              0x2caeaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee6,
              0x8aeeaeceace6aeeea6ee2caeaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6c,
              0xaeeaacee8e6eaeea2ee68aeeaeceace6aeeea6ee2caeaaecaece2eeeaa6ea6ca,
              0xaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee68aeeaeceace6aeeea6ee2cae,
              0xaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee68aee
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x4020020840004800,
              0x824044024020c00040804824404060024800404840824004020060804004c008,
              0x60004020020840004800824040024020c0004480482440406002480040484082,
              0x4000020060804004c00864004020020840004800824044024020c00040804824,
              0x404060024800404840824004020060804000c008600040200208400048008240,
              0x40024020c00044804820404060024800404840824004020060804004c0086400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x400000000000,
              0x0000000000000000040000000000000000000000000000004000000000000000,
              0x0400000040000000000000000400000000000000000000000000000000000000,
              0x0004400000000000000000000000400000000000000000000000000004000000,
              0x0000000000000000000000004000000000040000040000004000000000000000,
              0x0400000000000000000400000000000000000000000040000000000000000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000040000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000400000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000004000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 5 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group04Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group04RowsChunk5 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, 0, -2, -1, 5, 0, 10⟩, 45594,
      ![![1, 0, 0, 2], ![0, 1, 0, 19], ![0, 0, 1, 4], ![0, 0, 0, 68]], 410346,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (3, 0), (0, 2),
        (1, 2), (-1, 2), (3, 1), (-3, 1), (2, 2), (-2, 2), (4, 0), (3, 2), (4, 1),
        (-4, 1), (0, 3), (1, 3), (-1, 3), (2, 3), (-2, 3), (5, 1), (3, 3), (6, 0)],
      [⟨0,
          freelyPackedNat%[
              0xaeceace6aeeea6ee,
              0x2caeaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee6,
              0x8aeeaeceace6aeeea6ee2caeaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6c,
              0xaeeaacee8e6eaeea2ee68aeeaeceace6aeeea6ee2caeaaecaece2eeeaa6ea6ca,
              0xaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee68aeeaeceace6aeeea6ee2cae,
              0xaaecaece2eeeaa6ea6caaeae8eeca6eeaea6ae6caeeaacee8e6eaeea2ee68aee
            ]⟩,
        ⟨1,
          freelyPackedNat%[
              0x4020420040000800,
              0xc04044024020400040800804404060020000400840804004420060004000c008,
              0x40004020420040000800c0404002402040004080080040406002000040084080,
              0x4004420060004000c00844004020420040000800c04044024020400040800804,
              0x404060020000400840804004420060004000c00840004020420040000800c040,
              0x40024020400040800804404060020000400840804000420060004000c0084400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x800004000,
              0x0200000000008000040000200000000048000000000200000000008000040000,
              0x2000000000080000400002000400000080000400002000000000480000000002,
              0x0000000000800004000020000000000800004000020000000000800004000020,
              0x0000000048000000000200000000008000040000200000000008000040000200,
              0x0400000080000400002000000000480000000002000400000080000400002000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000000040000000000000000000000000,
              0x0400000000000000000000000000000000000000400400000000000000400000,
              0x0000000000000000000000000000000000000000000000000000000000004000,
              0x0000000000000040000000000000000000000000040000000000000000000000,
              0x0000000000000000400000000000000000400000000000000000000000000000
            ]⟩]⟩

private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group04Rows :
    Fin 6 → SplitPrimeWindowRow :=
  ![splitPrime26Depth64D3D7AllMaskWindowR1024Group04RowsChunk0,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group04RowsChunk1,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group04RowsChunk2,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group04RowsChunk3,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group04RowsChunk4,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group04RowsChunk5]

private def splitPrime26Depth64D3D7AllMaskWindowR1024Group04Index : Fin 6 → Fin 236 :=
  ![222, 223, 227, 230, 231, 233]

private theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group04Valid :
    ∀ i,
      (splitPrime26Depth64D3D7AllMaskWindowR1024Group04Rows i).check
          (candidate26FullUpgradeQuadTarget
            (splitPrime26Depth64D3D7AllMaskWindowR1024Group04Index i))
          candidate26FullSeedMatrix 1344 splitPrime26Depth64D3D7AllMaskRequired
          splitPrime26Depth64D3D7AllMaskDoubled sharedBinaryWindowBasisR1024 false =
        true :=
  by decide +kernel

private theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group04Guard (n : ℕ)
    (hs : Squarefree n) (_ : false = true → n % 16 = 14) :
    splitPrime26Depth64D3D7AllMaskRequired.testBit (n % 1344) = true :=
  by
  let r : Fin 1344 := ⟨n % 1344, Nat.mod_lt _ (by decide)⟩
  have hsf : Squarefree (Nat.gcd r.val 1344) :=
    by
    dsimp [r]
    rw [← Nat.gcd_rec]
    exact hs.squarefree_of_dvd (Nat.gcd_dvd_right 1344 n)
  exact
    (splitPrime26Depth64D3D7AllMaskGuardValid r).trans
      (splitPrime26Depth64D3D7AllMaskGuard_of_squarefree r hsf)

private theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group04Rep (i : Fin 6) (n : ℕ)
    (hs : Squarefree n) (hz : false = true → n % 16 = 14) (he : n ∉ critical) :
    Represents
      (candidate26FullUpgradeQuadTarget
          (splitPrime26Depth64D3D7AllMaskWindowR1024Group04Index i)).toQuadraticForm'
      n :=
  SplitPrimeWindowRow.represents splitPrime26Depth64D3D7
    splitPrime26Depth64D3D7AllMaskRequired splitPrime26Depth64D3D7AllMaskDoubled false
    splitPrime26Depth64D3D7AllMaskWindowR1024Group04Guard
    splitPrime26Depth64D3D7AllMaskValues sharedBinaryWindowBasisR1024
    (splitPrime26Depth64D3D7AllMaskWindowR1024Group04Rows i)
    (splitPrime26Depth64D3D7AllMaskWindowR1024Group04Valid i) hs hz he

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group04At222 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 222).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group04Rep 0 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group04At223 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 223).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group04Rep 1 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group04At227 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 227).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group04Rep 2 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group04At230 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 230).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group04Rep 3 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group04At231 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 231).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group04Rep 4 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group04At233 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 233).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group04Rep 5 n hs (by simp) he)
    hc f hf

end Freely290
