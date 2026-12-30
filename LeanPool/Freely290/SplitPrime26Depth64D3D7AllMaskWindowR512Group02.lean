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
public import LeanPool.Freely290.SharedBinaryWindowBasisR512

/-! # Split prime 26 depth 64 d3 d7 all mask window r512 group 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- Chunk 0 of the table `splitPrime26Depth64D3D7AllMaskWindowR512Group02Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR512Group02RowsChunk0 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, -2, 0, 5, -4, 10⟩, 6902,
      ![![1, 0, 0, 62], ![0, 1, 0, 11], ![0, 0, 1, 22], ![0, 0, 0, 34]], 248472,
      [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (-1, 1), (1, 2), (2, 2), (3, 1),
        (0, 2), (-2, 1), (3, 2), (3, 0), (-1, 2), (2, 3), (4, 2), (1, 3), (3, 3), (-3, 1),
        (4, 0), (-2, 2), (0, 3), (4, 3), (5, 2), (-1, 3), (5, 3), (2, 4), (3, 4), (-4, 1),
        (-3, 2), (4, 4), (1, 4), (6, 2), (-2, 3), (5, 4), (6, 1), (-4, 2)],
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
              0xc20004024020800044800824000060024800004840824004420020804004c008,
              0x6400002002084000480082404402402080000480482400406002080040084082,
              0x4004020060804004c00824004020020840000800c20044024020800044804824,
              0x000020024800404840820004420060804004800864004020020800004800c240,
              0x44020020800044804824004060024800400800824004420060800004c0086400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x400000000000000040000000000000004000000000000000400000000000,
              0x0000400000000000000040000000000000004000000000000000400000000000,
              0x0000400000000000000040000000000000004000000000000000000000000000,
              0x0000400000000000000040000000000000004000000000000000400000000000,
              0x0000400000000000000000000000000000004000000000000000400000000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000000000,
              0x0000000000004000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000040000000000040000000000000000000,
              0x0000000000000000000000000000400000000000000000000000400000000000,
              0x4000000000000000000000000000000000000000000000004000000000000000,
              0x0000000000000000000040000000000000000000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x40000000000000000000000040000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000400000,
              0x0000000000000000000000000000000000000000004000000000000000000000,
              0x0040000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000400000000000000000000000000000
            ]⟩,
        ⟨6,
          freelyPackedNat%[
              0x4000000000000000000000000000000000000000,
              0x0000000040000000000000000000000000000000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000040000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 1 of the table `splitPrime26Depth64D3D7AllMaskWindowR512Group02Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR512Group02RowsChunk1 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, -2, -3, 5, 0, 10⟩, 28186,
      ![![1, 0, 0, 114], ![0, 1, 0, 63], ![0, 0, 1, 24], ![0, 0, 0, 68]], 253674,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (1, 2), (0, 2), (-2, 1),
        (2, 2), (3, 1), (-1, 2), (3, 0), (3, 2), (-3, 1), (1, 3), (-2, 2), (2, 3), (0, 3),
        (4, 1), (4, 0), (3, 3), (-1, 3), (-3, 2), (-4, 1), (4, 3), (-2, 3)],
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
              0xc24004024020c00000804824404060024800404840824004420060804000c008,
              0x20004020420840004800c24000024020c0000480482040406002480040484082,
              0x4004420060804004c00824004020420840004800c24004024020c00000804824,
              0x404060024800404840824004420060804004c00820004020420840004800c240,
              0x00024020c00004804824404060024800404840824000420060804004c0082400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x400000000000440000000000000000000000000000000000000000040000,
              0x0400000000000000000000004400000000004000000400000000000000000000,
              0x0000000000000000000000000000000000000000000040000000000044000000,
              0x0000000000000000000000000000000000000000040000000000000000000000,
              0x4400000000004000000000000000000000000000000400000000000000000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000040000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000400000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000004000
            ]⟩]⟩

/-- Chunk 2 of the table `splitPrime26Depth64D3D7AllMaskWindowR512Group02Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR512Group02RowsChunk2 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, -2, -1, 5, -3, 10⟩, 28458,
      ![![1, 0, 0, 122], ![0, 1, 0, 37], ![0, 0, 1, 40], ![0, 0, 0, 68]], 256122,
      [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (-1, 1), (1, 2), (2, 2), (3, 1),
        (0, 2), (-2, 1), (3, 2), (3, 0), (-1, 2), (4, 1), (1, 3), (4, 2), (-3, 1), (3, 3),
        (4, 0), (0, 3), (4, 3), (-1, 3), (5, 1), (-4, 1), (4, 4)],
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
              0xc04040024020400040800800404060020000400840804004420060004000c008,
              0x44004020420040000800c0404402402040004080080440406002000040084080,
              0x4004420060004000c00840004020420040000800c04040024020400040800804,
              0x404060020000400840804000420060004000c00844004020420040000800c040,
              0x44024020400040800804404060020000400840804004420060004000c0084000
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x800004000,
              0x0200040000008000040000200000000048000000000200000000008000040000,
              0x2000000000080000400002000000000080000400002000000000480000000002,
              0x0000000000800004000020000000000800004000020004000000800004000020,
              0x0000000048000000000200040000008000040000200000000008000040000200,
              0x0000000080000400002000000000480000000002000000000080000400002000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40040000000000000040000000000000000000000000,
              0x0000000000000000000000000000000000000000400000000000000000400000,
              0x0000000000000000000004000000000000000000000000000000000000004000,
              0x0000000000000040000000000000000000000000000000000000000000000000,
              0x0000000000000000400000000000000000400000000000000000000000000400
            ]⟩]⟩

/-- Chunk 3 of the table `splitPrime26Depth64D3D7AllMaskWindowR512Group02Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR512Group02RowsChunk3 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, -2, -2, 5, -4, 10⟩, 7378,
      ![![1, 0, 0, 46], ![0, 1, 0, 29], ![0, 0, 1, 24], ![0, 0, 0, 34]], 66402,
      [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (-1, 1), (2, 2), (1, 2), (3, 1),
        (0, 2), (3, 2), (-2, 1), (3, 0), (-1, 2), (4, 1), (4, 2), (2, 3), (3, 3), (-3, 1),
        (4, 0), (4, 3), (-2, 2), (0, 3), (5, 1), (-4, 1), (2, 4), (4, 4), (6, 2), (6, 3)],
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
              0xc24044024020c00004804824404060024800404800824004420020804000c008,
              0x64004020420840004800c24044024020c0000480482040406002480040480082,
              0x4000420020804004c00864004020420840004800c24040024020c00004804824,
              0x404060024800404800824004420020804000c00864004020420840004800c240,
              0x44024020c00000804820404060024800404800824000420020804004c0086000
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40000,
              0x0000000000000000000000000000000000000000000400000000000000000000,
              0x0004000000000000000000000000000000000000000004000000000000000000,
              0x0000000000000000000000000000000000040000000000000000000000000000,
              0x0000000000000400000400000000000000000000000400000000000000000400
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000000000000000000000400000000000400000000000,
              0x0000000000000000000000000000000000004000000000000000000000004000,
              0x0000000040000000000000000000000000000000000000000000000040000000,
              0x0000000000000000400000000000400000000000000000000000000000000000,
              0x0000000000004000000000000000000000004000000000004000000000000000
            ]⟩]⟩

/-- Chunk 4 of the table `splitPrime26Depth64D3D7AllMaskWindowR512Group02Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR512Group02RowsChunk4 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, -2, -4, 5, 0, 10⟩, 1870,
      ![![1, 0, 0, 20], ![0, 1, 0, 20], ![0, 0, 1, 6], ![0, 0, 0, 17]], 67320,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (1, 2), (0, 2), (-2, 1),
        (2, 2), (3, 1), (-1, 2), (3, 2), (-3, 1), (-2, 2), (1, 3), (2, 3), (0, 3), (4, 0),
        (4, 2), (3, 3), (-4, 1), (4, 3), (-2, 3), (2, 4), (0, 4), (-4, 2), (4, 4), (6, 1),
        (6, 2), (2, 5), (-6, 1), (-2, 5), (-4, 4), (6, 5), (4, 6), (8, 4), (2, 7)],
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
              0x4020020840000800,
              0xc240040240208000448008244040200248000048408200044200208040048008,
              0x24000020420800004800824044020020c0000480482400002002080040480082,
              0x4004020020800004c00824004020020840000800c24004024020800044800824,
              0x4040200248000008408200044200208040048008240000204208000048008200,
              0x44020020c00004804824004020020800404800824004020020800004c0082400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x400000004000,
              0x0000000000004000000040000000400000004000000040000000400000004000,
              0x0000400000004000000040000000400000000000000040004000400000004000,
              0x0000400040004000000000000000400000004000000000000000400000004000,
              0x0000400000004000000040000000400000004000000040000000400000004000,
              0x0000400000000000000040004000400000004000000040004000400000000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000004000000000000000000000000000,
              0x0000000000000000000040000000000000000000000040000000000000000000,
              0x0000000000000040000000000000000000000000000000000000000000000040,
              0x0000000000004000000000000000000000000000000000000000000000004000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x400000000000000000,
              3 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨6,
          freelyPackedNat%[
              0x4000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000400000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 5 of the table `splitPrime26Depth64D3D7AllMaskWindowR512Group02Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR512Group02RowsChunk5 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, 0, -2, -2, 5, -6, 10⟩, 7650,
      ![![1, 0, 0, 14], ![0, 1, 0, 31], ![0, 0, 1, 28], ![0, 0, 0, 34]], 68850,
      [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (-1, 1), (2, 2), (3, 1), (1, 2),
        (3, 2), (0, 2), (3, 0), (-2, 1), (4, 2), (4, 1), (-1, 2), (2, 3), (3, 3), (4, 0),
        (4, 3), (-2, 2), (0, 3), (-4, 1), (2, 4), (6, 3), (6, 4)],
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
              0x20400840004800,
              0x424040024000c00044804020400060000800404840024000420040800004c000,
              0x64000020400840004800424040024000c0004480402440006000080040484002,
              0x4000420040800000c00064000020400840004800424040024000c00040804020,
              0x400060000800404840024000420040800004c000600000204008400048004240,
              0x40024000c00044804024400060000800404840024000420040800000c0006400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x4000020000000000,
              0x8000040000200000000008040000000200000000008000040000200040000008,
              0x0000400002000000000080000400002000000000080000000002000000000080,
              0x0004000020004000000800004000020000000000800004000020000000000804,
              0x0000000200000000008000040000200040000008040040000200000000008000,
              0x0400002000000000080000000002000000000080000400002000400000080000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000040000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000400000400000000000,
              0x0000000000000004000000000000000000000000000000000000000004000000,
              0x0040000040000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000400000400000000000000000000000000400000000
            ]⟩]⟩

/-- Chunk 6 of the table `splitPrime26Depth64D3D7AllMaskWindowR512Group02Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR512Group02RowsChunk6 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, -2, -4, 5, 2, 10⟩, 2006,
      ![![1, 0, 0, 18], ![0, 1, 0, 18], ![0, 0, 1, 2], ![0, 0, 0, 17]], 72216,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (1, 2),
        (-1, 2), (3, 0), (2, 2), (3, 1), (-2, 2), (-3, 1), (3, 2), (0, 3), (4, 0), (4, 1),
        (-3, 2), (2, 3), (-4, 1), (-2, 3), (4, 2), (-4, 2), (0, 4), (6, 1), (4, 4),
        (-6, 1), (2, 5), (-4, 4), (6, 3), (-2, 5), (-6, 3), (0, 6)],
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
              0x4020020840000800,
              0xc200440240208000448048244000200248000048408200044200608040048008,
              0x64004020020800004800c24044020020c0004480482400406002480000080082,
              0x4004420060800004800864004020020840004800c20004024020c00044800824,
              0x4000600248000048408240044200208040048008640000200208400048008240,
              0x44024020c0000480482440406002080000084082400402006080400480082400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x400000004000,
              0x0000000000000000000000000000400000000000000040000000000000004000,
              0x0000000040004000000000000000400000000000000040000000000000004000,
              0x0000000000004000400000000000400000000000000040000000000000004000,
              0x0000000000000000000000000000400000004000000040004000000000004000,
              0x0000000000004000000000000000400000000000000000000000000040004000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000004000000000000040000000004000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000040000000,
              0x0000000000000000000000000000000000000000004000000000000000000000,
              0x0040000000004000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000040000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x400000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000400000000000000000000000000000
            ]⟩,
        ⟨6, 0x40000000000000000000000000000000⟩]⟩

/-- Chunk 7 of the table `splitPrime26Depth64D3D7AllMaskWindowR512Group02Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR512Group02RowsChunk7 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, -2, -2, 5, -2, 10⟩, 8738,
      ![![1, 0, 0, 42], ![0, 1, 0, 25], ![0, 0, 1, 16], ![0, 0, 0, 34]], 78642,
      [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (-1, 1), (2, 1), (1, 2), (0, 2), (-2, 1),
        (2, 2), (3, 1), (3, 0), (-1, 2), (3, 2), (-3, 1), (4, 1), (-2, 2), (4, 0), (1, 3),
        (4, 2), (2, 3), (0, 3), (-4, 1), (4, 3), (2, 4), (6, 0)],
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
              0xc24044024020800044804820404060024800004840824000020060804004c008,
              0x64004020420840004800c2404002402080004480482440406002480000484082,
              0x4004020060804000c00864004020420840004800c24044024020800040804820,
              0x404060024800004840824000020060804004c00860004020420840004800c240,
              0x44024020800044804824404060024800004840824004020060804000c0086400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x4000000000040000000000000000000000044000000000000000,
              0x0000000000000000000000000400000040000000000000000000000000000000,
              0x0000400000000004000000000000000000000000000000000000400004000004,
              0x0000000000000000000000044000000000000000040000000000000000000000,
              0x0000000040000000000000000000000000000000000040000000000400000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000040000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000004000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000040000000000000000000000000000000
            ]⟩]⟩

private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR512Group02Rows :
    Fin 8 → SplitPrimeWindowRow :=
  ![splitPrime26Depth64D3D7AllMaskWindowR512Group02RowsChunk0,
    splitPrime26Depth64D3D7AllMaskWindowR512Group02RowsChunk1,
    splitPrime26Depth64D3D7AllMaskWindowR512Group02RowsChunk2,
    splitPrime26Depth64D3D7AllMaskWindowR512Group02RowsChunk3,
    splitPrime26Depth64D3D7AllMaskWindowR512Group02RowsChunk4,
    splitPrime26Depth64D3D7AllMaskWindowR512Group02RowsChunk5,
    splitPrime26Depth64D3D7AllMaskWindowR512Group02RowsChunk6,
    splitPrime26Depth64D3D7AllMaskWindowR512Group02RowsChunk7]

private def splitPrime26Depth64D3D7AllMaskWindowR512Group02Index : Fin 8 → Fin 236 :=
  ![143, 146, 148, 150, 153, 158, 165, 179]

private theorem splitPrime26Depth64D3D7AllMaskWindowR512Group02Valid :
    ∀ i,
      (splitPrime26Depth64D3D7AllMaskWindowR512Group02Rows i).check
          (candidate26FullUpgradeQuadTarget
            (splitPrime26Depth64D3D7AllMaskWindowR512Group02Index i))
          candidate26FullSeedMatrix 1344 splitPrime26Depth64D3D7AllMaskRequired
          splitPrime26Depth64D3D7AllMaskDoubled sharedBinaryWindowBasisR512 false =
        true :=
  by decide +kernel

private theorem splitPrime26Depth64D3D7AllMaskWindowR512Group02Guard (n : ℕ)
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

private theorem splitPrime26Depth64D3D7AllMaskWindowR512Group02Rep (i : Fin 8) (n : ℕ)
    (hs : Squarefree n) (hz : false = true → n % 16 = 14) (he : n ∉ critical) :
    Represents
      (candidate26FullUpgradeQuadTarget
          (splitPrime26Depth64D3D7AllMaskWindowR512Group02Index i)).toQuadraticForm'
      n :=
  SplitPrimeWindowRow.represents splitPrime26Depth64D3D7
    splitPrime26Depth64D3D7AllMaskRequired splitPrime26Depth64D3D7AllMaskDoubled false
    splitPrime26Depth64D3D7AllMaskWindowR512Group02Guard
    splitPrime26Depth64D3D7AllMaskValues sharedBinaryWindowBasisR512
    (splitPrime26Depth64D3D7AllMaskWindowR512Group02Rows i)
    (splitPrime26Depth64D3D7AllMaskWindowR512Group02Valid i) hs hz he

theorem splitPrime26Depth64D3D7AllMaskWindowR512Group02At143 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 143).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime26Depth64D3D7AllMaskWindowR512Group02Rep 0 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR512Group02At146 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 146).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime26Depth64D3D7AllMaskWindowR512Group02Rep 1 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR512Group02At148 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 148).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime26Depth64D3D7AllMaskWindowR512Group02Rep 2 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR512Group02At150 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 150).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime26Depth64D3D7AllMaskWindowR512Group02Rep 3 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR512Group02At153 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 153).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime26Depth64D3D7AllMaskWindowR512Group02Rep 4 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR512Group02At158 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 158).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime26Depth64D3D7AllMaskWindowR512Group02Rep 5 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR512Group02At165 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 165).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime26Depth64D3D7AllMaskWindowR512Group02Rep 6 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR512Group02At179 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 179).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦ splitPrime26Depth64D3D7AllMaskWindowR512Group02Rep 7 n hs (by simp) he)
    hc f hf

end Freely290
