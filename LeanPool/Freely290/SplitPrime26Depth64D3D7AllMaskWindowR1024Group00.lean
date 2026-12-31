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

/-! # Split prime 26 depth 64 d3 d7 all mask window r1024 group 00

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- Chunk 0 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group00Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group00RowsChunk0 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, -2, -4, 5, 1, 10⟩, 6222,
      ![![1, 0, 0, 56], ![0, 1, 0, 39], ![0, 0, 1, 10], ![0, 0, 0, 34]], 304878,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (0, 2), (1, 2), (-2, 1),
        (2, 2), (-1, 2), (3, 1), (3, 0), (3, 2), (1, 3), (-2, 2), (-3, 1), (0, 3), (2, 3),
        (-1, 3), (4, 1), (4, 0), (3, 3), (4, 2), (-3, 2), (-4, 1), (1, 4), (2, 4), (4, 3),
        (0, 4), (3, 4), (5, 2), (-1, 4), (-3, 3), (4, 4), (5, 3), (-5, 1), (2, 5),
        (-5, 2)],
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
              0x20000840000800,
              0x4240000240008000448000244000200008000048400200004200008000048000,
              0x64000020400800004800024040020000c0000480402400006000080040480002,
              0x4000020040800004c00024000020000840000800424000024000800044800024,
              0x4000200008000008400200004200008000048000640000204008000048000200,
              0x40020000c00004804024000060000800404800024000020040800004c0002400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x4000420000000000,
              0x8000440000204000000008000000400200004000008040040000600040004008,
              0x00004000020040000000c0000400402000004000080040000002000000004080,
              0x0004400020004000000840004000420000000000800044000020400000000800,
              0x000040020000400000804004000060004000400800004000020040000000c000,
              0x0400402000004000080040000002000000004080000440002000400000084000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000,
              0x0000000000000000000000000040000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000400000400000000000,
              0x0000000000000000000000000000000000004000000000000000000000000000,
              0x0000000000000040000000000000000000000000000000000000000000000000,
              0x0000000000000000000000400000400000000000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨5, 0x400000000000000000000000000000000000000000000000000000000000000000⟩,
        ⟨6,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000004000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨7,
          freelyPackedNat%[
              0x40000000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000040000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 1 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group00Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group00RowsChunk1 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, -2, -3, 5, 1, 10⟩, 29546,
      ![![1, 0, 0, 110], ![0, 1, 0, 59], ![0, 0, 1, 16], ![0, 0, 0, 68]], 265914,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (0, 2), (1, 2), (-2, 1),
        (-1, 2), (2, 2), (3, 1), (3, 0), (-3, 1), (-2, 2), (3, 2), (1, 3), (0, 3), (2, 3),
        (4, 1), (4, 0), (-1, 3), (3, 3), (-4, 1), (-2, 3), (5, 1), (2, 4)],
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
              0x8240400240208000448048204040600248004048408240044200608040048008,
              0x6400402042084000480082404402402080004080482440406002480040484082,
              0x4004420060804004800860004020420840004800824040024020800044804824,
              0x4040600248004048408240004200608040048008640040204208400048008240,
              0x4402402080004080482440406002480040484082400442006080400080086000
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x4000040000004000000000040000000000000000000000000000000000000000,
              0x0000000000000000000040000000000040000400000000000000000000000000,
              0x0000000000000000000004000000000000000000400004000000400000000000,
              0x0000000000000000000000040000000000000000000000000000000000004000,
              0x0000000040000400000000000000000000000000000000000000000400000400
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000400000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000004000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000040000000
            ]⟩]⟩

/-- Chunk 2 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group00Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group00RowsChunk2 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -1, -2, 0, 5, -7, 10⟩, 7446,
      ![![1, 0, 0, 32], ![0, 1, 0, 15], ![0, 0, 1, 30], ![0, 0, 0, 34]], 364854,
      [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (-1, 1), (2, 2), (3, 1), (1, 2),
        (3, 2), (0, 2), (3, 0), (-2, 1), (4, 2), (4, 1), (3, 3), (-1, 2), (2, 3), (4, 3),
        (4, 0), (1, 3), (-3, 1), (5, 2), (5, 1), (5, 3), (-2, 2), (0, 3), (6, 2), (4, 4),
        (3, 4), (6, 3), (5, 0), (2, 4), (5, 4), (6, 1), (1, 4)],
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
              0x4000420840000000,
              0xc200440040208000440008204000000248004040408200044000608000040008,
              0x60004000420800004000c20044000020c0004400082000404002480040000082,
              0x0004400060800004400860004000020840004000c20004004020c00044000820,
              0x4000400248000040408200044000208000044008600000004208400040008200,
              0x44004020c0000400082040404002080040004082000400006080000440082000
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x20000000004800,
              0x000000020000400000804004000060000000000800004000020000000000c000,
              0x0400002000004000080000000002400000000080400440002000000000084000,
              0x4000020000000000800004000020400000000800000040020000000000804004,
              0x0000200000004008000040000200400000008000040000200000000008004000,
              0x0002000000004080400400002000000000080000400042000000000080004400
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000000000000040000000000000000000000000000040000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000004000000000000000000000000000004000000000000000000000,
              0x0040000000000000000000000000000000000000000040000000000000000000,
              0x0000000000000000000000000000000000000000000000000000400000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x400000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000040,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨5,
          freelyPackedNat%[
              0x400000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000400000000000000000000000000000
            ]⟩,
        ⟨6, 0x400000000000000000000000000000000000⟩,
        ⟨7,
          freelyPackedNat%[
              0x40000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 3 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group00Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group00RowsChunk3 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, -2, 0, 5, -3, 10⟩, 7582,
      ![![1, 0, 0, 60], ![0, 1, 0, 9], ![0, 0, 1, 18], ![0, 0, 0, 34]], 272952,
      [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (-1, 1), (1, 2), (2, 2), (0, 2),
        (3, 1), (-2, 1), (3, 0), (3, 2), (-1, 2), (4, 1), (-3, 1), (2, 3), (1, 3), (4, 2),
        (-2, 2), (4, 0), (3, 3), (0, 3), (4, 3), (5, 1), (5, 2), (-4, 1), (-3, 2), (2, 4),
        (5, 0), (5, 3), (3, 4), (1, 4), (-2, 3), (4, 4), (0, 4), (6, 2), (6, 1), (-5, 1),
        (5, 4), (6, 0)],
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
              0x20420800004800,
              0x824044020020c00004804824000020020800404800824004020020800004c008,
              0x24004020020840000800c2400402402080004480082440402002480000084082,
              0x0004420020804004800824000020420800004800820044020020c00004804824,
              0x004020020800404800824004020020800004c00824004020020840000800c240,
              0x0402402080004480082440402002480000484082000442002080400480082400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x4000000040000000,
              0x4000000040000000000000004000400040000000400000004000400040000000,
              0x0000000040000000400000000000000040000000400000004000000040000000,
              0x4000000040000000400000004000000040000000400000004000000000000000,
              0x4000400040000000400000004000400040000000000000004000000040000000,
              0x0000000040000000400000004000000040000000400000004000000040000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000000000000000000000000000000000000000000000,
              0x4000000000000000000000004000000000000000000000000000000000400000,
              0x0000000000000000000000000000000000000000004000000000000040000000,
              0x0000000000000000000000000000000000000000400000000000000000000000,
              0x4000000000000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000,
              4 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨6,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000004000
            ]⟩]⟩

/-- Chunk 4 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group00Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group00RowsChunk4 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, -2, -3, 5, 2, 10⟩, 30362,
      ![![1, 0, 0, 106], ![0, 1, 0, 55], ![0, 0, 1, 8], ![0, 0, 0, 68]], 273258,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (1, 2),
        (-1, 2), (3, 0), (2, 2), (3, 1), (-3, 1), (-2, 2), (3, 2), (0, 3), (1, 3),
        (-1, 3), (4, 0), (2, 3), (-4, 1), (-2, 3), (3, 3), (5, 1), (5, 3)],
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
              0xc24044024020c000408048240040600248004048408240040200608040008008,
              0x60004020420840004800c24040024020c0004480482000406002480040484082,
              0x4004020060804004800864004020420840004800c24044024020c00040804824,
              0x004060024800404840824004020060804004800860004020420840004800c240,
              0x40024020c0004480482400406002480040484082400002006080400480086400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40000004000000000000000000000000000000000044000,
              0x0400000000000000000000000400000000000000000440000000000000000000,
              0x0000000000000000400000000000000000000000000000000000000004000000,
              0x4000000000000000000000000000000000004000040000000000000000000000,
              0x0400000000000000000040000000000000000000000400000000000040000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000400000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000004000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000040000000000000000000
            ]⟩]⟩

/-- Chunk 5 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group00Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group00RowsChunk5 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -1, -2, -1, 5, -6, 10⟩, 31178,
      ![![1, 0, 0, 62], ![0, 1, 0, 45], ![0, 0, 1, 56], ![0, 0, 0, 68]], 280602,
      [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (-1, 1), (3, 1), (2, 2), (1, 2),
        (3, 2), (0, 2), (3, 0), (-2, 1), (4, 1), (4, 2), (-1, 2), (3, 3), (2, 3), (4, 0),
        (-3, 1), (1, 3), (4, 3), (5, 1), (0, 3), (5, 3), (6, 3)],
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
              0xc24040024020800044804824004060024800404840824000420060804004c008,
              0x64004020020840004800c2404402402080004080482400406002480040484082,
              0x4004420060804000c00860004020020840004800c24040024020800044804820,
              0x004060024800404840824004420060804004c00864004020020840004800c240,
              0x44024020800040804824004060024800404840824004420060804004c0086000
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000000040000000000000000,
              0x0000000000000000000000000000000000000400000000000000000000000000,
              0x0000000000000004000004000000000000000000000004000000000000000004,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000400000000000000000000000000000000000000000000000400
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000000000,
              0x0000000000004000000000004000000000000000000000000000000000000000,
              0x0000000040000000000000000000000040000000000040000000000000000000,
              0x0000000000000000000000000000400000000000000000000000400000000000,
              0x4000000000000000000000000000000000000000000000004000000000000000,
              0x0000000040000000000040000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 6 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group00Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group00RowsChunk6 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, 0, -2, -5, 5, 2, 10⟩, 31722,
      ![![1, 0, 0, 2], ![0, 1, 0, 87], ![0, 0, 1, 4], ![0, 0, 0, 68]], 285498,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (1, 2),
        (-1, 2), (3, 0), (2, 2), (3, 1), (-2, 2), (-3, 1), (0, 3), (3, 2), (1, 3), (4, 0),
        (-1, 3), (-3, 2), (4, 1), (2, 3), (-4, 1), (-2, 3), (-3, 3), (-4, 3)],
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
              0x4000420840004000,
              0xc20040004020c000440008204040400248004040408200044000608000044008,
              0x60004000420840004000c20044004020c0004000082040404002480040404082,
              0x0004400060800004400860004000420840004000c20040004020c00044000820,
              0x404040024800404040820000400060800004400860004000420840004000c200,
              0x44004020c0004000082040404002480040404082000440006080000040086000
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x20000000000800,
              0x0000000200000000008040040000200000000008000040000200000000008000,
              0x0400002000000000080000000002000000000480400400002000000000080000,
              0x4000020000000000800004000020000000000800000000020000000000804004,
              0x0000200000000008000040000200000000008000040000200000000008000000,
              0x0002000000000480400400002000000000080000400002000000000480000400
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40040000000000000000000000000000000000000000000000000040000000,
              0x0000000000000000000000400000000000000000000000000000000000000000,
              0x0000000000004000000000000000000000000000004004000000000000000000,
              0x0000000000000000000000040000000040000000000000000000000000000040,
              0x0000000000000000000000000000000000000000000000000000400000000000
            ]⟩]⟩

/-- Chunk 7 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group00Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group00RowsChunk7 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, -2, 0, 5, -2, 10⟩, 8126,
      ![![1, 0, 0, 58], ![0, 1, 0, 7], ![0, 0, 1, 14], ![0, 0, 0, 34]], 292536,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (1, 2), (0, 2), (-2, 1),
        (2, 2), (3, 1), (3, 0), (-1, 2), (3, 2), (-3, 1), (-2, 2), (4, 1), (1, 3), (2, 3),
        (4, 0), (0, 3), (4, 2), (3, 3), (-1, 3), (-4, 1), (-3, 2), (4, 3), (5, 2), (5, 0),
        (2, 4), (1, 4), (3, 4), (0, 4), (-4, 2), (-1, 4), (5, 4), (-2, 4)],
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
              0x20420800004800,
              0x8200440200208000048048240040600208004048008240040200608000048008,
              0x2400402002084000080082400402402080004480082440402002480000484082,
              0x0004420020804004800864000020420800004800824044020020800004804824,
              0x0000600208004048008240040200608000048008240040200208400008008240,
              0x0402402080004480082440402002480000084082000442002080400480086400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x4000000040000000,
              0x4000000040004000400000000000000040000000400000000000000040000000,
              0x4000000040000000400040004000000040000000400000004000000040000000,
              0x4000000040000000000000004000000040000000400000004000400040000000,
              0x0000000040000000400000000000000040000000400000004000000040004000,
              0x4000000040000000400000004000000040000000400000004000000000000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000000000004000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000400000000000000000000000000000000000000000000000,
              0x4040000000000000000000004000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000400000000000000000000040000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000000000000000000000000000,
              4 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨6,
          freelyPackedNat%[
              0x4000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000004000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group00Rows :
    Fin 8 → SplitPrimeWindowRow :=
  ![splitPrime26Depth64D3D7AllMaskWindowR1024Group00RowsChunk0,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group00RowsChunk1,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group00RowsChunk2,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group00RowsChunk3,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group00RowsChunk4,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group00RowsChunk5,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group00RowsChunk6,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group00RowsChunk7]

private def splitPrime26Depth64D3D7AllMaskWindowR1024Group00Index : Fin 8 → Fin 236 :=
  ![126, 151, 152, 156, 157, 161, 163, 167]

private theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group00Valid :
    ∀ i,
      (splitPrime26Depth64D3D7AllMaskWindowR1024Group00Rows i).check
          (candidate26FullUpgradeQuadTarget
            (splitPrime26Depth64D3D7AllMaskWindowR1024Group00Index i))
          candidate26FullSeedMatrix 1344 splitPrime26Depth64D3D7AllMaskRequired
          splitPrime26Depth64D3D7AllMaskDoubled sharedBinaryWindowBasisR1024 false =
        true :=
  by decide +kernel

private theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group00Guard (n : ℕ)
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

private theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group00Rep (i : Fin 8) (n : ℕ)
    (hs : Squarefree n) (hz : false = true → n % 16 = 14) (he : n ∉ critical) :
    Represents
      (candidate26FullUpgradeQuadTarget
          (splitPrime26Depth64D3D7AllMaskWindowR1024Group00Index i)).toQuadraticForm'
      n :=
  SplitPrimeWindowRow.represents splitPrime26Depth64D3D7
    splitPrime26Depth64D3D7AllMaskRequired splitPrime26Depth64D3D7AllMaskDoubled false
    splitPrime26Depth64D3D7AllMaskWindowR1024Group00Guard
    splitPrime26Depth64D3D7AllMaskValues sharedBinaryWindowBasisR1024
    (splitPrime26Depth64D3D7AllMaskWindowR1024Group00Rows i)
    (splitPrime26Depth64D3D7AllMaskWindowR1024Group00Valid i) hs hz he

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group00At126 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 126).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group00Rep 0 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group00At151 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 151).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group00Rep 1 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group00At152 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 152).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group00Rep 2 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group00At156 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 156).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group00Rep 3 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group00At157 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 157).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group00Rep 4 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group00At161 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 161).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group00Rep 5 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group00At163 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 163).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group00Rep 6 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group00At167 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 167).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group00Rep 7 n hs (by simp) he)
    hc f hf

end Freely290
