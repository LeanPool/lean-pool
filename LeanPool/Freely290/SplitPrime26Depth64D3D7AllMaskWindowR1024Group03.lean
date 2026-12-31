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

/-! # Split prime 26 depth 64 d3 d7 all mask window r1024 group 03

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- Chunk 0 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group03Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group03RowsChunk0 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -1, -2, 0, 5, -4, 10⟩, 9894,
      ![![1, 0, 0, 26], ![0, 1, 0, 9], ![0, 0, 1, 18], ![0, 0, 0, 34]], 484806,
      [(0, 0), (1, 0), (1, 1), (0, 1), (2, 0), (2, 1), (-1, 1), (3, 1), (1, 2), (-2, 1),
        (2, 2), (0, 2), (3, 0), (3, 2), (-1, 2), (4, 1), (-3, 1), (4, 0), (4, 2), (-2, 2),
        (2, 3), (1, 3), (3, 3), (0, 3), (5, 1), (-4, 1), (5, 2), (4, 3), (-3, 2), (-1, 3),
        (5, 0), (-2, 3), (6, 1), (2, 4), (6, 2), (3, 4), (-4, 2), (1, 4), (4, 4), (0, 4),
        (-1, 4)],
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
              0x4020420000000800,
              0xc04044020020400040800804004060020000400800804004420060000000c008,
              0x44004020020040000800c0000402402040004080080440006002000000084080,
              0x4004420020004000c00844000020420040000800804044024020400000800804,
              0x404060020000400840804004020060004000c00804004020420040000800c000,
              0x4402402000004080080440002002000040084080000442006000400080084400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x840004000,
              0x0200000040008000040000204000000048000000400200000000008000040000,
              0x2000000040080000400002004000000080000400002000000000480040000002,
              0x0000000040800004000020004000000800004000420000000000800044000020,
              0x0000000048000000000200004000008000040000600000000008000040000200,
              0x00000000c0000400002000004000480000000002000000000080000440002000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000000040000000000000000000000000,
              0x0000000000000000000000400000000000000000400000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000040000000000000000000000000000000000000000000000040,
              0x0000000000000000400000000000000000000000400000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x400000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000400000000000000000000000000000
            ]⟩,
        ⟨5,
          freelyPackedNat%[
              0x400000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000400000000000000000000000000000000000000000
            ]⟩,
        ⟨6,
          freelyPackedNat%[
              0x40000000,
              4 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨7,
          freelyPackedNat%[
              0x4000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 1 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group03Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group03RowsChunk1 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -1, -2, -3, 5, 1, 10⟩, 39610,
      ![![1, 0, 0, 38], ![0, 1, 0, 55], ![0, 0, 1, 8], ![0, 0, 0, 68]], 356490,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (1, 2),
        (3, 0), (-1, 2), (3, 1), (2, 2), (-3, 1), (-2, 2), (3, 2), (4, 0), (4, 1), (0, 3),
        (1, 3), (-3, 2), (-4, 1), (-1, 3), (2, 3), (-2, 3), (3, 3), (5, 1), (-4, 3),
        (-6, 1)],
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
              0xc24004024020c00000804824404060024800404840824004420060804004c008,
              0x20004020420840004800c24000024020c0000480482440406002480040484082,
              0x4000420060804004c00824004020420840004800c24004024020c00000804824,
              0x404060024800404840824004420060804000c00820004020420840004800c240,
              0x00024020c00004804820404060024800404840824004420060804004c0082400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x400000000000440000000000000000000000000000000000000000000000,
              0x0400000000000000000000004400000000004000000000000000000000000000,
              0x0004000000000000000000000000000000000000000040000000000044000000,
              0x0000000000000000000000000000000000040000040000000000000000000000,
              0x4400000000004000000400000000000000000000000000000000000000000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000040000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000400000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000004000
            ]⟩]⟩

/-- Chunk 2 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group03Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group03RowsChunk2 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -1, -2, -1, 5, -3, 10⟩, 40154,
      ![![1, 0, 0, 50], ![0, 1, 0, 33], ![0, 0, 1, 32], ![0, 0, 0, 68]], 361386,
      [(0, 0), (1, 0), (1, 1), (0, 1), (2, 0), (-1, 1), (2, 1), (-2, 1), (1, 2), (3, 1),
        (0, 2), (3, 0), (2, 2), (-1, 2), (3, 2), (-3, 1), (4, 1), (4, 0), (-2, 2), (4, 2),
        (1, 3), (2, 3), (0, 3), (3, 3), (-4, 1), (5, 1), (-1, 3), (4, 3)],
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
              0xc24044024020800040804824404060024800004840824004020060804000c008,
              0x60004020420840004800c2404002402080004480482040406002480000484082,
              0x4004020060804004c00864004020420840004800c24044024020800040804824,
              0x404060024800004840824004020060804004c00860004020420840004800c240,
              0x40024020800044804824404060024800004840824000020060804004c0086400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x4000040000000000000000000000000000004000000000040000,
              0x0400000000000000000000000400000040000000000400000000000000000000,
              0x0000400000000000000000000000000000000000000000000000400004000000,
              0x0000000000000000000000004000000000000000040000000000000000000000,
              0x0400000040000000000000000000000000000000000440000000000000000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000040000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000004000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000040000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 3 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group03Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group03RowsChunk3 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, -2, -1, 5, 0, 10⟩, 40426,
      ![![1, 0, 0, 74], ![0, 1, 0, 23], ![0, 0, 1, 12], ![0, 0, 0, 68]], 363834,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (1, 2),
        (3, 0), (-1, 2), (3, 1), (2, 2), (-3, 1), (-2, 2), (3, 2), (4, 0), (4, 1), (0, 3),
        (1, 3), (-4, 1), (2, 3), (-1, 3), (3, 3), (-2, 3), (-5, 1)],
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
              0xc24040024020c00044804820404020024800404840824004420020804004c008,
              0x24004020420840004800c24044024020c0004080482440402002480040484082,
              0x4004420020804004c00820004020420840004800c24040024020c00044804824,
              0x404020024800404840824000420020804004c00824004020420840004800c240,
              0x44024020c00040804824404020024800404840824004420020804000c0082000
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40000000000000000040000400000000000000000000000400000000000,
              0x0000000000000000000000000000000000000400000000004000000000000000,
              0x0000000040000000000004000000000000000000000004000000000000000000,
              0x0000400000000000000000040000400000000000000000000000000000000000,
              0x0000000000000400000000004000000000000000000000004000000400000400
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000040000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000400000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000004000
            ]⟩]⟩

/-- Chunk 4 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group03Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group03RowsChunk4 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, -2, -1, 5, 1, 10⟩, 40970,
      ![![1, 0, 0, 70], ![0, 1, 0, 19], ![0, 0, 1, 4], ![0, 0, 0, 68]], 368730,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (1, 2),
        (3, 0), (-1, 2), (3, 1), (-3, 1), (2, 2), (-2, 2), (4, 0), (3, 2), (4, 1),
        (-3, 2), (-4, 1), (0, 3), (1, 3), (-1, 3), (2, 3), (-2, 3), (5, 0), (5, 1),
        (3, 3)],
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
              0x8240400240208000448048244040600248004048408240004200608040048008,
              0x6400402042084000480082404402402080004080482440406002480040484082,
              0x4004420060804000800860004020420840004800824040024020800044804820,
              0x4040600248004048408240044200608040048008640040204208400048008240,
              0x4402402080004080482440406002480040484082400442006080400480086000
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x4000040000004000000000000000000000000000000000040000000000000000,
              0x0000000000000000000040000000000040000400000000000000000000000000,
              0x0000000000000004000004000000000000000000400004000000400000000004,
              0x0000000000000000000000000000000000000000000000000000000000004000,
              0x0000000040000400000000000000000000000000000000000000000000000400
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000400000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000004000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000040000000
            ]⟩]⟩

/-- Chunk 5 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group03Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group03RowsChunk5 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -1, -2, 0, 5, -3, 10⟩, 10438,
      ![![1, 0, 0, 24], ![0, 1, 0, 7], ![0, 0, 1, 14], ![0, 0, 0, 34]], 375768,
      [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (-1, 1), (2, 1), (-2, 1), (1, 2), (3, 1),
        (0, 2), (3, 0), (2, 2), (-1, 2), (3, 2), (-3, 1), (4, 1), (4, 0), (-2, 2), (4, 2),
        (1, 3), (2, 3), (0, 3), (-4, 1), (3, 3), (5, 1), (-3, 2), (5, 0), (5, 2), (4, 3),
        (-2, 3), (-5, 1), (-4, 2), (5, 3), (6, 1), (2, 4), (1, 4), (6, 0), (3, 4), (0, 4),
        (-1, 4)],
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
              0x20420840004800,
              0x824044024020c00004804824404020020800400840824004020020804004c008,
              0x24004020420840000800c2004402402080004480482440002002480040484082,
              0x0004420020804004800824004020420800004800c24044020020c00044804824,
              0x004020024800400800824004420020800004c00824004020020840004800c200,
              0x04024020c00044800824400020024800004840824004420020804004c0082400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x4000000000000000,
              0x4000000000000000000000000000400040000000000000004000400000000000,
              0x0000000000000000400000000000000040000000000000004000000000000000,
              0x4000000040000000400000000000000040000000000000004000000000000000,
              0x4000400000000000400000000000400040000000000000004000000000000000,
              0x0000000000000000400000004000000040000000000000004000000000000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000000000000000000040000000000000000000000000,
              0x4000000000000000000000400000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000040000000000000000000000000400000000000000000000040,
              0x4000000000000000000000000000000000000000000000000000000000004000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x400000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000400000000000000000000000000000000000000000
            ]⟩,
        ⟨6,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 6 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group03Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group03RowsChunk6 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -1, -2, -1, 5, -2, 10⟩, 42058,
      ![![1, 0, 0, 46], ![0, 1, 0, 29], ![0, 0, 1, 24], ![0, 0, 0, 68]], 378522,
      [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (-1, 1), (2, 1), (-2, 1), (1, 2), (3, 1),
        (0, 2), (3, 0), (2, 2), (-1, 2), (-3, 1), (3, 2), (4, 1), (4, 0), (1, 3), (4, 2),
        (2, 3), (0, 3), (-4, 1), (3, 3), (-1, 3), (5, 1), (4, 3), (-2, 3), (-5, 1),
        (6, 1)],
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
              0x4020420800004800,
              0xc24040024020c00044804824404060024800404800824000420060804004c008,
              0x24004020420800004800c24044024020c0004080482440406002480040480082,
              0x4004420060804000c00820004020420800004800c24040024020c00044804820,
              0x404060024800404800824004420060804004c00824004020420800004800c240,
              0x44024020c00040804824404060024800404800824004420060804004c0082000
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40000000,
              0x0000040000000000000000000000000000000000400000040000000000000000,
              0x0000000000004000000000000000000000000400000000000000000000004000,
              0x0000000000000004000004000000000040000000000004000000000000000004,
              0x0000000000000000400000000000000000000000000000000000400000000000,
              0x0000000000000400000000000000000000004000000000000000000000000400
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000040000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000400000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000004000
            ]⟩]⟩

/-- Chunk 7 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group03Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group03RowsChunk7 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -1, -2, 0, 5, -2, 10⟩, 10846,
      ![![1, 0, 0, 22], ![0, 1, 0, 5], ![0, 0, 1, 10], ![0, 0, 0, 34]], 390456,
      [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (-1, 1), (2, 1), (-2, 1), (0, 2), (1, 2),
        (3, 1), (2, 2), (-1, 2), (-3, 1), (3, 2), (-2, 2), (4, 0), (4, 1), (1, 3), (4, 2),
        (-4, 1), (2, 3), (-3, 2), (-1, 3), (3, 3), (5, 0), (-2, 3), (5, 2), (4, 3),
        (-4, 2), (-5, 1), (6, 1), (1, 4), (2, 4), (0, 4), (5, 3), (6, 2), (3, 4), (-5, 2),
        (-6, 1), (7, 0), (8, 2)],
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
              0x824004020020c00004804824000060020800404800824004020020800004c008,
              0x24004020020800000800c2400402402080004480082440402002480000084082,
              0x0004420020804004800864000020420800004800820004020020c00004804824,
              0x004060020800404800824004020020800004c00824004020020800000800c240,
              0x0402402080004480082440402002480000484082000442002080400480086400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x4000000000000000,
              0x4000400040000000000000004000000040000000400000004000400040000000,
              0x4000000040000000400000004000000040000000400000000000000040000000,
              0x4000000040000000400000004000000000000000400040004000000000000000,
              0x4000000040000000400000004000400040000000400000004000000040000000,
              0x4000000040000000400000000000000040000000400000004000000040000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000,
              0x0000000000000000400000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000004000000000400000,
              0x0000000000000000000000000000000040000000004000000000000040000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000004000000000000000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000,
              4 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨6,
          freelyPackedNat%[
              0x4000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000400000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group03Rows :
    Fin 8 → SplitPrimeWindowRow :=
  ![splitPrime26Depth64D3D7AllMaskWindowR1024Group03RowsChunk0,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group03RowsChunk1,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group03RowsChunk2,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group03RowsChunk3,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group03RowsChunk4,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group03RowsChunk5,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group03RowsChunk6,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group03RowsChunk7]

private def splitPrime26Depth64D3D7AllMaskWindowR1024Group03Index : Fin 8 → Fin 236 :=
  ![203, 204, 206, 207, 209, 214, 216, 221]

private theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group03Valid :
    ∀ i,
      (splitPrime26Depth64D3D7AllMaskWindowR1024Group03Rows i).check
          (candidate26FullUpgradeQuadTarget
            (splitPrime26Depth64D3D7AllMaskWindowR1024Group03Index i))
          candidate26FullSeedMatrix 1344 splitPrime26Depth64D3D7AllMaskRequired
          splitPrime26Depth64D3D7AllMaskDoubled sharedBinaryWindowBasisR1024 false =
        true :=
  by decide +kernel

private theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group03Guard (n : ℕ)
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

private theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group03Rep (i : Fin 8) (n : ℕ)
    (hs : Squarefree n) (hz : false = true → n % 16 = 14) (he : n ∉ critical) :
    Represents
      (candidate26FullUpgradeQuadTarget
          (splitPrime26Depth64D3D7AllMaskWindowR1024Group03Index i)).toQuadraticForm'
      n :=
  SplitPrimeWindowRow.represents splitPrime26Depth64D3D7
    splitPrime26Depth64D3D7AllMaskRequired splitPrime26Depth64D3D7AllMaskDoubled false
    splitPrime26Depth64D3D7AllMaskWindowR1024Group03Guard
    splitPrime26Depth64D3D7AllMaskValues sharedBinaryWindowBasisR1024
    (splitPrime26Depth64D3D7AllMaskWindowR1024Group03Rows i)
    (splitPrime26Depth64D3D7AllMaskWindowR1024Group03Valid i) hs hz he

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group03At203 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 203).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group03Rep 0 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group03At204 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 204).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group03Rep 1 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group03At206 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 206).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group03Rep 2 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group03At207 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 207).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group03Rep 3 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group03At209 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 209).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group03Rep 4 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group03At214 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 214).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group03Rep 5 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group03At216 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 216).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group03Rep 6 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group03At221 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 221).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group03Rep 7 n hs (by simp) he)
    hc f hf

end Freely290
