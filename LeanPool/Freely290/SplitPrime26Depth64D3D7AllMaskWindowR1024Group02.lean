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

/-! # Split prime 26 depth 64 d3 d7 all mask window r1024 group 02

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- Chunk 0 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group02Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group02RowsChunk0 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, -2, 0, 5, 1, 10⟩, 8942,
      ![![1, 0, 0, 52], ![0, 1, 0, 1], ![0, 0, 1, 2], ![0, 0, 0, 34]], 321912,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (1, 2),
        (-1, 2), (3, 0), (3, 1), (2, 2), (-3, 1), (-2, 2), (3, 2), (4, 0), (0, 3), (1, 3),
        (-3, 2), (4, 1), (-1, 3), (-4, 1), (2, 3), (-2, 3), (4, 2), (-4, 2), (3, 3),
        (5, 0), (-3, 3), (-5, 1), (0, 4), (1, 4), (-1, 4), (4, 3), (5, 2), (2, 4),
        (-5, 2), (6, 0), (6, 1), (-3, 4)],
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
              0xc240040240208000448008240040200248000008408200040200208040048008,
              0x64000020420800004800820044020020c0000480482400406002080040480082,
              0x4004020060800004800824004020020840000800c24004024020800044800824,
              0x0040200248000048408200040200208040048008640000204208000048008240,
              0x44020020c0000480482400006002080040480082400402006080000480082400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x4000,
              0x0000400000004000000040004000400000004000000040000000400000004000,
              0x0000400000004000000000000000400000004000000040000000400000004000,
              0x0000000000004000400040000000000000004000000040000000400000004000,
              0x4000400000004000000040000000400000004000000040000000400000000000,
              0x0000400000004000000040000000400000004000000000000000400040004000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000000000,
              0x0000000000000000000000000000000000000040000000000000000000000000,
              0x0000000000000000000040400000000000000000000000000000000000000000,
              0x0000400000000000000000000000400000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000004000,
              0x0000000000000000000000000000000000000000000040000000000000000000
            ]⟩,
        ⟨4, 0x400000000000000000000000000000000000000000⟩,
        ⟨6,
          freelyPackedNat%[
              0x4000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000004000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 1 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group02Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group02RowsChunk1 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, -2, -3, 5, 2, 10⟩, 36346,
      ![![1, 0, 0, 70], ![0, 1, 0, 53], ![0, 0, 1, 4], ![0, 0, 0, 68]], 327114,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (1, 2),
        (-1, 2), (3, 0), (3, 1), (2, 2), (-3, 1), (-2, 2), (3, 2), (4, 0), (0, 3),
        (-3, 2), (4, 1), (1, 3), (-1, 3), (-4, 1), (2, 3), (-2, 3), (3, 3), (5, 1),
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
              0x4020420800004800,
              0xc24044024020c00040804824404060024800404800824004420060804004c008,
              0x20004020420800004800c24040024020c0004480482440406002480040480082,
              0x4000420060804004c00824004020420800004800c24044024020c00040804824,
              0x404060024800404800824004420060804000c00820004020420800004800c240,
              0x40024020c00044804820404060024800404800824004420060804004c0082400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40000000,
              0x0000000000000000040000000000000000000000400000000000000000000000,
              0x0400000000004000000000000400000000000000000000000000000000004000,
              0x0004000000000000000000000000000040000000000000000000000004000000,
              0x0000000000000000400000000000000000040000040000000000400000000000,
              0x0400000000000000000400000000000000004000000000000000000000000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000040000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000400000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000004000
            ]⟩]⟩

/-- Chunk 2 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group02Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group02RowsChunk2 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, -2, -2, 5, -1, 10⟩, 9214,
      ![![1, 0, 0, 40], ![0, 1, 0, 23], ![0, 0, 1, 12], ![0, 0, 0, 34]], 331704,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (1, 2), (0, 2),
        (3, 1), (2, 2), (3, 0), (-1, 2), (3, 2), (-3, 1), (-2, 2), (4, 1), (4, 0), (1, 3),
        (2, 3), (0, 3), (4, 2), (3, 3), (-4, 1), (-1, 3), (-3, 2), (5, 1), (5, 0), (4, 3),
        (5, 2), (-4, 2), (2, 4), (1, 4), (0, 4), (5, 3), (3, 4), (6, 2), (-5, 2)],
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
              0x820044020020c00004804824004060020800404800824004020060800004c008,
              0x24004020020800000800c2400402402080004480082440402002480000480082,
              0x0004420020804004800824000020420800004800824044020020c00004804824,
              0x000060020800404800824004020060800004c00824004020020800000800c240,
              0x0402402080004480082440402002480000080082000442002080400480082400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x4000000040000000,
              0x4000000040000000400000004000000040000000400000004000000040000000,
              0x0000000040004000400000004000000040000000400000000000000040004000,
              0x4000000000000000400000004000000040000000400000004000000040000000,
              0x4000000040000000400000004000000040000000000000004000400040000000,
              0x4000000040000000400000000000000040004000400000000000000040000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000000000000000000000000000000000004000000000000000,
              0x0000000040000000000000000000000000000000000000000000000000000000,
              0x0040000000000000000000000000000000000000400000000000000000000000,
              0x0000000000000000000000004000000000400000000000004000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000000000000000000000000000,
              4 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨6,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000004000
            ]⟩]⟩

/-- Chunk 3 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group02Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group02RowsChunk3 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -1, -2, -3, 5, -1, 10⟩, 37434,
      ![![1, 0, 0, 46], ![0, 1, 0, 63], ![0, 0, 1, 24], ![0, 0, 0, 68]], 336906,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (1, 2), (0, 2),
        (3, 1), (3, 0), (2, 2), (-1, 2), (3, 2), (-3, 1), (4, 1), (4, 0), (1, 3), (2, 3),
        (0, 3), (3, 3), (-4, 1), (-1, 3), (5, 1), (2, 4)],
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
              0xc20044004020c000400008204040400248004040408200044000608000044008,
              0x60004000420840004000c20040004020c0004400082040404002480040404082,
              0x0000400060800004400860004000420840004000c20044004020c00040000820,
              0x404040024800404040820004400060800000400860004000420840004000c200,
              0x40004020c0004400082040404002480040404082000440006080000440086000
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x20000000000800,
              0x0000000200000000048040040000200000000008000040000200000000008000,
              0x0400002000000000080000000002000000000080400400002000000000080000,
              0x4000020000000000800004000020000000000800000000020000000004804004,
              0x0000200000000008000040000200000000048000040000200000000008000000,
              0x0002000000000080400400002000000000080000400002000000000080000400
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000000000000000000040000000,
              0x0000000000000000000000400400000000000000000000000000000000000000,
              0x0004000000004000000000000000000000000000004000000000000000000000,
              0x0000000000000000000000000000000040000000000000000000000000000040,
              0x0400000000000000000000000000000000000000000000000000400000000000
            ]⟩]⟩

/-- Chunk 4 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group02Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group02RowsChunk4 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, -2, -1, 5, -2, 10⟩, 37706,
      ![![1, 0, 0, 82], ![0, 1, 0, 31], ![0, 0, 1, 28], ![0, 0, 0, 68]], 339354,
      [(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (-1, 1), (2, 1), (-2, 1), (1, 2), (0, 2),
        (3, 1), (2, 2), (3, 0), (-1, 2), (3, 2), (-3, 1), (4, 1), (-2, 2), (4, 0), (1, 3),
        (2, 3), (0, 3), (3, 3), (-4, 1), (-1, 3), (5, 1), (4, 3)],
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
              0xc24040024020c000448048244040600248000048408240004200608040048008,
              0x64004020020840004800c24044024020c0004080482440406002480000484082,
              0x4004420060804000800860004020020840004800c24040024020c00044804820,
              0x404060024800004840824004420060804004800864004020020840004800c240,
              0x44024020c0004080482440406002480000484082400442006080400480086000
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x400000000000,
              0x0000040000000000000000000000000000000000000000040000000000004000,
              0x0000000040000000000000000000000000000400000000000000000000000000,
              0x0000000000000004400004000000400000000000000004000000000000000004,
              0x0000000000000000000000000000000000004000000000004000000000000000,
              0x0000000000000400000000000000000000000000000000000000000040000400
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000040000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000004000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000040000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 5 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group02Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group02RowsChunk5 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -1, -2, -3, 5, 0, 10⟩, 38794,
      ![![1, 0, 0, 42], ![0, 1, 0, 59], ![0, 0, 1, 16], ![0, 0, 0, 68]], 349146,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (1, 2),
        (3, 0), (3, 1), (-1, 2), (2, 2), (-3, 1), (-2, 2), (3, 2), (4, 0), (4, 1), (1, 3),
        (0, 3), (2, 3), (-3, 2), (-4, 1), (-1, 3), (3, 3), (5, 1), (-2, 3)],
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
              0xc24040024020c00004804824404060024800404800824000420020804004c008,
              0x64004020420840004800c24044024020c0000080482440406002480040480082,
              0x4004420020804000c00860004020420840004800c24040024020c00004804820,
              0x404060024800404800824004420020804004c00864004020420840004800c240,
              0x44024020c00000804824404060024800404800824004420020804004c0086000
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
              0x400000000000000000000000400000000000400000000000,
              0x0000000000000000000000000000000000004000000000000000000000004000,
              0x0000000040000000000000000000000000000000000000000000000040000000,
              0x0000000000000000400000000000400000000000000000000000000000000000,
              0x0000000000004000000000000000000000004000000000004000000000000000
            ]⟩]⟩

/-- Chunk 6 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group02Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group02RowsChunk6 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, -2, -2, 5, 1, 10⟩, 9758,
      ![![1, 0, 0, 36], ![0, 1, 0, 19], ![0, 0, 1, 4], ![0, 0, 0, 34]], 351288,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (1, 2),
        (3, 0), (-1, 2), (3, 1), (2, 2), (-3, 1), (-2, 2), (3, 2), (4, 0), (4, 1), (0, 3),
        (1, 3), (-3, 2), (-4, 1), (-1, 3), (2, 3), (4, 2), (-2, 3), (3, 3), (5, 0),
        (-4, 2), (5, 1), (-5, 1), (5, 2), (0, 4), (1, 4), (-1, 4), (-5, 2), (6, 0),
        (3, 4), (-3, 4), (-5, 4)],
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
              0x20020800004800,
              0x824044020020800004804824000060020800404800824004020060800004c008,
              0x24004020020840000800c2400402402080004480082400402002480000084082,
              0x0004420020804004800864000020020800004800820044020020800004804824,
              0x004060020800404800824004020060800004c00824004020020840000800c240,
              0x0402402080004480082400402002480000484082000442002080400480086400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x4000000040000000,
              0x4000000040000000400000000000000040000000400000004000000040000000,
              0x4000000000000000400000004000000000000000400000004000000040000000,
              0x4000000040000000400000004000000040000000400000004000000040000000,
              0x0000000040000000400000004000000040000000400000000000000040000000,
              0x4000000000000000400000004000000040000000400000004000000040000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000000000000000000000000000,
              0x0000000040000000000000000000000040000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x4000000000000000000000000000000000000000000000004000000000000000,
              0x0000000040000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000400000,
              0x0000000000000000000000000000000000000000004000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨6,
          freelyPackedNat%[
              0x400000000000,
              0x0000000000004000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000040000000000000000000,
              0x0000000000000000000000000000400000000000000000000000400000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000040000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 7 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group02Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group02RowsChunk7 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, -2, -1, 5, -1, 10⟩, 39338,
      ![![1, 0, 0, 78], ![0, 1, 0, 27], ![0, 0, 1, 20], ![0, 0, 0, 68]], 354042,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (1, 2), (0, 2),
        (3, 0), (3, 1), (2, 2), (-1, 2), (-3, 1), (3, 2), (-2, 2), (4, 1), (4, 0), (1, 3),
        (0, 3), (2, 3), (-4, 1), (-1, 3), (3, 3), (5, 1), (4, 3), (-5, 1)],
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
              0x824040024020c00044804820404060024800404840824004020060804004c008,
              0x64004020020840004800824044024020c0004080482440406002480040484082,
              0x4004020060804004c00860004020020840004800824040024020c00044804824,
              0x404060024800404840824000020060804004c008640040200208400048008240,
              0x44024020c00040804824404060024800404840824004020060804000c0086000
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x400000000000,
              0x0000040000000000000000040000000000000000000000004000000000000000,
              0x0000000040000000000000000000000000000400000000000000000000000000,
              0x0000400000000000000004000000400000000000000004000000000000000000,
              0x0000000000000000000000044000000000000000000000004000000000000000,
              0x0000000000000400000000000000000000000000000040000000000400000400
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000040000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000400000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000004000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩]⟩

private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group02Rows :
    Fin 8 → SplitPrimeWindowRow :=
  ![splitPrime26Depth64D3D7AllMaskWindowR1024Group02RowsChunk0,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group02RowsChunk1,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group02RowsChunk2,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group02RowsChunk3,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group02RowsChunk4,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group02RowsChunk5,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group02RowsChunk6,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group02RowsChunk7]

private def splitPrime26Depth64D3D7AllMaskWindowR1024Group02Index : Fin 8 → Fin 236 :=
  ![184, 187, 190, 194, 195, 197, 198, 201]

private theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group02Valid :
    ∀ i,
      (splitPrime26Depth64D3D7AllMaskWindowR1024Group02Rows i).check
          (candidate26FullUpgradeQuadTarget
            (splitPrime26Depth64D3D7AllMaskWindowR1024Group02Index i))
          candidate26FullSeedMatrix 1344 splitPrime26Depth64D3D7AllMaskRequired
          splitPrime26Depth64D3D7AllMaskDoubled sharedBinaryWindowBasisR1024 false =
        true :=
  by decide +kernel

private theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group02Guard (n : ℕ)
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

private theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group02Rep (i : Fin 8) (n : ℕ)
    (hs : Squarefree n) (hz : false = true → n % 16 = 14) (he : n ∉ critical) :
    Represents
      (candidate26FullUpgradeQuadTarget
          (splitPrime26Depth64D3D7AllMaskWindowR1024Group02Index i)).toQuadraticForm'
      n :=
  SplitPrimeWindowRow.represents splitPrime26Depth64D3D7
    splitPrime26Depth64D3D7AllMaskRequired splitPrime26Depth64D3D7AllMaskDoubled false
    splitPrime26Depth64D3D7AllMaskWindowR1024Group02Guard
    splitPrime26Depth64D3D7AllMaskValues sharedBinaryWindowBasisR1024
    (splitPrime26Depth64D3D7AllMaskWindowR1024Group02Rows i)
    (splitPrime26Depth64D3D7AllMaskWindowR1024Group02Valid i) hs hz he

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group02At184 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 184).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group02Rep 0 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group02At187 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 187).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group02Rep 1 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group02At190 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 190).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group02Rep 2 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group02At194 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 194).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group02Rep 3 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group02At195 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 195).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group02Rep 4 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group02At197 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 197).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group02Rep 5 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group02At198 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 198).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group02Rep 6 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group02At201 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 201).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group02Rep 7 n hs (by simp) he)
    hc f hf

end Freely290
