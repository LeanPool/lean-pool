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

/-! # Split prime 26 depth 64 d3 d7 all mask window r1024 group 01

Integer data and soundness lemmas for the quadratic-form representation checks.
-/

@[expose] public section
namespace Freely290

/-- Chunk 0 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group01Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group01RowsChunk0 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, -2, -1, 5, -1, 10⟩, 32810,
      ![![1, 0, 0, 114], ![0, 1, 0, 29], ![0, 0, 1, 24], ![0, 0, 0, 68]], 295290,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (1, 2), (0, 2), (-2, 1),
        (2, 2), (3, 1), (3, 0), (-1, 2), (3, 2), (-3, 1), (-2, 2), (1, 3), (4, 1), (4, 0),
        (2, 3), (0, 3), (3, 3), (-1, 3), (-4, 1), (5, 1), (4, 3), (-2, 3), (2, 4),
        (-5, 1)],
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
              0x824040024020c00044804820004060024800004840824004420060804004c008,
              0x64004020420840004800824044024020c0004080482400406002480000484082,
              0x4004420060804004c00860004020420840004800824040024020c00044804824,
              0x004060024800004840824000420060804004c008640040204208400048008240,
              0x44024020c00040804824004060024800004840824004420060804000c0086000
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x4000040000000000000000044000000000000000000000000000000000000000,
              0x0000000000000000000040000000000000000400000040000000000000000000,
              0x0000000000000000000004000000000000000000400004000000000000000000,
              0x4000000000000000000000040000000000000000000000000000000000004000,
              0x0000000000000400000040000000000000000000000000000000000400000400
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000040000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000004000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000040000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 1 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group01Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group01RowsChunk1 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, -2, -3, 5, -1, 10⟩, 33082,
      ![![1, 0, 0, 82], ![0, 1, 0, 65], ![0, 0, 1, 28], ![0, 0, 0, 68]], 297738,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (1, 2), (-2, 1), (0, 2),
        (2, 2), (3, 1), (3, 0), (-1, 2), (3, 2), (-3, 1), (4, 1), (-2, 2), (1, 3), (2, 3),
        (4, 0), (0, 3), (3, 3), (-1, 3), (-4, 1), (4, 3), (5, 1), (5, 3), (6, 3)],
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
              0xc24044024020c00000804824404060024800404800824004420020804004c008,
              0x60004020420840004800c24040024020c0000480482440406002480040480082,
              0x4000420020804004c00864004020420840004800c24044024020c00000804824,
              0x404060024800404800824004420020804000c00860004020420840004800c240,
              0x40024020c00004804820404060024800404800824004420020804004c0086400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000000000000,
              0x0400000000000000000000000400000000000000000000000000000000000000,
              0x0004000000000000000000000000000000000000000000000000000004000000,
              0x0000000000000000000000000000000000040000040000000000000000000000,
              0x0400000000000000000400000000000000000000000000000000000000000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000000000000000000000400000000000400000000000,
              0x0000000000000000000000000000000000004000000000000000000000004000,
              0x0000000040000000000000000000000000000000000000000000000040000000,
              0x0000000000000000400000000000400000000000000000000000000000000000,
              0x0000000000004000000000000000000000004000000000004000000000000000
            ]⟩]⟩

/-- Chunk 2 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group01Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group01RowsChunk2 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -1, -2, 0, 5, -6, 10⟩, 8398,
      ![![1, 0, 0, 30], ![0, 1, 0, 13], ![0, 0, 1, 26], ![0, 0, 0, 34]], 302328,
      [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (-1, 1), (3, 1), (2, 2), (1, 2),
        (0, 2), (3, 0), (-2, 1), (4, 1), (4, 2), (-1, 2), (2, 3), (4, 0), (-3, 1), (1, 3),
        (4, 3), (5, 2), (-2, 2), (5, 1), (0, 3), (5, 3), (-4, 1), (5, 0), (6, 2), (-3, 2),
        (4, 4), (2, 4), (6, 1), (5, 4), (1, 4), (-5, 1), (6, 0), (0, 4), (7, 2), (-4, 2),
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
              0x4020020800000800,
              0xc240040240208000048008244040200248000048408200044200208040048008,
              0x64000020420800004800824044020020c0000480482400002002080040480082,
              0x4004020060800004c00824004020020800000800c24004024020800004800824,
              0x4040200248000008408200044200208040048008640000204208000048008200,
              0x44020020c00004804824004020020800404800824004020060800004c0082400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x400040004000,
              0x0000000000004000400040000000000000004000000040000000400000004000,
              0x0000400000004000000040000000400000004000000040000000400000000000,
              0x0000400000004000000040000000400040004000000000000000400040004000,
              0x0000000000004000000040000000400000004000000040000000400000004000,
              0x0000400000004000000040000000400000000000000040000000400000004000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000000000000000000000400000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000400000000000004000,
              0x0000000000000000000000000000000000000000000040000000000000000000,
              0x0000400000000000000000000000000000000000000000000000000000000040,
              0x0000000000000000000000000000000000004000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨6,
          freelyPackedNat%[
              0x4000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000004000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 3 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group01Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group01RowsChunk3 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, -2, 0, 5, -1, 10⟩, 8534,
      ![![1, 0, 0, 56], ![0, 1, 0, 5], ![0, 0, 1, 10], ![0, 0, 0, 34]], 307224,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (1, 2),
        (2, 2), (3, 1), (3, 0), (-1, 2), (-3, 1), (3, 2), (-2, 2), (4, 1), (1, 3), (4, 0),
        (0, 3), (2, 3), (4, 2), (-1, 3), (-3, 2), (3, 3), (-4, 1), (5, 1), (-2, 3),
        (5, 0), (4, 3), (5, 2), (-4, 2), (1, 4), (0, 4), (3, 4), (4, 4)],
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
              0x4020420840000800,
              0x8200440240208000448048240000200248000048408200044200608040048008,
              0x64004020420800004800824044020020c0004480482400406002480000080082,
              0x4004420060800004c00864004020020840004800820004024020c00044800824,
              0x000060024800004840824004420020804004c008640000204208400048008240,
              0x44024020c00004804824004060020800000840824004020060804004c0082400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x4000,
              0x4000000000004000000000004000400000000000000040000000000000000000,
              0x0000000000004000000040000000400000000000000040000000000000004000,
              0x0000000000004000000000000000000000000000400040000000000000004000,
              0x4000000000000000000000000000400000000000000040000000000000004000,
              0x0000000000004000000040000000400000000000000040000000000000004000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000000000000000000000004000000000000000000000004000,
              0x0000000000000000000000000000000000000000000000000000000040400000,
              0x0000000000000000000000000000400000000000004000000000000000000000,
              0x0000000000004000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000400000000000000000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x40000000000000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0040000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ]⟩,
        ⟨6, 0x40000000000000000000000000000000⟩]⟩

/-- Chunk 4 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group01Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group01RowsChunk4 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, -2, -1, 5, 0, 10⟩, 34170,
      ![![1, 0, 0, 110], ![0, 1, 0, 25], ![0, 0, 1, 16], ![0, 0, 0, 68]], 307530,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (1, 2),
        (-1, 2), (3, 0), (3, 1), (2, 2), (-3, 1), (-2, 2), (3, 2), (1, 3), (4, 0), (4, 1),
        (0, 3), (2, 3), (-1, 3), (-3, 2), (-4, 1), (3, 3), (-2, 3), (5, 1), (4, 3),
        (-3, 3)],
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
              0x40004020420040000800c0404002402040004080080440406002000040084080,
              0x4000420060004000c00844004020420040000800c04044024020400040800804,
              0x404060020000400840804004420060004000c00840004020420040000800c040,
              0x40024020400040800800404060020000400840804004420060004000c0084400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x800004000,
              0x0200000000008000040000200000000048000000000200000000008000040000,
              0x2000000000080000400002000400000080000400002000000000480000000002,
              0x0004000000800004000020000000000800004000020000000000800004000020,
              0x0000000048000000000200000000008000040000200000000008000040000200,
              0x0400000080000400002000000000480000000002000000000080000400002000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x40000000000000000040000000000000000000000000,
              0x0400000000000000000000000000000000000000400000000000000000400000,
              0x0000000000000000000000000000000000000000000000000000000000004000,
              0x0000000000000040000000000000000000000000040000000000000000000000,
              0x0000000000000000400400000000000000400000000000000000000000000000
            ]⟩]⟩

/-- Chunk 5 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group01Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group01RowsChunk5 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, -2, -3, 5, 0, 10⟩, 34714,
      ![![1, 0, 0, 78], ![0, 1, 0, 61], ![0, 0, 1, 20], ![0, 0, 0, 68]], 312426,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (1, 2), (0, 2),
        (2, 2), (3, 1), (3, 0), (-1, 2), (-3, 1), (3, 2), (-2, 2), (4, 1), (4, 0), (1, 3),
        (0, 3), (2, 3), (-1, 3), (-4, 1), (3, 3), (5, 1)],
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
              0xc24044024020c00040804824404020024800404840824004420020804000c008,
              0x20004020420840004800c24040024020c0004480482040402002480040484082,
              0x4004420020804004c00824004020420840004800c24044024020c00040804824,
              0x404020024800404840824004420020804004c00820004020420840004800c240,
              0x40024020c00044804824404020024800404840824000420020804004c0082400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40000000000400000000000000000000000400000040000,
              0x0400000000000000000000000400000000000000000400004000000000000000,
              0x0000000040000000000000000000000000000000000000000000000004000000,
              0x0000400000000000000000000000400000000000040000000000000000000000,
              0x0400000000000000000000004000000000000000000400004000000000000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x4000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000040000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000400000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000004000
            ]⟩]⟩

/-- Chunk 6 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group01Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group01RowsChunk6 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -3, -2, 0, 5, 0, 10⟩, 8806,
      ![![1, 0, 0, 54], ![0, 1, 0, 3], ![0, 0, 1, 6], ![0, 0, 0, 34]], 317016,
      [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (0, 2), (1, 2),
        (-1, 2), (2, 2), (3, 1), (-3, 1), (-2, 2), (3, 2), (4, 0), (1, 3), (0, 3), (2, 3),
        (-1, 3), (-3, 2), (-4, 1), (4, 2), (3, 3), (-2, 3), (5, 1), (5, 0), (-4, 2),
        (4, 3), (-5, 1), (1, 4), (0, 4), (2, 4), (-1, 4), (3, 4), (6, 1), (-2, 4),
        (-5, 2), (5, 3), (-4, 3), (6, 2), (4, 4)],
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
              0xc24044020020c00004804824004060024800400800824004420020800004c008,
              0x64004020020840004800c20004024020c0000480082440006002480000480082,
              0x4004420020804004c00864000020420840004800824044024020c00004804824,
              0x404060020800400800824004020020804004c00824004020420840000800c200,
              0x4402402080000480482440002002480040480082000442002080400480086400
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40000000,
              0x0000000040000000000000004000000000000000000000000000000040000000,
              0x0000000040000000000000004000000000000000400000000000000040000000,
              0x0000000000000000000000004000000000000000400000000000000000000000,
              2 × 0x0000000040000000000000004000000000000000400000000000000040000000
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000000000000000000000400000000000400000000000,
              0x0000000000000000000000000000000000004000000000000000000000000000,
              0x0000000040000000000000000000000000000000000000000000000040000000,
              0x0000000000000000400000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000004000000000004000000000000000
            ]⟩,
        ⟨4,
          freelyPackedNat%[
              0x40000000000000000000000000,
              0x0000000000000000000000400000000000000000000000400000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000040000000000000000000000000000000000000000000000040,
              0x0000000000000000000000400000000000000000000000000000000000000000
            ]⟩,
        ⟨6,
          freelyPackedNat%[
              0x4000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000400000000000000000000000000000000000,
              0x0000000000004000000000000000000000000000000000000000000000000000
            ]⟩]⟩

/-- Chunk 7 of the table `splitPrime26Depth64D3D7AllMaskWindowR1024Group01Rows`. -/
private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group01RowsChunk7 :
    SplitPrimeWindowRow :=
  ⟨⟨-1, -2, -2, -1, 5, -3, 10⟩, 35530,
      ![![1, 0, 0, 86], ![0, 1, 0, 35], ![0, 0, 1, 36], ![0, 0, 0, 68]], 319770,
      [(0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (2, 0), (-1, 1), (1, 2), (3, 1), (-2, 1),
        (2, 2), (0, 2), (3, 0), (3, 2), (-1, 2), (4, 1), (-3, 1), (4, 0), (4, 2), (2, 3),
        (-2, 2), (1, 3), (3, 3), (0, 3), (5, 1), (4, 3), (-4, 1), (-1, 3), (5, 3), (2, 4),
        (6, 1), (0, 4)],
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
              0xc24040024020c00004804824404020024800404840824000420060804004c008,
              0x64004020420800004800c24044024020c0000080482440402002480040484082,
              0x4004420060804000c00860004020420800004800c24040024020c00004804820,
              0x404020024800404840824004420060804004c00864004020420800004800c240,
              0x44024020c00000804824404020024800404840824004420060804004c0086000
            ]⟩,
        ⟨2,
          freelyPackedNat%[
              0x40000000,
              0x0000040000000000400000000000000000000000000000040000000000000000,
              0x0000000000004000000000000000000000004400000000000000000000000000,
              0x0000000000000004000004000000000040000000000004000000000040000004,
              0x0000000000000000000000000000000000000000000000000000400000000000,
              0x0000000000004400000000000000000000000000000000000000000000000400
            ]⟩,
        ⟨3,
          freelyPackedNat%[
              0x400000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000004000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000400000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000004000000000000000000000000000000000000000
            ]⟩]⟩

private noncomputable def splitPrime26Depth64D3D7AllMaskWindowR1024Group01Rows :
    Fin 8 → SplitPrimeWindowRow :=
  ![splitPrime26Depth64D3D7AllMaskWindowR1024Group01RowsChunk0,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group01RowsChunk1,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group01RowsChunk2,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group01RowsChunk3,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group01RowsChunk4,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group01RowsChunk5,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group01RowsChunk6,
    splitPrime26Depth64D3D7AllMaskWindowR1024Group01RowsChunk7]

private def splitPrime26Depth64D3D7AllMaskWindowR1024Group01Index : Fin 8 → Fin 236 :=
  ![169, 171, 173, 174, 175, 177, 181, 183]

private theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group01Valid :
    ∀ i,
      (splitPrime26Depth64D3D7AllMaskWindowR1024Group01Rows i).check
          (candidate26FullUpgradeQuadTarget
            (splitPrime26Depth64D3D7AllMaskWindowR1024Group01Index i))
          candidate26FullSeedMatrix 1344 splitPrime26Depth64D3D7AllMaskRequired
          splitPrime26Depth64D3D7AllMaskDoubled sharedBinaryWindowBasisR1024 false =
        true :=
  by decide +kernel

private theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group01Guard (n : ℕ)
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

private theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group01Rep (i : Fin 8) (n : ℕ)
    (hs : Squarefree n) (hz : false = true → n % 16 = 14) (he : n ∉ critical) :
    Represents
      (candidate26FullUpgradeQuadTarget
          (splitPrime26Depth64D3D7AllMaskWindowR1024Group01Index i)).toQuadraticForm'
      n :=
  SplitPrimeWindowRow.represents splitPrime26Depth64D3D7
    splitPrime26Depth64D3D7AllMaskRequired splitPrime26Depth64D3D7AllMaskDoubled false
    splitPrime26Depth64D3D7AllMaskWindowR1024Group01Guard
    splitPrime26Depth64D3D7AllMaskValues sharedBinaryWindowBasisR1024
    (splitPrime26Depth64D3D7AllMaskWindowR1024Group01Rows i)
    (splitPrime26Depth64D3D7AllMaskWindowR1024Group01Valid i) hs hz he

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group01At169 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 169).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group01Rep 0 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group01At171 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 171).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group01Rep 1 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group01At173 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 173).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group01Rep 2 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group01At174 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 174).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group01Rep 3 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group01At175 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 175).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group01Rep 4 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group01At177 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 177).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group01Rep 5 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group01At181 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 181).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group01Rep 6 n hs (by simp) he)
    hc f hf

theorem splitPrime26Depth64D3D7AllMaskWindowR1024Group01At183 {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate26FullUpgradeQuadTarget 183).toQuadraticForm') :
    Universal Q :=
  SplitPrimeWindowRow.universal_of_represents
    (fun n hs he ↦
      splitPrime26Depth64D3D7AllMaskWindowR1024Group01Rep 7 n hs (by simp) he)
    hc f hf

end Freely290
