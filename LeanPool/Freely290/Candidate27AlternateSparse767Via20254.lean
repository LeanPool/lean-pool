/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.PackedWordLiteral

public import LeanPool.Freely290.Candidate27UpgradeTargets
public import LeanPool.Freely290.CompactSquarefreeRows
public import LeanPool.Freely290.DetSeventyFourRadicalShiftMasks
public import LeanPool.Freely290.Candidate27RadicalWord40508D20254D4
public import LeanPool.Freely290.BitPlaneChunkedPeriodic
public import LeanPool.Freely290.Candidate27AlternateSparse767Via20254Batches000
public import LeanPool.Freely290.ChunkedRangeEmpty
public import LeanPool.Freely290.PackedNormResidueBlocks

/-! # Candidate 27 alternate sparse 767 via 20254

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

private def candidate27AlternateSparse767Via20254Code :
    OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (6, 15, 21)
private def candidate27AlternateSparse767Via20254Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix
        candidate27AlternateSparse767Via20254Code)
      40508 :=
  candidate27OrdinaryOption candidate27RadicalWord40508D20254D4Criterion (by decide) 875
    (by
      intro t w y hy
      exact
        candidate27_represents_of_even_adjugate_coset
          candidate27AlternateSparse767Via20254Code (d := 875) (by decide +kernel)
          (by decide +kernel) w y hy)

/-- Chunk 0 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk0 : ℕ :=
  packedWordAppend 10128
          (packedWordAppend 5064
            (packedWordAppend 2532
              freelyPackedNat%[
                  0xcccececcccceccccccccccccccceccceccccecccecccccccccccccccc,
                  0xecccecccccceccccccceccececcccceccccccccccccecccccccccccccecccecc,
                  0xcecccecccccccccccecceccccccccccccecceccceccecccccccccccccceecccc,
                  0xcccccececccccecccccccccceccccccccecccccccccccceeccccececcccceccc,
                  0xcecccccccccccccccccccccccecccecccceccceccccccccccccccecccceccccc,
                  0xececccccececccceccccccccccccccccceccccccceccccecccccecccecceeccc,
                  0xcccececceccccccccccccccceccecccccccccccccccceccccecccecccccceccc,
                  0xcccceccccccccccecccccccecccccccccccceeecccccceccccceccccecccccec,
                  0xecccccccccccceccccccccccceccccceccccccceccccececccccccceccccccce,
                  0xcecceccccccccccccccccccccecccccceccccececccecccccceecccccccccccc
                ]
              freelyPackedNat%[
                  0xccecccccccccceccccecccecccccccccccccccccceccccccccceccecc,
                  0xcceccccccccccccccccccceccccccccccceecccccececccccccccccccccecccc,
                  0xcccccccccceecccccceccccccccccecccccceccccccccccccccccecccccccece,
                  0xccecccccccccccccccccccecccccccecccccceccccccccccecccccecececcecc,
                  0xcccccccccccececcecccecceccccccccceccccecccccccccccceeccccecccccc,
                  0xcccccccceccceeccccccccccceccccccececcccccccccccccccececccccccccc,
                  0xeeecceccceccccecccececcccccceccccececccccccccceccccceccccccecccc,
                  0xccccccccccccccccccccccccccececcceccceccccccccccccecccccccccccccc,
                  0xcccceccecccccceccccccccccccccceccccccccccceccccceccccccccccccccc,
                  0xcccecccccccccccccceccccccecccccecccccccccecceccccccccceeeccceccc
                ])
            (packedWordAppend 2532
              freelyPackedNat%[
                  0xecccceccceccccccececcccccccccccecccccecccccececcccecccccc,
                  0xecccccccccccccccccccccccececcceccceccccccccececccceccccceccccccc,
                  0xececcccccccceccccccccceccccecccccccccceccecccccccccccccccccececc,
                  0xccecccccccecccceeccccecccccccecccccceccceccccccccccceeccccccccec,
                  0xcccccccecccccccccecccceccccceeccceccccccccceccececcccceccccccccc,
                  0xcccccccccceccccececcccccceccccccccccececcccccccecccccccececceccc,
                  0xecccccccccccceccccccccccccccceceeccccecccccccccccccccccceccccccc,
                  0xceccceecccccececcccceccccccccceececccccccccecceccecccecccccccccc,
                  0xccccceceeccccccccceeecccececcccceccccecccccccceccccccccccccccccc,
                  0xceccccecccccccccccccccccceccccccccccccecccccccececcecccecccccccc
                ]
              freelyPackedNat%[
                  0xcccccccccccccecccccccceecccceccccccccccecececccceccccccce,
                  0xcccececccccceccccccccccececcecccccccccccccceeccecccccccceccccccc,
                  0xcccccecccccccccceecccccceccccceccccecccccccecccccccccccceccccccc,
                  0xccccececcceccccccceccccecececccccecccccccccceccccccccecccccccccc,
                  0xcceccccccccecccccceceeccccccccccccccccccceccceccccccccccccceeccc,
                  0xceccccccccccccccccccececccccccccceeccceccceccccecccccccccceccecc,
                  0xcccccccecccccececccccccecccccccccccecccccccccceecccccceccccccecc,
                  0xcecccccceccccccccccccccceccccccccccececccccccccccccccccccccccccc,
                  0xccecccccceceecccccccccccccccececccccccccccccccccceeecccceccccccc,
                  0xcccccececcecccccccccccceececcecccecccceccccceccccececccccccecccc
                ]))
          (packedWordAppend 5064
            (packedWordAppend 2532
              freelyPackedNat%[
                  0xecccececccccccecccccccccceecccccccccceeccccccecccceccccce,
                  0xccccccceccccececcccccceccecccccccccecceccccccccccccccccecccccecc,
                  0xcccccccececcccceccccccccccccececccccccccccceccceeecccccceccccccc,
                  0xccccceccceccccccccccceceecceccccccccccccccccccccccecccccceccceec,
                  0xccececccccececcccccccccecccccccccccecccccccecccceccccccccccccecc,
                  0xccccccccccecccccecccccccecccceccccccecccccccccccccceecccccccccec,
                  0xcecccceccccccccccecccccccccccccccceccceeecccccceccccccccccecccce,
                  0xccccccccccccceeecccccccccccccccececcccececccccececceeccccecccccc,
                  0xcecccccceccccccecccccccccccccccccceccccccecccccccecccecccceccccc,
                  0xcecccccccccccccecccceccccccccccccccccccccceeccecccccceceeccccecc
                ]
              freelyPackedNat%[
                  0xccccccccecececccccccccccccccceecccccececcccceccccececcccc,
                  0xcccccccccceeeecceccceccccccccccccccccccccccceccccececccececcccce,
                  0xcccccccccccceccccccccccccecccccceccccccecccccccccceeccccccccccce,
                  0xcceccecccccccccecccccccccecccccccccccccceccceccccccccecccccccccc,
                  0xcccccccccccccccecccccccecccececccceccccccccccccccccccccccccccccc,
                  0xceeeecceccceccccccccececccceccccccceccccceeccccceccccccccccececc,
                  0xccccecccccccccceecccccccccccececcccccceccecccccccccecccccecceccc,
                  0xcccccceccccccecccccccccccccccccccccccccccceccccccccccccccccccece,
                  0xccccceecccccccecccceecccceccccccceccccececcccceccccccccceeeccccc,
                  0xccecccccccccceccccccccccccccecceeecccecccccccccccccccccccceccccc
                ])
            (packedWordAppend 2532
              freelyPackedNat%[
                  0xccccccecccccccecccceccccccccccccceccccccccecccccccceccccc,
                  0xccececcccccccceccccccccccccccceccecccccceccecccccccccccccccccccc,
                  0xccceeccccccceccceecccccccccccccccccccccccccceccccccccceececccccc,
                  0xccccceccceccccccccccccccccecceeeccceccccccccccccececcccccccccccc,
                  0xccccceccccccecccceccccceccceccecccccccececcecceccecccccccecccccc,
                  0xcceccecccccccccecccceeccecccccccceeccccccccccccccceccccccceccccc,
                  0xcccecccecccccccccccccceccccecccccececcccccccceceeccecccccccccccc,
                  0xececcccccceccccecccceeecccccecccccccecccceccccccccccccccccceeccc,
                  0xcccccccccccccccccceccceccccccecccceccecceccccccceccccccccccccccc,
                  0xcccccceccccecccecccccccceecccccccccccccccccccccccccccccccceccccc
                ]
              freelyPackedNat%[
                  0xecccccccccccceccccccccceecccccccccccceecccecccccccceccccc,
                  0xccccccceeccccececceeccccccecccccccccceccccccccccccccccccceeccccc,
                  0xcccccccccccceccccccecccccececccccccecccccccccccccccecccecceccccc,
                  0xccccecccccecceccccccececccccecccccccccccccceccccecccccccccccceec,
                  0xccccceccccccccccccccceeccccccccccceecccceccccccccccccececcccccee,
                  0xcccccceccececccececccccececcececcccccccccccccccceecccccceccccccc,
                  0xcccccccecccccccceccceccecceccecccccccccccccccceccccccccccccccccc,
                  0xeecceccccccecccccccccccccccccccccceccceeccccccceccceeecccccccccc,
                  0xcceccccccccceccecccccccccecceccccccccccceccccccccccececccccececc,
                  0xceecccecccccccccccccccccccccecccccccccceeccccccecccccceccceccccc
                ]))

/-- Chunk 1 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk1 : ℕ :=
  packedWordAppend 10124
          (packedWordAppend 5064
            (packedWordAppend 2532
              freelyPackedNat%[
                  0xcccccccecccecceccecceccccccccccccecccccceccccccccccccccee,
                  0xccccccccceccccccceccccccccccccececccecccccccceccceecccccececcccc,
                  0xccccccceccccceccccccccccceeccccccecccceccceccccccecccccccececcee,
                  0xccccecccccccececcececcccceeccccccccccecccccccecccccccccceccceccc,
                  0xccccccceccccecccccccccccccccecccccceccccccccccccecccceeccecccccc,
                  0xccccccccccccccccccccceccccccecccccccccccecccccccccccccceccccccec,
                  0xccecccccccccccceeeccccccccccccccccccccccecceccccececcecccccccccc,
                  0xcccccecccccccccceecccccccccccecccccccccccececcccccccccccccccccec,
                  0xeccecceccccccccccccccceccccccccccccccccecccceeccecccccccccccccce,
                  0xccccccccccececcccceeccccccccccccccccccececcccccccccececceececccc
                ]
              freelyPackedNat%[
                  0xccccceeeccccccceccccecccccccccccceecccceccccccecccccccccc,
                  0xcecccceccccccceccccccccccceeccccccccccccccccceccccccceccccecccec,
                  0xcecceccecccccccececceccceccccccccccccccccceccccccccccccceccccecc,
                  0xcccccccceccceccceecccccccecccccccccccceccccccccccecccceccecccccc,
                  0xccceeccccccccccccccccccccccccccecccccececcceecccccccccccececcccc,
                  0xccccccccccccccccceccccccccccccececccccccccceeccccecececcccccccec,
                  0xccccccccccccccccccccccccccccecccccecccccccccccecccccccccccccccce,
                  0xccceccceecccccccecccccccccceccccccccccccecccccececcccccccceccccc,
                  0xecccecccceccccceccccecceccccccecceeecccccecccccccccccccccccccecc,
                  0xcccccccccccccccccccccccecccecccccceeccccccececcecccccecccccccece
                ])
            (packedWordAppend 2532
              freelyPackedNat%[
                  0xcceccccccccccccccccecccceecceccccccccceccccecccccccccccce,
                  0xccccceeccccccceccccceccccececcccccccccccecceececcccccccccccccccc,
                  0xcceccccccccccecccceceeccccecccceeccccccccccccececccccccccceecccc,
                  0xccccccceccccccccccceccccccccccccecccccecececcecceccccccccccccecc,
                  0xcccccccecccccccccecccceccceccccccececcccccccccccccccccececcceccc,
                  0xcccccccccceccccccccccccccccccccecceececccccccccccccccecccccccccc,
                  0xccececccccceecccceccccecccccececccccccccccceccccceccccccccccceec,
                  0xccccceccccececcccccceccccccccececcccccceccccccccccecccceccccccec,
                  0xcccccccceccccccccecccccccccecccceccccccccccecccecccceccccccccccc,
                  0xececcccececcccceccccecccceeccccccccccccccecccccceccccccccecccccc
                ]
              freelyPackedNat%[
                  0xeceecccccceccccccccccccccccecccccceccccccecccccccccceeccc,
                  0xcccccccccccccccccceccceccccecececcccceccccccccccececcccccccceccc,
                  0xcccccceccccceccccccccceceecccccccccccccccecececcceecccccccccccce,
                  0xccccccccccccceccccececceececccccccccccecccecccccccccccceccccccec,
                  0xeecccccceccccccccececcccccccccececcccceeccccccccccecccccccecccce,
                  0xcecccccccecceecccceccceccecccccccccccccccccccccceccccccccccccccc,
                  0xcceeccccccccccceccccccccccccccccccececcceccccccccccccececccceccc,
                  0xccccecccccceccecceccccccccccececcecccecccccccccceccccececccccece,
                  0xccccccccccecccccccccceccccccceeccccccccccccccccccccccccccccccccc,
                  0xcccecccccececcccecccccccccccccececccccceccccccccccccecccceeccccc
                ]))
          (packedWordAppend 5060
            (packedWordAppend 2532
              freelyPackedNat%[
                  0xcccceccecccccccccccccccecececcccccccccccccccceecccccccccc,
                  0xcccccccececccecccccccccccececccccccccccceccccceccccecceccccecccc,
                  0xccecccecccccccccccceccccccceeccccccccccccccccccecccceccccceccccc,
                  0xcceccccccecccceccccceccccccccccccccccecceccccccccceccccecccccccc,
                  0xccececcccccccccccccccececccccceccccccceccceeccccccccccccccccccec,
                  0xecceeccccccccccccececceccccccccecccecccccceceecccceccccceccccece,
                  0xcccccccecccceccccceecccccccccccccccccceccccccccccecccecceeccccec,
                  0xcceccccccccccccccccecccccccccccecccccccccccccccccccccccccccceccc,
                  0xccccccccccccecececcceecccccccccccececccccccccccceccccececceccecc,
                  0xccccccceceecccccccccccecccececccccceccccccccccececccccccccccccec
                ]
              freelyPackedNat%[
                  0xccceccccceccccccccccccccccccccccccccccccecccecceecccceccc,
                  0xeccccccccecccccccccccceccccccccccccccccccccccccceccccccececcccce,
                  0xcccccccccceccceccceecccccccecccceccccccceccccceccccecccccccecccc,
                  0xcccccceeccceccccccccccccccecccceccccccccccccceccccececccccececce,
                  0xccccccccecccccccccccecccccceccccccccccccccccceeccccccececccccecc,
                  0xcccccccccccccecccecceccccccccceccccccccccccccccccccccceccccccccc,
                  0xcececcccceccccccccccccececccccceccccccccccececccececcccccccceece,
                  0xcccccccccccccccececccceccecccccccccececcccccccccceccccececccccee,
                  0xcccccccccceccccccccccccccecccccccecceecccccceccccccccccecccccccc,
                  0xcccceccceccecccccccccecccccccceccccccecccccccecccccccccccceccccc
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0xccccccccceccccecccccececcccceccccccecceecccccccccccececcc,
                  0xcccceccccecccececccccceecccccceccceecccecccccccecccccceccccceccc,
                  0xccccccccceccccccecccccceccceccceccecccccececccccccecceccccccccce,
                  0xcccccccccecccccccccecccccecccccccccccccccccccccccccccceccceccccc,
                  0xcccccccecccecccccceccccccceccccecccceeccccccccccccececcccccecccc,
                  0xecccececccccceeccccccccceecccccccccccccceccececcccccccccccccccce,
                  0xccccccccccccececcceccceccceccccecccccceccccccccccccccceccccccecc,
                  0xeccccccccccccccecccecccccccccccccccccccccccccecccecccccccccccccc,
                  0xccccccccceccccccceccccecccceccccccccccccececcccccceccccccccecccc,
                  0xccececccccececcececcccccccccccceccececcccccecccccccccccecccccccc
                ]
              freelyPackedNat%[
                  0xcccecccccccccecceecccceccccccccceccecccccccececcecccecce,
                  0xccccccccccccccceccecccccccccecccceccccccccccccececcccccccccccecc,
                  0xccccccccccecccccecccccceccccccccccccccccecccccccccccccecccececcc,
                  0xcecccccccccccccecccccccccccceccccececcccceecccccccccceeccccccccc,
                  0xcceccccceccceccecccccccccccceccecccccccccceccccecccecccccccccccc,
                  0xcccccecccccccccccceecccceccccccccccccecccccceccccccccccccccccccc,
                  0xcecccccecccccceccccccccccccccceccccceccccccccecccccecccceccccccc,
                  0xececcececccccecccccececceccccccceeccccccccccecccccccccccccceccce,
                  0xcccccccccccccccceccccccccecccccccecccccccceccecccccccccccccccecc,
                  0xecccccccceecccccccccccccccececcccceccccccccecccccecccceccccccccc
                ]))

/-- Chunk 2 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk2 : ℕ :=
  packedWordAppend 10124
          (packedWordAppend 5060
            (packedWordAppend 2532
              freelyPackedNat%[
                  0x200000000200022000000000000000000000000002000000000220200,
                  0x0000000002000200000000000000002002220000000000000000202000000000,
                  0x0000000002000000000002000002000200200000002020020020020000000200,
                  0x0000002000000000000200002200200000000220000000000000002000000020,
                  0x0000000200020000000000000020000200000202000000000002200200000000,
                  0x0000000000000020000200002220000020000000200002000000000000000000,
                  0x2000000000000000000000200020000002000020020020000000200000000000,
                  0x0000000000200002000000000000220000000000000000000000000000000020,
                  0x0000200000000000020000000000200000000000020000200000000200000000,
                  0x0000220000202002200000020000000000200000000000000000002200000000
                ]
              freelyPackedNat%[
                  0x20000020200000002000000000000000200020000,
                  0x0000000020000020020000002020000020000000000000020000200000000000,
                  0x0220000002000000000000000020000000000022000020000000000000000000,
                  0x0022000000200202000202000002020020200000000000000000020000002000,
                  0x0000000000020000000020002002002002000000000000000020000000000000,
                  0x0000020000000002000000000000000000000020002200000002000222000000,
                  0x0000002000000000000200000000000020000000000020000000000002000002,
                  0x0200022000200000000000000000000000000000000220000002000000200020,
                  0x0000000000020002002002002000000000000200000000000000000000022000,
                  0x0000002000000000000000000000020002000000002000220000020200000000
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20000020000000000022000000200002000000000000000000202,
                  0x0022000020000000202002020000020000000000000000000200000000000000,
                  0x2000000000020000200000000000000020000002000000000000200000200200,
                  0x0000000000000000000000000000000000000000000020000000000000020000,
                  0x0020002000000000000222000000000000000000000000020000202002000000,
                  0x0000000002000000000020000000000002000000000002020000000000000000,
                  0x0020200200200000000000000020000000000000000200002200000000000000,
                  0x0002000000000020000000220000000000000000000020000000000202002202,
                  0x0000000002220000000200002000000000000220000200000020000000000020,
                  0x0002000000020000000000022000000000000000000000000020000200020020
                ]
              freelyPackedNat%[
                  0x2002000000020200200020000000000000000000000000000000200,
                  0x0000000000000200020002000000002000000000000200000000002000020020,
                  0x0000000022000000000000000000000000002000002020002200000000000202,
                  0x0000000000000000000000000000000000020200000000002200002020200000,
                  0x0002000000000000000000000000000002000002000000000002000000000000,
                  0x0000200020002200000002000000000020000000000002000002020000000002,
                  0x0000020002000020000000000200200000020022200000200000000000000000,
                  0x0020000000000000000000000000200000000002200000020200200000200000,
                  0x0020200200000000000000002000022002000000000200000000000000000200,
                  0x0002000000002000002000000200000000000020002020000000000000000000
                ]))
          (packedWordAppend 5060
            (packedWordAppend 2532
              freelyPackedNat%[
                  0x200000000000000020220000200002200000000000020200000000002,
                  0x2000000000002000000000002000000000000200000202020020020000000000,
                  0x0020000000000000000000200000000200000020000000000000000000020200,
                  0x0200000000000002000000000000000000002002202000000000000000000000,
                  0x0000000000000000220000200002000002020000000000002000002000000000,
                  0x0022000000200002020000000200000000202000000020000000000200002000,
                  0x0000000000000200000000200000000020000000000000002000200002000000,
                  0x0000020200000020000020000200000200000000000000200000020000000000,
                  0x0000000220000002000000000000000020000002000000000000000002200000,
                  0x0000000000000000200020000202020000020000000000202000000000000000
                ]
              freelyPackedNat%[
                  0x20000020000000002022000000000000000200020002000000000,
                  0x0000200000000000002000020200220200000000000200020000000000000000,
                  0x0002022000000200000000002000000000020200000220000000000200000000,
                  0x0000202000000020022000020002002000000000000000000000020000000000,
                  0x0000000220000000000000000000000000000002020002000000000000202000,
                  0x0000000002000000200000200000000002020000002000000000020000002000,
                  0x0020200000000002000000000020000000200000000000000000000000000000,
                  0x0000000020000020200002000000000000020200000020000000000002000022,
                  0x0000000002002000000000000000200020000000000000000022000000000000,
                  0x0000020200020000000000020000000000000020000020000200200002000000
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x200020000000000002000000022000000000000000000200002000000,
                  0x0000000200000020000200000200000000000000002002000000000200002000,
                  0x0000000200000000000000000020200000020000000200022000000000000000,
                  0x0002020022000000000000202000000000002000200000000220000200000200,
                  0x0000200000002000020000020000000000000000000000000000000000200220,
                  0x0002000200000000000000002000000000002000000000000000000000000000,
                  0x0200000000000000020002000220000000000020200000000000020000202000,
                  0x0020000000000022000000000002000200000000200000000002020000000000,
                  0x0002000020000020000000000000000000000000000000000200220000200020,
                  0x0000000200000000000020000000000000000000000000200000020000000000
                ]
              freelyPackedNat%[
                  0x200020002200000002000020000000200000200002000000,
                  0x0200000000002000000000000000000020000200000000000002000000200000,
                  0x2020020000000020000000000020000000000000000000000002200000020200,
                  0x0002000000000000000200020000000000002000000000000000000000000000,
                  0x0000000202000002000000000000202000000200000000002020002020000000,
                  0x0022020000000000000000000000000200000000020200000000000200002020,
                  0x0000200000000000200000000000000200000002002200000020000000000200,
                  0x0000000000200020020000000002000000000000000200000000000000000000,
                  0x0000000000000002000020000000200000200000020022000000000000000000,
                  0x0002000020002020000002200000020002200000000000200000020000020000
                ]))

/-- Chunk 3 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk3 : ℕ :=
  packedWordAppend 10120
          (packedWordAppend 5060
            (packedWordAppend 2532
              freelyPackedNat%[
                  0x2000000000000020002000200200000202000000020020000,
                  0x0000020000000000000000000200000200000000000000000000000000002000,
                  0x2000000000000200020000000000000020000200002200000000000020200000,
                  0x0200002000000000000220000000002200000000000000200202000000000000,
                  0x0000000000000000002020002000200020000200000020000000000000002000,
                  0x0002002000000000000002000200000000000000000000000002000200000000,
                  0x0000000000000000000000020000200002000000000000000000000020000000,
                  0x0200000020200000202002020000000000000200202000000200000000000200,
                  0x0000000002000000000200220000200000000020020000000202002000200000,
                  0x0000000000000200000000000020000200000000000020200000000000020000
                ]
              freelyPackedNat%[
                  0x2000002000000200000000000000002000000000000020000,
                  0x0200002000000000000020000000000002000020200000220000000000220000,
                  0x0000000200000000020020000000000002002000000000020000200020000000,
                  0x0000000000000000000000002000020000000000002000000200000000000000,
                  0x0000002000002000000200000000000000000000000000000020000000000200,
                  0x0000020200202000002000002020020000000220000000000000000000000000,
                  0x2000200000000000000002000000002000000020000000020020000000000000,
                  0x0020000000000002000000000000000202000002000000002000002000020000,
                  0x0000000020200000200000000000000000002000020002000000000000000020,
                  0x0020000002000000020020200000200000000000020000000000000200000002
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x200000000000200200000000000020020002000000000000000002,
                  0x2000000000200000000000000000020000000000000000000002200002020000,
                  0x0200002000000000000000000000000000200002000000000000000000200002,
                  0x0000000200000202000020000000000000000000000000000002000002000200,
                  0x2200000020200200000000000000020020000000000000000200000000000000,
                  0x0200000002000000000020000000200000000000022200000020000020000200,
                  0x0002020000000000002000000000002000002000000020000202000000000000,
                  0x0000202002000000000000000000002000000000002020000000000220000000,
                  0x0000000200000000002000020002000000000000000000200000000020020000,
                  0x0000000000000000000020000000000022000000020000000000000002000000
                ]
              freelyPackedNat%[
                  0x20000002000000000020000002000000000000000000000,
                  0x0002020020000000000000000000000000000000000200000000002000002020,
                  0x2002000000000000020200200020020000000002000000000000000002200002,
                  0x0000000000000020002000000000000200000020200000000000000002020000,
                  0x0000002020020002000020002020000000200002020000000000200000200000,
                  0x0200000000000000000000000000000020200020002000000000000200000000,
                  0x0000000000200200000020000000000000002000000000002000000000000000,
                  0x0000000002000000000000002000000200000200000000000020000000000200,
                  0x0020002000020002000000202000000000000200000200000202000020000002,
                  0x0000000000000000000000020200000002000000002020000200000200000002
                ]))
          (packedWordAppend 5060
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20000000002000000000200000000000000020020000000000000000,
                  0x0202000000000000200002200002000000020000002000200000000000020000,
                  0x0000200000000200000000020000200000220002000000000200202000002000,
                  0x0000000000000000200002020000000200000000002020000000020000000202,
                  0x0020002000000000000200000000000000020020000200000000000000000020,
                  0x0000000200022000000020000020000000002202000000000000200000020000,
                  0x0000000000000220000000002220002020000020000200000000000000000000,
                  0x0000000200002000000000000000000200000000000020000000202002000200,
                  0x0000000000000000000000000000220000000000000002000200000000000020,
                  0x0020200000020000000000202000000000000000002200200000000200000000
                ]
              freelyPackedNat%[
                  0x2000000000022000000200000200002000000020000000000002,
                  0x0000000000020200020000000200002020200000200000000002000000002000,
                  0x0000000002000000000000000200200000000000000000002000200000000000,
                  0x0022000020000000000000000002020000000000220000000200002000000000,
                  0x0200200000000020000000200000002000000000002000000000002000000000,
                  0x0000200020000002000000000000000200000000002020000000000000000000,
                  0x0000000000000000202200000000000000020200000000000000000022200000,
                  0x0000000000002020000000000000002202002000200002000002000000200000,
                  0x0020000200020200000002000000000020000000000002000000200002000002,
                  0x0000000200002020000000200200000000020020000000000000000200000200
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20000000200000000000000200000000000020002220000002,
                  0x0000000000002000200000000000200200000000000000000000000002000000,
                  0x2000220000020000020200000000002000000000000000000000000200000000,
                  0x0000200000000000020000020000000200002000000200000000000000020000,
                  0x0000020020000200000000002000000000000000020002220000002000000000,
                  0x0200000000000000000022200000000000000020000000020000020200220000,
                  0x2000000020000002000000000000000000000000020000002000000020002000,
                  0x0200000020000000000000200002000000000000000000000020020000002022,
                  0x0000200000000002000200000000000000002200000202000002000020200000,
                  0x0000000000020200200020000000000000000000000020000202000002000002
                ]
              freelyPackedNat%[
                  0x20000000000002000000000000020000000000220000,
                  0x0000000200200200000000020000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000200020200002000000000000000000000,
                  0x0000000002222000000200000000002000000000000200000220000020000000,
                  0x0002020000000000000000022000000000002020000000200200000000020000,
                  0x0200200000000020000002000000000000000000000000000020000000000000,
                  0x0000020000000200000000200002200002000000020000202000002000000000,
                  0x0200000000200000000000000000000000002002220002000000000000000000,
                  0x0020000000000020000000200002000000000000020000000020000000020000,
                  0x0002020000000002000000000000000200000000020020000000000000000000
                ]))

/-- Chunk 4 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk4 : ℕ :=
  packedWordAppend 10128
          (packedWordAppend 5064
            (packedWordAppend 2532
              freelyPackedNat%[
                  0x202000020000000000000000020000000200002000002000200220000,
                  0x0020000200000000000000020020000000000000000000002000200000020000,
                  0x0002000000000020000000200000000000000200000020000020000200000202,
                  0x0000000000002000000000000000002000000020000202000000000000000020,
                  0x2002000000000000000000002000000200002000002000000220000000000000,
                  0x0200000000002000020002000000000000000000200000000020020000200000,
                  0x0000000000000020000000000000000002020000000000000002000000000000,
                  0x0022000000200000000002000000200000000000000000000000020200200000,
                  0x0000000000000020000000200000020000000000200000002000020000000000,
                  0x0002020000002002000000000000002000000000000020000200000000000000
                ]
              freelyPackedNat%[
                  0x200022000000000002000000200000000000000000020200000000000,
                  0x2200200020000200020200000002000020000000000002000000000000200000,
                  0x0000000000000000000000000202000200020000000000000000000000000000,
                  0x0002000000000200000000000000020000000000020000020000000000000000,
                  0x0020000000000000020000000000002000000000200200000000020200020002,
                  0x0000200000000002020000000000002000002000000020000200000020000000,
                  0x0000000000000000200000200020000000000200002000000000000020200000,
                  0x0000200000000000000200000000002002000000000000000002020000200000,
                  0x0000000020000200000002000000000020000000000022000000002000000000,
                  0x0000000002000020000022000000000000020020200000000000000000000000
                ])
            (packedWordAppend 2532
              freelyPackedNat%[
                  0x2000020000000002000000000020200000000000000002020020002,
                  0x0000000000000000000000000000200200002000000000000000000200000000,
                  0x0000020000020200000200000000022020000000002002002000200000000000,
                  0x0000202200000000022200020200000200000000000002000000000000000000,
                  0x2000020000000000000000000000000000000200000002020020000000000000,
                  0x0000000000002000000002200002000000000000202000000000000000020200,
                  0x0000200000000002020020000000000000022002000000002000000000000200,
                  0x0000000022000000200000200000000000020000000000000000000000002020,
                  0x0020000000200000020000000200000000002000000002000000000000200000,
                  0x0002000000202200000000000000000002000200000000000000200002000000
                ]
              freelyPackedNat%[
                  0x202000000000002000200020000000000000002002000,
                  0x0000002000000020000000200000000000200000000002000000020000002000,
                  0x2000000200000000000000020000000000202000000000000000000000000000,
                  0x0200000020020000000000000000020000000000000000002220000200000000,
                  0x0000200002000000000000220200200020000200000200002020000000200002,
                  0x0002020000000200000000000200000000002200000020000200000200000002,
                  0x0000202000000020000000000002002000000000000000000000020000000002,
                  0x0000000200000000000020200000000000000002220000002000000000000000,
                  0x0200000000000202200200000000000000000000002000000000022000202000,
                  0x0020200000000000000000000002000000020000200000000000020000000000
                ]))
          (packedWordAppend 5064
            (packedWordAppend 2532
              freelyPackedNat%[
                  0x2000002000000020000000000020000000000000022000000000200,
                  0x2000020000000000200000000000000002000202000000000000000002000020,
                  0x0000000000002220000000000000000020000202000002000022000000000000,
                  0x0000000200000020000000000000000002000000200000002000200000000000,
                  0x2000000000000020000000000000000000000000022002000000202200002000,
                  0x0000000202020000000000000000000000020000000200002020000000000000,
                  0x0022220020002000000000000000000000002000020200000200000000000000,
                  0x0000200000000000000000002000000000000000002200000000000200200200,
                  0x0000000200000000020000000000000020002000000002000000000000000000,
                  0x0000000200000000000002000020000000000000000000000000000002222002
                ]
              freelyPackedNat%[
                  0x200000000002000020000000200000220000020000000000002000,
                  0x0002000000000022000000000002020000000200200000000000000020020000,
                  0x0000020000000000000000000000000000000000020000000000000000002020,
                  0x0000200000000200002200002000000020000202000002000000000202000000,
                  0x0200000000002000000000000000002220002000000000000000000002000000,
                  0x0000020000000200002000000000000020000000000000000020000000202000,
                  0x0000002000000000000000200200000020020000000000000000000000020000,
                  0x0000200022000000000000000000000000002000000000200200000000000000,
                  0x0000000000000000002002220002000000000000002000000000000000000200,
                  0x0000200002000002000200200000002000020020000000000200000000000200
                ])
            (packedWordAppend 2532
              freelyPackedNat%[
                  0x220020000000022000000000000000000000002000000,
                  0x0000002000000000000002000020000020200000000020220020000000000000,
                  0x0200000002000020000222000002000000020000200000000000000000220000,
                  0x0000000000000000020002000000200002002000000000020000000000000000,
                  0x0000000000200020000000002000000000000000000000000000000000000002,
                  0x0000000000002000000000220000000000002200020000000000000000000002,
                  0x2000020000220000002000000000000000000000000000000220000000000000,
                  0x0000200000020000000200000002000000000000000000020020000000000000,
                  0x0020020000002020000020000000000000020000000000000000022000000000,
                  0x0000000000000220000000000022000020000000000002020000002200000020
                ]
              freelyPackedNat%[
                  0x20200020200000002000020000000000000000020000000200000000,
                  0x0000002000000000000000200200200000000000000002000000000000000002,
                  0x2002000000200000000000000000000002000220000000200020200000000000,
                  0x0200000000020020000000002002000000000002000000000020200000202000,
                  0x2200000000000000000000000002000000000020000000200000000002000000,
                  0x0000000000200200200200000000000020000002000000000000002200000000,
                  0x0200000002000000000000202000200000000200002000002020000000000000,
                  0x0000020000000000022000000200002000000000020000000200002200002000,
                  0x0000202002020000002000000000020000000200000000002000200000000002,
                  0x0000200000000000000020000002000000000000000002200200000000000000
                ]))

/-- Chunk 5 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk5 : ℕ :=
  packedWordAppend 10124
          (packedWordAppend 5064
            (packedWordAppend 2532
              freelyPackedNat%[
                  0x20000000000000000000000000000000002000000000,
                  0x0200000000000022200000000000000000000002002000020000200000000000,
                  0x0000200000000000200000000000200000000000200000000000000000000200,
                  0x0020020000000000000000000000000000000020000220020000000000000020,
                  0x0000000002020000022000000000000000000200000000000020200220200000,
                  0x0000202000000020000200000000000022000020000002000000000000000000,
                  0x0000002000000000002200000000000000000200000002000000002002002002,
                  0x0000000202000000000000000000000000200000000000002000020000000000,
                  0x0000200022000000020000000000000000000000020000200200000000020000,
                  0x0000000000000000000000020000020200022000000000000020000000000000
                ]
              freelyPackedNat%[
                  0x200000000000020200000000002200002020200000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x0020002000000000000000000020000000000002000002020000000002000002,
                  0x0002000000000020000200200000020022200000200000000000000000002000,
                  0x0000000000000000000000200020000002200000020000200000000000002020,
                  0x0200000000000000002000022002000000000200002000000000000200000200,
                  0x0000000000002000020200000000000000022020000000000000000000200000,
                  0x0000020000202200002000022000000000000202000000000002000000000002,
                  0x0000000000020000000000002000000020000200200000000000020000000002,
                  0x0000000002000020002000000200000000000000000000202000200000000000
                ])
            (packedWordAppend 2532
              freelyPackedNat%[
                  0x2002202000000000000000200000000000,
                  0x0002000000220000200002000000020000000000002000002000000000002000,
                  0x0000200002020000000200000000202000000020000000000200002000000200,
                  0x0000000000000000200000000020000200000000000000200002000000000000,
                  0x0200002020000020000200002200000000000000200000020000000000000002,
                  0x0220000002000000000000000020000002000000200000000002000000000000,
                  0x0000000000200020000202020000020000000000202000000000200000000000,
                  0x0000200000000020220000000000000002020200022000000000000000000000,
                  0x0000020000202002202000000000002000200000000000000000002022000000,
                  0x0000000000020000000000002000002200000000002000000020000200000000
                ]
              freelyPackedNat%[
                  0x20022000000002002000000000000000000000020000000000000000,
                  0x0220000000000020000000000000000002020002000000000000202000020000,
                  0x0002000000200200200000000000020020002000000000020000202000002020,
                  0x0000000002000000000000000000220000000000000000000000000000000000,
                  0x0020000000200002000000000000020200000000000000000002000022000000,
                  0x0002002000000000000000002020000000000000000022000000000000000002,
                  0x0200020000000000020200000000000020000020000200200002000000200020,
                  0x0000000000000000000220000000000000000002000020000020000000200000,
                  0x0200002000000000000000000000000020000000002000020000000000202000,
                  0x0000000000000202000000200000000000020000000000000000002000022000
                ]))
          (packedWordAppend 5060
            (packedWordAppend 2532
              freelyPackedNat%[
                  0x202002000000000000000000020220000200000200002020,
                  0x0000002000020000002000000000000000000200000000002000200220000200,
                  0x0200000000000000002000000000002000000000000000000000000000020000,
                  0x0000000000020202000200000000000000200000000000020000200002002000,
                  0x0000002022000000000000000202000000200000000002020000000000000200,
                  0x0020000000000000000000000000000000000002000200220000200000000000,
                  0x0200000000000000000000000000000000000000200000020000000200000000,
                  0x0000002000220000000000002000000000000020000200000002000000000002,
                  0x0002000000000000002000020000000000000200002020000000200000000000,
                  0x2000000000000000000200000000000000000220000002000000020000000000
                ]
              freelyPackedNat%[
                  0x200000000020000000000000000000000020000000000,
                  0x0020000020000000000002020000000000000000020200020200000000020020,
                  0x0000000000000000200002002000000000202000000000000000020200000220,
                  0x0000000002000000000000002000000020022000000200000000000000000000,
                  0x0002000200200000000000000000020000002000000020000000000002000000,
                  0x0000000000000000000202000002000000200220000000000020200000002000,
                  0x0000020200000022000000000022000000000002000000200000200000000000,
                  0x0200000020000000000200020020000020200000002000000000000200000000,
                  0x0200000000000000020000000000000000000000000000200020000000000000,
                  0x0002000000200000002000020000220000000000002020000002000020002020
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x2200000000022000000000000002000020000000000000000020,
                  0x0000000000020000020002000200000000000200000000000000020000000002,
                  0x0000000000000020002000000000000000000000000020002000000000000000,
                  0x0000000020000000200002000020000000000002020000000200000000000000,
                  0x0202000002000020200000000000002002020000002000000000000000000000,
                  0x0020000000002002200000000000000200200000002020000002002000000000,
                  0x0000002002000000000200002000000000000202000000000000200000000000,
                  0x0000000200000020000000000000000200000000000000000002000020000000,
                  0x0000002000000000000000002020000022000000000020000000000002000002,
                  0x0002002000000000000200200000000002000020002000000000000000002000
                ]
              freelyPackedNat%[
                  0x22000020000000000002000000000000000000000000000,
                  0x2000002000000000000000000000020000020000000020000020000200000002,
                  0x0200202000002000002020000000000020000000000200000000000000000020,
                  0x0000000000000000000000002000000020000000000020000000000000002002,
                  0x0000000002000000000000000202000002000000000000002000020000000000,
                  0x0020000000200000000000000020002000020002000000000000000020002000,
                  0x0002000000020000200000000000000000020000000000000200020002000200,
                  0x0000000002002000000000000200200000020000000000000022000000000200,
                  0x0000020000000000000000000000000000000022000020200000200002000000,
                  0x0000000000000000020002000000002000000000000002000020000020200000
                ]))

/-- Chunk 6 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk6 : ℕ :=
  packedWordAppend 10104
          (packedWordAppend 5052
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x20000000000020000000000000200002000000000000200000002020,
                  0x0000020000000000000000002002000000000000002000000000000002000000,
                  0x0000002000000000000200000200000000000000000000000000000000000002,
                  0x0002020000000000000000000000000000000200000000000022000000000022,
                  0x0000000000020000020000002000000000000000200000000002000020000000,
                  0x0000000000000000000000000000000002000000000000000000020000000000,
                  0x0000000000200000200000000000000000000002000000000000002000002000,
                  0x0000000002000000000000200000202000000000020000000000020000000000,
                  0x0000200020000000000000000200000000200000002000000000000000000000,
                  0x0000002002000000002200000000000000020000000200000000200000200002
                ]
              freelyPackedNat%[
                  0x2000000020000000000000000000200002000200000,
                  0x0000000000020000000000200000002002020000020000000000000000000000,
                  0x0000200020002000000000000000000200000000000020000000002000000000,
                  0x0000002000000000000000002000000000020000000000000000000000200002,
                  0x0200000200002000000000000000000000002000200002000200000000000000,
                  0x2000000000020200000202000000000000000000000000000000200002000002,
                  0x0000000200000020000200000000000000020000000000000000000200002000,
                  0x2000000200000002000000000020000000200000000000020200000020000020,
                  0x0002000002020000000000000000000000002000002000000020000202000000,
                  0x0020000000202000000000000000000000000000000200002020002000000000
                ])
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x2000000000020000000020000000000000000002000,
                  0x0000000000000000000000000000000000000000000000200000020200000000,
                  0x0000000200000000000000000000002000000000020000002000000000000000,
                  0x0200000002020020000000000000000000000000002000000200000000002000,
                  0x0020000000000000000000020200000000000000000002000020000000000002,
                  0x2000000000000000000020002200000000000200000020200000000000000002,
                  0x0000000000000020000002000020002020000000200002020000000000200000,
                  0x2000000000000000000000000000000000000020000020000000000000000200,
                  0x0000000000000000200200000000000000000000002000000000002000000000,
                  0x0000000000000002000000000000002000000200000200000000000020000000
                ]
              freelyPackedNat%[
                  0x20002000020002000000202000000000000000000200000,
                  0x2020000000000020000000000000000000000020000020000000000002000000,
                  0x0000000000000020200000000000000000002000020000000000200000000000,
                  0x0000000002020000000000002000022000000000000200000020002000000000,
                  0x0020000000002000000002000000000000002000000000020000000002000000,
                  0x0000200000000000000000002000020000000000000000000020200000000000,
                  0x0000020200000000000000000002000000000000000202000002000000000000,
                  0x0000002000000002000200000000200000200000000002020000000000000000,
                  0x0002000000000000000002200000000000000020200000200000000000002000,
                  0x0000000000000002000020000000000000000002000000000000200000002020
                ]))
          (packedWordAppend 5052
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x2000000000000000000000000000000000020000000000000000200,
                  0x0200000000000020002020000002000000000020000200000000000000220000,
                  0x0000000200000000000020000000000000000002000002000020000000200000,
                  0x0000000000000000000202000200000002000020202000000000000000020000,
                  0x0000000000000000020000000000000002000000000000000000000020002000,
                  0x0000000000220000200000000000000000000200000000002000000002000020,
                  0x0000000000002000000000000000202000000020000000000020000000000000,
                  0x0000020000000000200000020000000000000000000000000020200000000000,
                  0x0000000000000000020000002002000000000000000200000000000000000000,
                  0x2220000000000000000020000200000000000020000000002000020000020000
                ]
              freelyPackedNat%[
                  0x2020000000000002000202000000020000000000220000000000000,
                  0x0000020000200000200000002000020200000002000000000000200000000000,
                  0x0000000020000020000000000000000000000000000002020000000000002000,
                  0x2020000002000000000000200000000000000020200020000000000000000000,
                  0x0002000000200020000202000002020000000000200000000000000000002000,
                  0x0200000000000020000000000000000002000000020000000000020000000000,
                  0x0000020000000000000000000000000000200000000000000002000202000000,
                  0x2000000000020000200000000000002200000000000000002020000002000002,
                  0x0000000000200000002000000200000000000000000000000002000000000000,
                  0x0020002000020000000000000000000020000200000000000000000000022000
                ])
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x220000000000000002020200000000000000002000000002,
                  0x0000020000202000000000000000220000000020000000000000000000000020,
                  0x0000020002020000020000000000002000000000000200000020000000000000,
                  0x0000020000000000000000000000000002000000000200000000000000000020,
                  0x0000000000000000000000000000000000000000020002020000000000000000,
                  0x0000000000000000000200200200020000000020200000000000020000022000,
                  0x0020000000000200000000000000000002000000000000200000000000020000,
                  0x0000000000020000000000002000000200000000000000000000000000002000,
                  0x0000000000000002020000020000000020000220000000000002000020200000,
                  0x0000000000000000000020000000000200000000000000200020000200000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000020000200000000000000000,
                  0x0000020000000000000000202000000000000000000000000020000000000000,
                  0x0000000000000000000000020000000020002200000000000000000000000000,
                  0x0000000000000000000000000200020000000000000000200000000200000000,
                  0x0000200000000000000000000200000020000200000200000020000000000000,
                  0x0000000000000200000000000200000000020000220000000000000000000000,
                  0x0000002000000020000000020002000000000000002000020000000200000000,
                  0x0002200000000000000020200000000000020000000000002000000020000200,
                  0x0000000000000002200000000000000000000020000000000200000000002000,
                  0x0000200000000000000000000020000200000000000002000000000000000000
                ]))

/-- Chunk 7 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk7 : ℕ :=
  packedWordAppend 10104
          (packedWordAppend 5052
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x200000200000000000020000000000000000000000,
                  0x0220000000000002000000000000200000202000000000020000000000000000,
                  0x0000000000000020000000000000000002000000200000200000000000000000,
                  0x0000000020000000000000000200000200000000000000000200000000000000,
                  0x2000020000000000000200000020000000000000000000000000000220000200,
                  0x0000000000202000000220000002000020002020000020200202000000000000,
                  0x0000000000000200000000000000200000000200020000000000000000000000,
                  0x0002000000000000000002200200000000000000000000000000000200020000,
                  0x0000200022200000000000020000000000000000000000000000000000000200,
                  0x0000000000200000200000200002000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000020002000000000000200020000020020000000000002,
                  0x0000000000000000000002200000000000000000000000000000000200020000,
                  0x0000200020000002020000000000000000002000000000000000000020000200,
                  0x0200000000000000200000200002000000020200202000002000000000000000,
                  0x0000200000000002000200000000002000000000000000000002000000200000,
                  0x0000000200000200000000000000000000000000000020000002000000000002,
                  0x0000000000000020000002000200000000000002200000000000000000000000,
                  0x0000000200002000000000000000200000000002000000000000200000000000,
                  0x2000000000000000000002020000000000000000000000000000000000000020,
                  0x0000200200000000000000000000000002000000022000000000000000000002
                ])
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x2000000000000000000200000000200002000000000000,
                  0x2200002000000000000000000200002000000020000000000022000000000000,
                  0x0000020000000000002000200000200000000002020020002000000000000000,
                  0x0000000000000000200002000000000020002000200000000200000000000020,
                  0x0000000002000020000000000000000000000000000000000000000200000202,
                  0x0000000000000000202000000000000000000000020000000000002000000000,
                  0x0000000002020000000000000000000000000000000000000000200000200000,
                  0x0000002000000000000000020002000200000000200000000000000000000000,
                  0x2000002000000000000000002000200002000002000020000000000000200000,
                  0x0200000000000000000002000000000000000000000000020002000000000000
                ]
              freelyPackedNat%[
                  0x20000000000200000002020020000000000000000200002200000,
                  0x0000000200002000000000000200000200000000200000200002020000000000,
                  0x0020002000000000000000000000200000000002000000200000200000000000,
                  0x0000000202000000000020000000000000000000000002000000000000200000,
                  0x2000000000000000000000020000000000000000000200000000000000020000,
                  0x0000000000000000202000200000000000002000000000000000000002000002,
                  0x0000000000000002000000000000202000000200000200000000002020000000,
                  0x0000000000020000000000002000000200002020000000000000000200000000,
                  0x0000000000002000020000000000000000200000000200000000000000200000,
                  0x0000020002000020000000000020200002020000020000200000000000000000
                ]))
          (packedWordAppend 5052
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x20000002000000002000000202000000000000000000000000200,
                  0x0000200000020000000000200000000000000000000002000200002000200000,
                  0x2000000000020200000000000000000002000002000000000000200000000000,
                  0x0000202020002000000000000020000000000000200002020000000000000000,
                  0x0200000000000000002000000202200000000000000020200000000000000000,
                  0x0220000000000000000002000020200000000000000002000000000000000000,
                  0x0000000000000000000000000000002000000000002000000000000000000202,
                  0x0002000000000000202000020000000200000020000020000000000202002000,
                  0x2000000000020000002000002000000000000200000000000000000020000000,
                  0x0000000000000000000000000000002000002020000000000000000002020000
                ]
              freelyPackedNat%[
                  0x20000000000002000002000000000000200000000000000020002,
                  0x0000000000000000022000000000000000002000002000000000002020000000,
                  0x0000020000020000000000002000000200020000000000002000000020000000,
                  0x0000000000002000020000020000000200000000000000000200000000000000,
                  0x0000000000000002000000000000000202000000000000000020000000000000,
                  0x0002000220000000000000000002000002000000000000200002000000002000,
                  0x2000000002200002000002000020200000002000020000020000000000000000,
                  0x0002000000000020002000200002000000000000000000002000000000000000,
                  0x0000000000000000000000000200000000000000020002000200000000000020,
                  0x2000000000000200002000000000000000000022000000000002000202000000
                ])
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x20000000000200000000000000020000200000200000000000000000,
                  0x0000000000000200020000000020000000000002000000000000000000000000,
                  0x0000000000000020000002020000000000000000200020002000000002000000,
                  0x0000002000002000020000000000000000002200020000000000000020000200,
                  0x0000000000020000202000002020000000000020000000000020000002000000,
                  0x0000000000000000000000000002000000000000000000020000000000002000,
                  0x0000000000000000000020000000000202000002000000000000202000000200,
                  0x0000000020200000200000000002020000000000000002020000000000000000,
                  0x0200000000000002000020200000220000000000200000000000000000000002,
                  0x0000000000000000000000000000000000200020000000000002000000002000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000002000000000000200,
                  0x0002000000000020000000000020000000002000020002020000002000000020,
                  0x0022000200000002000000200000200000000000020000002000000200020002,
                  0x0020000020000000002002000000000200000000000000000002000002000000,
                  0x0000000000000000000000200020000000000002000200000020000000200002,
                  0x0000000000000000000020000002000020002020000002200000000002000000,
                  0x0000000020000000000000000000000200000000000020000020000000200002,
                  0x0000002000000000000000200000020000000000000000020000000000000000,
                  0x0000000000000200020000000000000000000000000000000200002000000000,
                  0x0000000020000000002000000002000000002000002000020000000000000002
                ]))

/-- Chunk 8 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk8 : ℕ :=
  packedWordAppend 10120
          (packedWordAppend 5060
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x200000020000000000000000002000000000000200000000000000000,
                  0x2000000000000000020000000000200000200000000000000000000000000000,
                  0x0000000020200000002000000000000200000000000000000000000000002000,
                  0x0000000000002000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000002200000000200000000200000020,
                  0x0000000000000000000200000002000000000002000000000000000000000002,
                  0x0200020002000000000020000000000200000002000000000002000000000200,
                  0x0000000000000000200000000000000000200000020000000200000000002000,
                  0x0000200000020002000000000002200000000000000000200000000000000000,
                  0x0002000000000000002002000000000000000000000000000000002000000000
                ]
              freelyPackedNat%[
                  0x20000000000200000000002000000020200000020000000000002000,
                  0x0000000000000000000000000000000000000002000000000000020000020200,
                  0x0000000000000220200000000020000020000000000000000000200200000000,
                  0x0220000002000000000020000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000020000200020000000000000000000002000,
                  0x0000000000020000000000200000000200000000000202000000000000000002,
                  0x0000200000000000000000020000000000000000000000000000000022000000,
                  0x2000002000020000000000000000000020000000000000000020000000200002,
                  0x0002000002000000000020000000020000000000002000000002000000200200,
                  0x0000000000000000020002000000000000022000020000000000000000002000
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x2000200000000000000020000000000002000000020,
                  0x0000002000000000000000000000002000000200000020000000000200000000,
                  0x0000000200000000002000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000020200002000000000000200000000000,
                  0x0000002202002000000000000002000020200000002000000000020000000200,
                  0x0000000002000000000002000000200000000002000000020000000000000020,
                  0x0000000000000020000000000000000200000200000000020000000200000000,
                  0x0000200000000000000000000200000020000000000002000200000000000202,
                  0x0000000000000000000000000020000002000200002020000020200000000000,
                  0x0000000000020000000200002000000000000200000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000020000000000000002000000000200000000000000000,
                  0x0200000000000000000000022000000200000000002000000000000000000220,
                  0x0000000000000002000000200000000020022000000000000200000020000000,
                  0x0000000000000000002000000200000002000200000000000000000000000002,
                  0x0000200000000000000000000002000000000000200002000000000020002000,
                  0x0000000000000200000020200000000002000000000000000002022000000000,
                  0x0000000000000000000000000020200000200000000000000000020000000000,
                  0x0000000002000000000000000002200000000000200200000000000000000000,
                  0x0020000000000000020000000000000000000000000000000000000020000000,
                  0x0000002000020000000000000000000000000000002020002000200000000000
                ]))
          (packedWordAppend 5060
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20000000000000200000020000000000200000000200000000000,
                  0x2000000000002020000000200200000000020000020000000000002000000200,
                  0x0000000000000000000000000000000000000000000000020000022000000000,
                  0x0000000002000000000000202000002000000000220000000000000000000200,
                  0x0000000000002002200002000000000000000000000000000000000000000020,
                  0x0000000000000000020000000000000000020000000200000000000200000000,
                  0x0000000200000000020020000000000000000000000020000000020000200000,
                  0x0000000000000000000002000000000200000000000000000000000000000000,
                  0x0002002220000000000000000200000000000000000000200000000000200000,
                  0x2000200200000000000000020000000000200000000000200000000020000020
                ]
              freelyPackedNat%[
                  0x200000000000000000000000200000000000020000000,
                  0x0000000000002000002020000000002000002000000000000200000000020000,
                  0x0000022000000200000002000020000000000000000020000000000000000000,
                  0x0002000200000000000000200000000002000000000000000000000200000000,
                  0x2000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000200000002002200,
                  0x0000200000000002000000000000000000020000000000000000000000000200,
                  0x0000020000000200000000000000020000002000000000200000200000000020,
                  0x0000002000000000000002000000000000000002200000020000000000000000,
                  0x2000000000002200002000000000000200000000200000002002000002020000
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x200200000000000000000002200000000000000000000020000000,
                  0x0000000020020020000000000000000200000000000000000220000000000000,
                  0x0000000000000000000000020000000020002200000000000000000000000200,
                  0x0000000000200000000000000000000000002000000020200020000200000000,
                  0x0000000000000200000000002000000020000002000200000000000000000002,
                  0x0020000000000000000000000200000000000000220000000002000000000000,
                  0x0000000020000020000000000002000000200000000000000200000200000000,
                  0x0000200000020000000020000002000000020200220000200000000020020000,
                  0x0002000000000000000000000000000000200020000000000000002000000000,
                  0x0000000000000200000000000020000220020000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000,
                  0x0200000000000000000000000020000000202002000000000000000200000000,
                  0x0020000000000000000000000002000000000000000000000000020020000000,
                  0x0000000020000000000000000200002200000000000000000200000000000000,
                  0x0000200000000000000000002000000000000200000202000000000220000000,
                  0x0000000000000000000000000200000000000000000000000200000002000000,
                  0x0000002000000000000000000000000020000000000000020020000000200002,
                  0x0002000000000000000000000000000000000000200000000000000000022000,
                  0x0000000000000000020000000000200000000000000000200000000000000000,
                  0x0000000000000000002000200000000000000200000000000000000000002000
                ]))

/-- Chunk 9 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk9 : ℕ :=
  packedWordAppend 10116
          (packedWordAppend 5060
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x2000000000022000000202000000002000000000000000,
                  0x0000000000000020000020000000000000000000000000000200000002000000,
                  0x0020000000000200000000000020000020000000000020000020000000000000,
                  0x0000002002000000200220000002000000000000000000000000000000000000,
                  0x0000000002000000000022000000200000000002000000020000000000000000,
                  0x0000020000020020000000000000000000000000000000002000000000000002,
                  0x0000202000000000000000220200000000000000000002000000000000000200,
                  0x2000000000220000000000002020000000000000000000000020000000000020,
                  0x0000000000020000000200002002000000000000000000000020000000002000,
                  0x0200020000002000000000000000000000020002000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2200000000000000000000000000000020000000002,
                  0x0000000002000002020000000000000000002000000000002200000020000200,
                  0x0000000200000000002000000020000000000200000000000200000000020000,
                  0x0000200000000000000000000000000000200002000000000000000000202000,
                  0x0020000200002200000000000000000000000000000020000002002000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0020000200020000020000000000200000000000200000000020000020000000,
                  0x0000000000000000000000020200020000000000000000000000000000000020,
                  0x2002200000000000002000200000000000000000002002000000200000000002,
                  0x0000000000200000002000000000002000000000000000000000020022000000
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x2000000000000000000000020000000000000000022000000000,
                  0x0000000000000000000002020002000000000000000000020000000000000020,
                  0x0000200000000000000020002000000000000000200000000020000000000200,
                  0x0000000020000000020000000000000000000000000000000000002000000000,
                  0x0000000000000000020000000020000000000002000002000000000200200000,
                  0x0000000000202020000000000000000002000000000000000002020002000000,
                  0x0000020000000000000000000000000200200000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000200000020000200000,
                  0x2000000000000000000020000000002000020000000000200000000000000000,
                  0x0202000000200000002000000000000000000000002020002000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000020000202000000020000,
                  0x0000002000000000000000000020000000000000020022000000000000000000,
                  0x0000000200000000000200000000000000000000000000000000000000000000,
                  0x2020200022000000000000000000000000000000020200200200000000020000,
                  0x0000000000000000200000000000000000200000000000000020000000000000,
                  0x0000000000000000000000000000200020022000000002000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000200000002,
                  0x2000000000000200000002000000000020000000200000000000200000000000,
                  0x0000000200002000000000000020000202000002020020000000020000000000,
                  0x0000000000000000000000000022000000200000002000000000000000000000
                ]))
          (packedWordAppend 5056
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20000000002000000000000000000000000000000000000200000200,
                  0x0000000000202000000200000000002020002000000000002000000000000000,
                  0x0000020000200000000000020000000000000200002020000000000000000020,
                  0x0000000000000000000002002200000000000000000000000000000020000002,
                  0x0000000002000000000000000000000002000000000000000000000000000000,
                  0x0000000020000000200000000022000000000002000000000200000000002000,
                  0x0002200000020002000020000000200000020000020000000000000000000200,
                  0x0000000000002002000002020000000200200000000020000000002000000000,
                  0x2000002000000000000000000000000000000000000000000000200000000002,
                  0x0000000000002000002000000000000200000000000000000200000000200000
                ]
              freelyPackedNat%[
                  0x220000000000000020020200000000000000000000000000000,
                  0x0002000000020002000000000002000000000000000000000000020000000000,
                  0x0000200000000000000000000000000000200020000000000000000000000020,
                  0x0000000000020000200000000000020000000000000000000000000200000002,
                  0x0200200000000000000020020200000000000000000000000000000000000000,
                  0x0020022000020000000002002000000020000000000020000000000000002002,
                  0x0000000002000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000200000000000002000,
                  0x0000000000000020000000220000000000200000000000020000020002002000,
                  0x0000000000002000000000020000000020000000000000000000000000000002
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20000000000000000020000002000000000000000000000000000000,
                  0x0002000000000000000200000000000000000000000002000000000200200000,
                  0x0020000020200200000002000000000002000000000000000000200000000000,
                  0x0000020000000020000000200000000000200000000000000020020000000002,
                  0x0000000000000002000000020000000020000020000200000000000020000000,
                  0x0000000000000000000000000000020000000000000000200020000002000000,
                  0x0200200000000000000000000200000000000000000200020002000000000002,
                  0x0020000000000000002000000200000000000000220000000000000000020000,
                  0x0000000000000000000000000000200000200000000000020000000000000000,
                  0x0000000200000000000000000000000000000000200000202000002020000000
                ]
              freelyPackedNat%[
                  0x200000000002000200220000002000020,
                  0x0000000000000000020000000000000000200002000200000000000000200000,
                  0x0000020000000200000000000022000000000000000000200000200000000000,
                  0x0002000000000000000000000000020000202000000002000000000200200000,
                  0x0000000000000000000000000000020000000000220000000000000020000000,
                  0x0002000020002000000000000000000200000000020000000200000000000000,
                  0x0000000000000000022000002020000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200200000000000000,
                  0x0000000000000000000020000000000200000200000000000000000000202002,
                  0x0000002000000000200000000000000000020000200000000000000200022000
                ]))

/-- Chunk 10 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk10 : ℕ :=
  packedWordAppend 10116
          (packedWordAppend 5060
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x200000020000200000000002000000000200020000000000000000000,
                  0x2000002200000000000000000020000000000000020000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000002000000000000000000000000000000000000020000000000002220,
                  0x0000000000000000000000000000000200000000000000000000000000000020,
                  0x0000000000200000000000200000000000000000000002002000000000000000,
                  0x0002000000000000000020000200000000000000000000000000000200000002,
                  0x2000000000000000000002000000000020200220000000000022200000002000,
                  0x0200000000000002000000000000000000000000000000000000200000000000,
                  0x0200000000000000000000000002000000002002000002000000000000200020
                ]
              freelyPackedNat%[
                  0x2000000000000020000200000000002000000022,
                  0x0000000200000000000000000000000200002002000000000200000000000000,
                  0x0000000000000000000000000020000000000020000000000000000000000000,
                  0x0000000000002000000000000020000200020000000020000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000022000000020,
                  0x0000000000000000000000000000000000000000200000200020000200000000,
                  0x0000000000000000220000020000000000000000000200000000000000000000,
                  0x0000000002000000220000000020020000020000000000002000000000000000,
                  0x0200000000000000000000000200000000000020000022000000020000000000,
                  0x2000000000000002002202000000000000000000020000000000000002000000
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20000000000000000000000000020000000000000000000000,
                  0x0200000000000000000000002002002000000000000000000000020000000002,
                  0x0000000020000002000000000000000000002020002000000000000020000000,
                  0x0000000000000000200200000000000000020000000000002020000002200000,
                  0x0000200000202000000000000000000000000000000020000002000000200000,
                  0x0000000000000000000002000000000000000200000020000000002000000002,
                  0x0000000000000020000000000000000000200000000000000000000200000000,
                  0x0020000200000000000000000000002000000002000000200000000000000000,
                  0x0000000000000000000000020000000000020000000000000000000000000200,
                  0x0000002000002000000000000000000000020000000002000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000022000000000000200000000000000000,
                  0x0202002000000000000000000200000000000000000002020000000000000000,
                  0x0020000000000202000000200000000002000000020000000000000020002000,
                  0x0000020020000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000020200020000000000000000000000000000000000000200,
                  0x0000000000020000200020000000000000002020000020200000000002000000,
                  0x0000200000002200000000000000000000000000000000000020000000000002,
                  0x0000000000000000000000200000000000000000200000000002000000000000,
                  0x0000000000200000000000000000200000000000000000000000000000000000,
                  0x0200000000000000000000000002000000020000000000000000000000000000
                ]))
          (packedWordAppend 5056
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20000000000000000002000020000020000000200000000000200,
                  0x0002000000000000000000000000000000000020000000000002000000000000,
                  0x0000000000000200000000000020000000000000000002020022000000000000,
                  0x0000020000000000002000000202000000000000000020200000000000000000,
                  0x0220000000000000000002000000000020000002200000000200000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0002200000000000000000000000000000000020020000000000002000000000,
                  0x0000020002020000002000000000020000000000000000000000000020000000,
                  0x0000000000000000000000020000002200000000200000000200000000000020,
                  0x0000000000000000000000002000000000000000000000000000000000220000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000002000002000000000000020000000,
                  0x0000000000020000000000000000022000000202000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000002000000000000000020200000000022020000000000000000,
                  0x0000000000000000000000000000000002000020200000220000000000200000,
                  0x0000000000000000020022000000200000000002000000000000200020000000,
                  0x0000000000000020000002000000020000000000002000000000000000000020,
                  0x0000200000000000000000220000000000020200000002000000002020000000,
                  0x2000000000000000000000000000000000000200000000000000000002000000
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x200000000000000000020000000002000000000200000,
                  0x0000200000200000000000000000000000000000000000000000000020000000,
                  0x0002000000000000000002000000000000000000000020000000000200000022,
                  0x0000000002000000000000000000000000000000000000000000000000000202,
                  0x0002000000020000200000020000000000000000000000200000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000200002000000000000200000000020000000000000000020000000000,
                  0x0020000000000000000002000000200000000000000000000000200000000020,
                  0x0020000000000000000020000000200002000200000000000000000000000000,
                  0x0000000000000000000000020200000000000020000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000002000000000000000000000000,
                  0x2000000000000200000020000002000000000020000000000002000000000200,
                  0x0000000000000200200000000000000020002000000000000000000000000000,
                  0x0002200000000000000000200000020000000000000000000020000000000002,
                  0x0000000000000002000002000000000000000000020000000000000000000020,
                  0x0000200000000000022000000000000000000000000000000000000000000000,
                  0x0200000000200000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000200000000200000000002000000000000202000000000,
                  0x0000000000002000200000000000000000000000000000000000020000000000,
                  0x0000000020000000000002000000000000000002000000020000000000020020
                ]))

/-- Chunk 11 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk11 : ℕ :=
  packedWordAppend 10116
          (packedWordAppend 5060
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x2000200000000000000000000000000000020000020,
                  0x0000000002000000002000000000000200000202000000000020000000000000,
                  0x0000000000200020000200020000000000000000000200000202000000000000,
                  0x0000000000000000000000000020000000000000000002000000002002000000,
                  0x0000000000002000000000000000020000200020000002000000000000000000,
                  0x0000000020000000000002200000002000000000000000020000000000000000,
                  0x0000000000200000200000002000020000000000200000002000000000000000,
                  0x0000000000000000020000200000000000002000000000000002000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000200000002000000000000000200000000000000000000002000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000,
                  0x0000000020000000200000000000000000200000200020020000000000000000,
                  0x0020000000000000000000002000000000000020000200000000000000000022,
                  0x0000000000000000002020000000000000000000000000000020200200020000,
                  0x0000202000000020000002000000000020000000000002000000000000000000,
                  0x0000000000000000000000200000000000020000000000000000002002000000,
                  0x2000000000000000000000000000000000200000000000000000020000000000,
                  0x0000000000020000000000000002000000000000222000200020000000020000,
                  0x0020000000000000000000020000000000002000000200000000000000000000,
                  0x0000020000000200000000000000020000020000000000000000000200000000
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20000200000000000000000000000000000002000000200000000000,
                  0x0200000000000002000000000000000000000020000000002000000000000000,
                  0x0002000000000020000200000000000000200000000000000000000000002000,
                  0x0202000000020000000000202000000002000000020000200000000000000000,
                  0x0000000000000002000000000000000000000000002000000000000020000000,
                  0x0000000000000000220000000000020000020002000000000000000000000000,
                  0x0000002000202000000000020000000020000000000000000002000000000000,
                  0x0000000000000000000000002000000000000200000000000000000000000002,
                  0x0000000020000000000000000200000000200000002000000000000000000000,
                  0x0020000200000000000000000020000000020000000000000000000000022000
                ]
              freelyPackedNat%[
                  0x20000020000000000000000000000000200000000000000000000,
                  0x0000020000000020000000000000000000000000200000000000000000000020,
                  0x0000000000000000000000000000000020000000000000200000000000000000,
                  0x0000000000000000000020000200020000200000000002000000000000000000,
                  0x0020000000000000000000200000000000000000020000000000200000020000,
                  0x0000000000000000000000000000000000000000000000000000020000000020,
                  0x0000000000000000000000000000000000000200000200000000000000000200,
                  0x0000000000220000200020000200000000000020000000000000000202000000,
                  0x0000000000000200000000002200000020000000000200000002000000000000,
                  0x0020020000000002002000000000000000020000000000000002020000020000
                ]))
          (packedWordAppend 5056
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x2000000000000000000220000000000000000000020000000,
                  0x0000000020000020000000000000000000000200000000000000000200000200,
                  0x0000000000000000000000000000002000000000000000000000000000000200,
                  0x0002000000000000200000020000000000000002000000000000000002000000,
                  0x0000000000000000000000000020000000000000000000000020000000000000,
                  0x0000000000000000002000000000000000000000000000000000200000000000,
                  0x0020000000000000000002000000000000000000200000000000200000000000,
                  0x0020000200000000000000000000000000000000002000002000000000000002,
                  0x0000000000000000020000020200000000002020000000000000002202002000,
                  0x2000000000000000000000000000020000000200000000000000000020000000
                ]
              freelyPackedNat%[
                  0x20000002000000000022000000000002000002000000,
                  0x0000000000000200000000000000200020000000020000000000000000000000,
                  0x0002000000020000000000200000000000000000000000000000020220020002,
                  0x0000000000000002000000000000000000002000000000020000000020000000,
                  0x0000000000000000002000000000000000000002000000002000000000200000,
                  0x0200000000000000000000000000000000000000000000000000000002200000,
                  0x0000000200000000000000000000200000000000000020200000002000000000,
                  0x0200000000000000000020000000000000000000000000000000000000200000,
                  0x0020000200000000000002000000002000000002000000000000000000020000,
                  0x0000000000000000000000000000000000000000000000002200000000000020
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x200000000000000000000,
                  0x0000000000000000000020002000000000000000000000000000000000000000,
                  0x0200002000002000000000000000020020020020000000200000000000000000,
                  0x0000000000200000000000000000000000000000000000020000000020002000,
                  0x0000000000000000000000200000000000200000200000000000020200000002,
                  0x0000000002220000020000000000002000000000000000000200000000000000,
                  0x0000000200020000000000020000020000000000000000000000000000020000,
                  0x0000200000000200000000000000000000000000000000020000000000000000,
                  0x0000000000002200000000000000000200000000000000000000022000000200,
                  0x0200000020000000000000000000000000000000000000000000000000200000
                ]
              freelyPackedNat%[
                  0x2000002000000000000000000000000020002000000000000000000,
                  0x0000000000002000000000000000000000000020000000000002000000020000,
                  0x0000000000020000000000002200002000000000000002000000020000000000,
                  0x0000020200000200000020000000000000000022000000200000000000000200,
                  0x0000002000200200200200000000000000000000000000000000002200000000,
                  0x0000000000000000000000000000220000000000002200000000000000000000,
                  0x0020000000000002000000000000000000000000000200000000000200002000,
                  0x0000000000000000002000000000002000000200000000002000000000000000,
                  0x0200200200200000000000020000002000000000000000000000000020000000,
                  0x0000000000000200000200000000000022000002000000000000000000000000
                ]))

/-- Chunk 12 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk12 : ℕ :=
  packedWordAppend 10124
          (packedWordAppend 5064
            (packedWordAppend 2532
              freelyPackedNat%[
                  0x200000000002020000000000000020000000000000000000000020000,
                  0x0000000000000000000000000000200000000000000000000000220000000000,
                  0x0000000200000000000000000000200000000000000000000000000000020202,
                  0x0000020000000000200000000200000000000020000000020000002000000000,
                  0x0000000000000200020000000000000200000000000000000000000020000000,
                  0x0000000000200000000200000000000002000000000000000000000000000000,
                  0x0000000000000000002200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000020000000000000000,
                  0x2020000000000000000000000000000000000000020000000000000000020000,
                  0x0200020000000000200002020000000000000000000000000000000000000020
                ]
              freelyPackedNat%[
                  0x20000000000020000020000000200000000000000000000,
                  0x0000000000200000000000000000000000000000000000000002000000000000,
                  0x2020000000000002000002000000000000000000000000000000000002020000,
                  0x0000000000000000000000000000000000200000000000002000000000000000,
                  0x0000000200000000000000000000000000000000000000200000000000000000,
                  0x0200000000000000000000020000000000200000002000000000000000000000,
                  0x0000002000020000000000000000000000000000000000000200000000000000,
                  0x0000020000000000000020000000000000000200000020000002000000000000,
                  0x0000000000000000000000000200000000000200000000000000000020000000,
                  0x0000000000000022002000000000000002000000000020200000000000000000
                ])
            (packedWordAppend 2532
              freelyPackedNat%[
                  0x20000000000202000000000000000200000200000000000,
                  0x0000000000000000200000000000000000000000000000002000000000000000,
                  0x0000000000000000000000020000000000000020000000000000000000000000,
                  0x0000000000002000000000000200000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000202000000000000000020000000,
                  0x0000000200000200000000000000000202000000200000000000200000000000,
                  0x0020000000000000000000020000000000000000002000000200000000000000,
                  0x0000000000000000000000000000000002020000020000000020000000000000,
                  0x0000000000200000000000000000220000000020000000000200000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000002000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000002200000002000000000000000,
                  0x0000000000000000000000000020000000000000000002000000000000000000,
                  0x0000000000000000000020000000000000000000020000000000020000000002,
                  0x0000000000002002000000000000000000000020000000000002000020002000,
                  0x0000020000000000000000000000002000000002000000000000000000000000,
                  0x0000000000000000020020000000000000002020000000000002000002000000,
                  0x0000000020000200000000000000000000000000000000000000000000200000,
                  0x0000000000000000000020000000000000000000002000020002000000002000,
                  0x0000000000000000000000000000002000000000000000000000000000022000
                ]))
          (packedWordAppend 5060
            (packedWordAppend 2532
              freelyPackedNat%[
                  0x2000000000000002,
                  0x0000000200000000000000020000002000000000000000000000000000000000,
                  0x2000000000000002000000000000000000000000000000000000000000200000,
                  0x0000002000002000000000000200000000000000000000000000000000000200,
                  0x2020000000000000000002000000000000000000000200000000000020020000,
                  0x0000000000000000002000000000000000002000000000000000000000000000,
                  0x0000002000200000000200000200000000000000000000000000000000000200,
                  0x0000000000000000000000020200000000000020000000000000000000000000,
                  0x0000000000020000000000000020000000000000000200020000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000200000000002000000020000000000,
                  0x0000200020000000020002000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000020000000000000000000000020200000000,
                  0x0000000000000000000000000000200000000000000000002000000000000000,
                  0x0000000200000000000000000200000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000002000000020000000000000000000020000000000220000000000,
                  0x0000000000000002000000000000000000002000002000000000000000200000,
                  0x0000000000000000200000000000000000020000000000202000002000000000,
                  0x0000000000200000000000020000200000000000020200000000000020000000
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20000000000002,
                  0x0000000000000000000000000000002000200200000000000002000020000000,
                  0x0000000000000020000000000000000002000000000020000000200000000200,
                  0x0000000000000000000002000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0020000000000002200000000200000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000020000000200000000200000000000,
                  0x0000000000002000000000000000002000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000200000000200200000000000002000020000000000000000000002000
                ]
              freelyPackedNat%[
                  0x20000000000002000002000000002000000000020,
                  0x2000000000000000000000000000000000000000000000000020000000000000,
                  0x0000020000000000002000000000000020000000000020000000000020000000,
                  0x0000000000000002002000000000000000000000000020000000000000020002,
                  0x0000002000000000000000000000020002000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000020000000000000000020000,
                  0x0002000000000000000000000000000000020000000000020200000002000000,
                  0x0000000000000000000000000000200000020000000000000000000000000000,
                  0x0000020000000000000000000000000000000002000020000000000000000020,
                  0x0000000000000000000002000000002000000000000000000000000000000000
                ]))

/-- Chunk 13 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk13 : ℕ :=
  packedWordAppend 10124
          (packedWordAppend 5064
            (packedWordAppend 2532
              freelyPackedNat%[
                  0x200020000,
                  0x2000200000200000000002020000000000000000000000000000000000020000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000020002000000000000200000000000000000000000002000000000,
                  0x0002020000000000000000020000000200000000000000000000000000020000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000202000200000000000000000000000000020000000000000000000000,
                  0x0000002000000000000000000000000000002000000000020000000000200000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000002000000000000020000000000000002020
                ]
              freelyPackedNat%[
                  0x20000000000000000020000000000000000020,
                  0x2000000000000200000000002000000020000000000000000000000020000000,
                  0x0000000000000000000000000000000200000000000000000002000000000000,
                  0x0000000000200200000000000000200000000002020000000000000000000000,
                  0x0000000000020000000000000000000000000000200000000000000000000000,
                  0x0000200020000000000000000000020000202000000000000000000020000000,
                  0x0000000000020000000000000020002000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000200000000000000020000000000000020000,
                  0x0200000000000000000000000000000000000000200000000000000000000000
                ])
            (packedWordAppend 2532
              freelyPackedNat%[
                  0x20000000200000000200000000200000000000020000,
                  0x0000000000000000000000000000200000002000000000020000000220000000,
                  0x2000020000000000000000002000000000000000000020000000000000000000,
                  0x0000000000000000002000000000000002000000000000000000000000000000,
                  0x2000000000000000000000000000200000000000000000000020000002000000,
                  0x0000000000000000000000000002000000000000000000200000000000020000,
                  0x0000000000000000000000000000000002002000000000000000000000000000,
                  0x0000000000000000000000200000000000002000000000000000000000000000,
                  0x0000002000000000000000000000000000000000020000000000000000000000,
                  0x0002000000000000002000000000000000000000000000200000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000202000000000000000020200000000000,
                  0x0002000000000000000020000000000000000000000000000000020000000000,
                  0x0000000000000002000000000020000000000000000000200000000020000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000000020000000000000200020000000000000000000020,
                  0x0000000000000000200000000000000000002000000000000202000000020000,
                  0x0000000000000000000000000002000000000000000000000000200020000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x2000000000000200000000000000000000000000000000000200002000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5060
            (packedWordAppend 2532
              freelyPackedNat%[
                  0x2000000000020200200000020000000000000002002000000000,
                  0x2000020000000000000020000000000002000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000002000000000000,
                  0x0000000200000000000000000000000000000020000000002000000000000000,
                  0x0000000000000020000200000000000000000000020000000000002200002000,
                  0x0000000002000000200000000000000000000000000000000000000000000000,
                  0x0020000020000000000000000000200000002000020000000000000000002000,
                  0x0000020000000000200000000000000000000000000000000000200000000000,
                  0x0000020000000000020000000000000000002000000002000000000000000000,
                  0x0000002000000002000002000000000000000000020000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000,
                  0x0000000000000002000000000000000000000200000000000000020000000000,
                  0x0000000020000002000000000000002200000000020200000200000000000000,
                  0x0000020000000000002000000000000000000000000000000000000000000200,
                  0x0000002000000000000000000200000000000020000000000002000000000000,
                  0x0000000000000000002000002000200020000002020000000000000000000002,
                  0x0000000000000000000002000200000020000000200000000002000000020000,
                  0x0000000002200000000000000000200000000000000000000000000000000000,
                  0x0000000000000000202000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000002000000000
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x2000000020000000000000000000000000,
                  0x0000002200000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0020000000000000000020000000202002000000000000000000200000000000,
                  0x0000000000200000000000000000020000000000000020002200000000000200,
                  0x0000000000000000000000020000000000002200020000000000000020000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000200000000000000000000,
                  0x0000000000000020000020000000000000000002000000000000000000000000,
                  0x0000000000000000000000000022200020000000020002000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  0x0000000000000000200000000000000000000200000000000200000000000000,
                  0x2000000000000020000000000000000000200002000000020000000000000000,
                  0x0000000000000000000000000220000000000000000000000000000000020000,
                  0x0200000000000000000002000000000000000000000000000000200000000020,
                  0x0000000002020000000000000000000002000000000000000000000000000000,
                  0x0000200000200000000000000000020000000020000000000000000000000000,
                  0x0002200000000000200000000020000000000000002000000000000222000000,
                  0x0000000000000000000200000000000000000000000200000000000000000020,
                  0x0000000000020000000000002000000000000000000000000000000000000000
                ]))

/-- Chunk 14 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk14 : ℕ :=
  packedWordAppend 10108
          (packedWordAppend 5052
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20200000000000000000020000000000000000000000000000000000,
                  0x0000000002000000000000000000200000000000020000000202000000000000,
                  0x0000000000000000000000020020000000000000000000000000000000020000,
                  0x2000000000000000000002000200000000000000000000000000000000000000,
                  0x0000000200000000002000000000200002000000000000000000000000000000,
                  0x0000000000000000000000020000000020000000002002000000000000000000,
                  0x0000000000000000020000200000000000000000000000000000000000000200,
                  0x0000000000000002200000000000000000000000000000000000002000000000,
                  0x0000000002000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000002002000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200002000000000000000000000000000000000200000020,
                  0x0000000000020000000000000000002000000000000000000000000200000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000200200000000000000000000000200000000000000200000000000000000,
                  0x0000000020000000000200000000000000000000000020000000000000000002,
                  0x0000000000000000000000000000000000000000000000020000000000200000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000200002000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000
                ])
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000200002,
                  0x0200000000002000000000200200000000000000002000000000000000000000,
                  0x0000000000000000020000000000002000202000000000000000000020000000,
                  0x0000000000000000000000000000000000000200000000000000000200000000,
                  0x0000000000200000000000000000000000000000000000002000000000000000,
                  0x0002000000000000200000000000000000000000000000000200000002000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x2000000000000000000020000002000002000020000000000000000000020000,
                  0x0000000000000000000000000000000000002000000002000000000000000000,
                  0x0020000200000000000000000000002002000000000200002000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000020000000000000000,
                  0x2000000000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000200000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000002000200000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000000200000000000020000000000000,
                  0x0000000000000000000000000000002000000000200000000200000000020000,
                  0x0020000000000000000000000000000000000000000000000000200000000000,
                  0x0002000002000020000000200000020000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000020000000000000000
                ]))
          (packedWordAppend 5052
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x200000000000000000000000000000002000000000200000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0020000200000000000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000020020000000002000002002000000000000000000000000,
                  0x0000020000020000000000002000000000000000200000000000000002000000,
                  0x0000000000000000020000000000000000000020000000000000000020000000,
                  0x0000020000000000000000000000000200000000000000000020000000000000,
                  0x0000000020000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000200000200000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000020000002000,
                  0x0000000000002000000000000020000000000000000000200000000000000000,
                  0x0000000020000000200002000000000000000000000000000000000000000020,
                  0x0000000000020000000020000000000000000200000000000000000000000000,
                  0x0020000000000000000000000000000000000000002200000000000000000000,
                  0x0002000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x200200200200000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200020000002020000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000200000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000002000000000000200000000000000000000000,
                  0x0000000000000200000000000000000020000000000000020000000000200000,
                  0x0000000002000000000000000000000000000000200002000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000020,
                  0x0000000000000020000000000000000000000200000000000000000200000000,
                  0x0000200000200000000000000000002000000000000002002000000000000020
                ]
              freelyPackedNat%[
                  0x200000000000000000000000,
                  0x2000000000000000000000000000000000000002000000000000200000000020,
                  0x0200000000020020000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000020000000000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000200000000000000000020000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000200000000000200000000000,
                  0x0002000002000020000000002000200000020000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000020000000202002000
                ]))

/-- Chunk 15 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk15 : ℕ :=
  packedWordAppend 10104
          (packedWordAppend 5052
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x2000002000000000000200000000000000000200000,
                  0x0000000000000000000020200000000000000002000000000000000000000000,
                  0x0000000000000000000000000020000000000000002000000000000000000000,
                  0x0000000000000000000000000002000002000200000200000000000020000000,
                  0x0000000000002000000000000000000000000000000000000002000200000000,
                  0x0000000000000000000000000020000020000000000000000000000000000000,
                  0x0000000000002000000000020200000000000000000000000000000002000000,
                  0x0000000000000002000000002000000000000000000000000020000000000000,
                  0x0002000000000000000000000002000000000020000000000000000000000200,
                  0x0020200000000002000000000000000000002000000200000000000000020000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000200000000,
                  0x0000000000000000000000020000000002000000000000200000000000000000,
                  0x0000000000000000000020000000000000000000000002000000000000000000,
                  0x0000000000000000000200000000000000000020000000000002000000200000,
                  0x0000000000000000000000000000200000200000000000000000000000020200,
                  0x0000020020000020000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000200000020000000,
                  0x0000000000000200000000000020000000000000000020000002000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000002,
                  0x0000000000002000000000000000200000000000000000000000002000000000
                ])
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000020000000,
                  0x0002000000000000000000000000000000000000000000000200000200000000,
                  0x0000002000000000020000000000000000200000000000020000000000000000,
                  0x0000000000000000000020000000000000000002000000000000000000000000,
                  0x2200000000000020000000000000000020000000002000000000000000202000,
                  0x0000000000000000000000000000000000000000000000000020020000000000,
                  0x0000000000000000200000000000000000000000000000000000000002000000,
                  0x0000000000000000020000000000000020000000000000000000200200000000,
                  0x0000000200000000000000000200000020000000000002000000000000000000
                ]
              freelyPackedNat%[
                  0x2000002000000000000000000000000000000000020020000020000,
                  0x0000000020000000000002000000000000000000000000000000000000000000,
                  0x0000000002000000000000000020000000000000000000000020000000000000,
                  0x0000000000000000000000000200002000000000000020000202000000000020,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000020000000000,
                  0x0020000020000000000002020000000000000000000000000200000000020020,
                  0x0000000000000000200002000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000020020000000000000000002000000000,
                  0x0002000200000000000020000000000000002000000020000000000002000000
                ]))
          (packedWordAppend 5052
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x20000020000002000200000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000002000,
                  0x0000000002000000200000000002000000200000000000000020020000000002,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000002000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000000000002000000000000000000200000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000002000000000000200002000000000000000000000000000000000000,
                  0x0000200000002000000000000000000000000000000000000000000200000000
                ]
              freelyPackedNat%[
                  0x200000000000000020020000000002002000000,
                  0x0000000000000000200000000000020000200000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000002000002000000000000000000000,
                  0x0000000002000200200000000000020020000000000000002000000000000000,
                  0x0000000000000000000000000000000000000020000002000000000000000000,
                  0x0020000000000000000000000000000200000000000000000000200000000000,
                  0x0200000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000020000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000020000020000000000000
                ])
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000200000000000000020020002000000000000000002200,
                  0x0000000000000000000000000020000000000000000000000000002000000000,
                  0x0002000000000000000000000002000000000000000000000000000000000000,
                  0x0020200000000000020000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000020020000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000020000000000000020000000000,
                  0x2020000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000
                ]
              freelyPackedNat%[
                  0x200000000000000020000000000000000000000200000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000002000000,
                  0x0000002000000000000000000000000000000000000000000000200000000020,
                  0x0000000000000000020020000000000000000200000000000000000000000200,
                  0x0000000000000000220000000000000000000000000000000000000200000000,
                  0x0000002002000000000000000000000020000202000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0000000020020000002000000000000000200000000000000000000000000000,
                  0x0000000200000000000000200000020000000000000000002000000000000000
                ]))

/-- Chunk 16 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk16 : ℕ :=
  packedWordAppend 10120
          (packedWordAppend 5060
            (packedWordAppend 2532
              freelyPackedNat%[
                  0x200000000000000000200020000000000000000000000000000000000,
                  0x2000002000000000000000000200000000000020000002000000000000000000,
                  0x0000000000000002002000000000200000000000000000000000000000000000,
                  0x0020000000000000000000000000200000000000000000020000000000000000,
                  0x0000000000000000220000000000000000000000000000000000002200000200,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x2000000002000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002200000000000000000,
                  0x0000000200000000000000000002000000000000000000000000000200000000
                ]
              freelyPackedNat%[
                  0x200000002000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000002000000,
                  0x0000002000000000000000000000000000000002000220002000000000000002,
                  0x0000000000000000002000000000000000002000200000000000020020020020,
                  0x0000002000000000000000000000000002000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000200,
                  0x0000000000000002000000020000000000220000020000000000002000000000,
                  0x0000000002000000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x22000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000002000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000002000000000000000000000000000000200,
                  0x0000020000000000000020000000000000000000002000000000000000000000,
                  0x0000000000000200020000000000000000000000000000000002200000000000,
                  2 × 0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000002002000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000200000000000000000000000000000002,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  0x0000000002000200000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000200000000000000000000000000020000002000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000200000000000200000000000000000000,
                  0x0000000000000020000020000000000000000000000000000000000000200000,
                  0x0000000000000000000000000020000000000000000000000000002000000000,
                  0x0000002002000000000020000000000000200000000000020000000000002000
                ]))
          (packedWordAppend 5060
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20000000000000000000000,
                  0x0000000000000000002002000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000002000000002000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  0x0000000000000200020000200000000000000000000000000000000000002020,
                  0x0000000000000000000000000000000000000000000000002200000200000000,
                  0x0000000000020000000000000000000000000000020000000200000000200200,
                  0x0002000000000000000000000000000000000000002000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000200000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000002200000000000000000000000000000000000000000020000002000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000200000000000000200000022000000000000000002000000000000000000,
                  0x0000000000000200000000000002000000020000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000002,
                  0x0000000020000000020000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x2000200000000000000200000000000,
                  0x0200000000000000000000000000000000000000000000000000000000002000,
                  0x0200000000000000000000000000200000020000000000000000000000000000,
                  0x0000002000000002200000000000000000200000000000000000020000000000,
                  0x0000000002000000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000002,
                  0x0000000000000000000000000200000000000000000022000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000020000000000000000000000000000000002000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000200000000000000000020,
                  0x0000002000000000002000000000000000000000000220000000000000000000,
                  0x0000000000200000000000000000000000002000000000000000000020000000,
                  0x0000000000000000000020000000000000000000000000200000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000200,
                  0x0000000000000002000000000000200000220000000000000000000000000000,
                  0x0200020022000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000200000000000000000000000000000020000000000002000000000000,
                  0x2000000000000020000000000000000000000000000000000000000020000000
                ]))

/-- Chunk 17 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk17 : ℕ :=
  packedWordAppend 10120
          (packedWordAppend 5060
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x2000200000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000002000000000000020,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000200000000000000000002000000000002000000000000000000000000200,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000020000000000002000,
                  0x0020000000000000000000000000000002000000000000000000020000000000,
                  0x0000000020000000000000000000000000000000000000000200020000000000,
                  0x0000000200000000000000002000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000002000200000000
                ]
              freelyPackedNat%[
                  0x200000000000000000020000000000000000000200000000000,
                  0x0000000200000200000000000020000000000000000020000000000000000000,
                  0x0000002000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000020000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000002000200002000000000000000,
                  0x0000000200000020000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000002000000000002000,
                  0x0000000020000000000000000000000000000000000000000200200000000020
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20000002000000000000000000000000000000000200000000000020,
                  0x0000000000000200000000000000000020000000000000000000000000000000,
                  0x0000000000002000000000000000000200000000000000000000000000000000,
                  0x0000002000000000000000000000200000000000000000000000000000200000,
                  0x0000000000000000000002000000000000220000000000000000020000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000020000000200000000002000000000000000,
                  0x0000000000000000000000000000000000000000020000000200000000200200,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000002000000000000000000000000020000000000000000
                ]
              freelyPackedNat%[
                  0x2000000200000000000020000000000000000000000,
                  0x0000000000200020002000200000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x2000000200000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000200000200000020000000000000000000000000000000,
                  0x0000000002000200000000000000000000000000020000000000000000000000,
                  0x0000000000000000000002000000000000000000200000000000000000000000,
                  0x0000200000000000000000000000002000000000000000002000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000002000,
                  0x0000200000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5060
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x202000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000200000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000002000000000000000200000000000020000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000002000000000000000,
                  0x0000000000000000020000000020000000020000000000002000002000000000
                ]
              freelyPackedNat%[
                  0x20000002000000000000000000000000020002000000000000000,
                  0x0000000000200000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000020000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000000220000000000000000,
                  0x0000000000000000000000000000200000000000000200000000000020000000,
                  0x0200000000020020000000000000000000000000000000000200000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000200000000000000000000000000000020000020000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000020000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000200,
                  0x0200000000200000000000000000000000000000002000002000000000000200,
                  0x0000000000000000000000000000200000000000000000000002000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000020000000020000000000000000000000000000000000,
                  0x0000020000200000000000000200000000000000000000000000000000000020,
                  0x0000020000000000002000002000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000020000000002000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000220000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000002200000000000000000200000000000000000000000000020000220000,
                  0x0000000000000000000000000000000000200000000000000000200000020000,
                  0x0000000000000000000020000002000000200000000000000000000000002000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000002000000
                ]))

/-- Chunk 18 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk18 : ℕ :=
  packedWordAppend 10028
          (packedWordAppend 5016
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000200000000000000000000000002000000000000,
                  0x0000000022000000000000000000000000000000000000200000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000220000000000000000000000000020000000000000000000000000,
                  0x0000000000002000002000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000200000000000020000000,
                  0x0000020000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000002000000200000002000000,
                  0x0000000000000000200000000000000000000000000000000000000000000002,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000200000200000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000020,
                  0x0020000000000000000000000000200000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000200000000000000000000
                ])
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x20000000000002000000000000000000000000002000000000000000000000,
                  0x0000000000000000200000000000200002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000200000000000,
                  0x0000000000000000000000200000000000022000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000200000000000000000000000000000002000000000000000000000000,
                  0x0020000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000200000000000000000000000020000000000000020000000,
                  0x0000000000000000002000000000000000200000000200020000000000000000,
                  0x0000200000000000000000002000002000000000000000000000000002000000,
                  0x0000000000000000000020000000000002002000000000000000000000000000,
                  0x0000000200000000000000002000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5012
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x20000000020000000000000000,
                  0x0020000000000202000000000000000000000000000000000000000000020000,
                  0x0000000000000000200000000000000000000000200000000000000000000000,
                  0x0020000000000000000000000000200000002000000000000000000000000000,
                  0x0000000000020000000000000020000000000020000000000000200000000000,
                  0x0000000000000000020000000000000000000020000000000000200000000000,
                  0x0000000000000000000000000020000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000020000000000000000000,
                  0x0000000020000000000000002000000002000200000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000020002000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000002000200000020000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2504
              freelyPackedNat%[
                  0x20000000000000020000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000020000000000002000000000000000000000000000000000000000020,
                  0x0000000000000000020000000000002000000000000000000000000200200000,
                  0x0000000000000000000000000000000000000000000000000002000002000020,
                  0x0000000000000000000000000000000000000000000000000020000000000002,
                  0x0000000002000000000000000000000000000000000000020000000000000000,
                  0x0020000002000000000002020000000000000000000000000000000000000000,
                  0x0200000000200000000000000000000000000000000000000000000000000200,
                  0x0000000000200000000000200000000000000000000000000000000000000020
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000002020000000000000000,
                  0x0000000000000000000000000000020002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000200200000,
                  0x0000002000002000000000000000000000002000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000200000000000000000000000000000200000000000000000200000000000
                ]))

/-- Chunk 19 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk19 : ℕ :=
  packedWordAppend 10028
          (packedWordAppend 5012
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x200000000000000000000200,
                  0x0000000000000000020000000000000000000000000000000000000000000020,
                  0x0002000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000002020000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000200000000000000000000000000000000,
                  0x0000000000000002000000000000000020000000000000000000000000000000,
                  0x0000000000000000200000000000020000000000000000002000000000000000,
                  0x0002000000000000002000000000000000000000000000020000000000000000,
                  0x0000000000000000002000200000000000000000000200000000000000000002,
                  0x0000002000000000000000000000000002000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000200000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000020000200020000000000000000000020000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000
                ])
            (packedWordAppend 2504
              freelyPackedNat%[
                  0x200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000002000000000000000000000000000,
                  0x0000000000000000000202000000000200000200000000000000000000000000,
                  0x0200000220000000000000200000000000000000000002000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000200000000200000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000002000000000000000000000000020000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000002000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000200200000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000022000000000000020000,
                  0x0000020020000000000000000000000002000000000000200000200000200002,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x2000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000002,
                  0x0000000000000000000000002000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5012
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000,
                  0x0000002000000000000000000002000000000000000000000000000020000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000200000000000200000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000200000000000000000000000000000000000002000000,
                  0x0000002000000000000000000000000000000000000000000020000002000002,
                  0x0000000000002000000000000000000000200000000000002000000000000000
                ]
              freelyPackedNat%[
                  0x200000000200000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000000000200000000000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000020000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000020000000000000000002000000000000200,
                  0x0000000000000000002000000000000000000000020000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000020000000
                ])
            (packedWordAppend 2504
              freelyPackedNat%[
                  0x200000002020000000000,
                  0x0000000000000000000000000000000000000200000020200000000000000000,
                  0x0200000000000000000000000000000000000000000000002000000000000000,
                  0x2000000000000000000000000000000000000002000000000000000000002000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000020000000000000000000000000000000000000000200000000000,
                  0x0000200000000000000000000000000000000020000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000020000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  0x0000000002000000000200000000000000000000000000000000000022000000,
                  0x0000000000000000020200000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000020000000000000000020000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000022000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000200000000000000000000,
                  0x2000000000000000000000002000000000002000000000000002000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000
                ]))

/-- Chunk 20 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk20 : ℕ :=
  packedWordAppend 10108
          (packedWordAppend 5052
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000200000000000000000000000000000000000000,
                  0x2000000000000200000000000000000020200200000000000000020000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000
                ]
              freelyPackedNat%[
                  0x20000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000020000,
                  0x0200000000000000000000000000000000202000000000000000202000000000,
                  0x0000000000000000000000000000020000000000020000000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000200000000000000000000000000,
                  0x0000000000000020000000000200000002000000000220000000000000000000,
                  0x0000000000000000000020000000000000200000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x2000000020000000002000000000000002000000,
                  0x0000000000000000020200000000000000000000000000000000000000000000,
                  0x0000000000000000002200000020000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000,
                  0x0000000000000000000000000200000000002000000000000000000000200000,
                  0x0000000000000000002000000000000000000000000000000000000002000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000202,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5052
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000200000000000000000000000000000000000002000000020,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002020000000000,
                  0x0000000000000000000020000000000000000000000000200000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000200000000000000000000000000000002020000000000000000000,
                  0x0000000000020000000000202000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000022000000000002000000000000002000020000000000000000000000,
                  0x0000000000000000200000000000000000202000000000000020000200000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000020000000200000000002200000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000
                ])
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x200000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000002000000000000000000,
                  0x0000000000000020000000200200000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000200000000000000000000000000000,
                  0x0000000000000000000000002000000000000000002000000000000000000200,
                  0x0000000000000000020000000000020000002000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000200000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000200000000000000000002000000000000000000000002000000,
                  0x0000000020000000000000200000000000000000000000200000000000000000,
                  0x0000200200000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000200000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000020,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0020000000000000000020000000000000000000000000000000000000000000
                ]))

/-- Chunk 21 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk21 : ℕ :=
  packedWordAppend 10108
          (packedWordAppend 5052
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000202000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0002000020000000000000000000000000000000020000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000002000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000002000000020000000200000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000,
                  0x0000000000000000000000000000020000000000000000002000000000000000,
                  0x0000000000000000000000020000000000002000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000200200000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000002000000000000000,
                  0x0000000000000002000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000020,
                  0x0000000000200000000000000000000000000020000000000000000000000002
                ])
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000002000000000000020000200000000000000000000,
                  0x0000000000202000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0200000000000002000000200000000000000002000000000000000000000000,
                  0x0000000020000002000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000020000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000,
                  0x0200000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000202000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000200000000000000000000,
                  0x0000000000020000200000000000000000000000000000000000000002000000,
                  0x0000220000002000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000
                ]))
          (packedWordAppend 5052
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20020000000000000000000000000000000000000200000000000000000,
                  0x0202000000000000000000000200000000000000000000000000000000002000,
                  0x0000000000200000000002000000000000200000000000200000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000002000000000000200000,
                  0x0000000000002000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002002000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000200002000,
                  0x0000000000000000000000000000000000000200000000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000020000000000,
                  0x0000000200000000000000000000000000020000000000200000000000000000,
                  0x0000000000000000000000000000000000200000020000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000002000000,
                  0x0000000000000000020000000200000020000000000000000000000000000000
                ])
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x2000000000000000000000000,
                  0x0000200000000000000000000000000000000000200000000000000000000200,
                  0x0000000000000000000000000000000000002000000000000000000220000000,
                  0x2000000000020000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200200000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000002002000000000000000,
                  0x0000000000000000000000200000000000000000020000000000000000002000,
                  0x0000000000000000000000000000000000200200000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000200000000000000
                ]
              freelyPackedNat%[
                  0x200002000000020000000000000000000000000000,
                  0x0020000000000000000022200000000000000000000000000000000000002000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000002000000020000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000002000000020,
                  0x0000000000000002000000000000200000000000000000002000000200000000,
                  0x0020200000000000000000020000000000000000000000000000000000000000
                ]))

/-- Chunk 22 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk22 : ℕ :=
  packedWordAppend 10116
          (packedWordAppend 5060
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0020000000000000000000000000000000000020020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000020000200000002000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000002000000000000000000000200000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000002,
                  0x0000000000000000000000000000200200000000000000000000000000020000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000020000002000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000020000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000020000000000
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20000,
                  0x0000000000002000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000020200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000002000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000,
                  0x0000000000000000000000000000200000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000200000000000020000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000200000000000000
                ]))
          (packedWordAppend 5056
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20000000000000000000000000000000000200000000000000000,
                  0x0200000000020000000002000000000000000000000000000000000000202000,
                  0x0000000000000020000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000020000000000000000,
                  0x0000000002000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000020000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0002000000000000000000000000000000000000002000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000002000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x2000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000200000000000020000000000000000000000020,
                  0x0000000000000000000000000000000000000000000002000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000002000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002
                ]))

/-- Chunk 23 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk23 : ℕ :=
  packedWordAppend 10116
          (packedWordAppend 5056
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000200000000000022000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000020200000000000000000000020000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x2000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000002000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000020000000,
                  0x0000020000000000000000000000000000000000000000000000000000000020,
                  0x0000000002000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000002000000000000000000000020000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000020000200000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000020000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000002000,
                  0x0000000002000000000000002000000000000200000000000020000000000000
                ]
              freelyPackedNat%[
                  0x2000000000,
                  0x0000000000000000000000200000000020000000000000020000000000000000,
                  0x0000000000000000000000000000000000022000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000000002200000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000002
                ]))
          (packedWordAppend 5056
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20000000000000200000000000000000002000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000002200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000020200000000000000000000002000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000,
                  0x2000020000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000200000000000002000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000002000000,
                  0x0000000000000000000000200000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000020000000000000000200000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x2000000000000000000000000000000200000000000000000000000000000000
                ])
            (packedWordAppend 2528
              freelyPackedNat%[
                  0x20200000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000020000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000200000020000000000000000000000000200000000000,
                  0x0000000000000000000000000000200000020000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000020000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000200
                ]))

/-- Chunk 24 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk24 : ℕ :=
  packedWordAppend 10076
          (packedWordAppend 5040
            (packedWordAppend 2520
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000002000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000002000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000200000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000200000000000
                ])
            (packedWordAppend 2520
              freelyPackedNat%[
                  0x200000000000000000000000000020000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000020000200000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000200,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000
                ]))
          (packedWordAppend 5036
            (packedWordAppend 2520
              freelyPackedNat%[
                  0x200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000200002000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000
                ]
              freelyPackedNat%[
                  0x20000000000002000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2516
              freelyPackedNat%[
                  0x2000000000000200000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000002000000000000000002000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000
                ]))

/-- Chunk 25 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk25 : ℕ :=
  packedWordAppend 10076
          (packedWordAppend 5036
            (packedWordAppend 2520
              freelyPackedNat%[
                  0x200000000000020000000000000000,
                  0x0000000000000000000000000000000002000000000000000002000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000020000000000000000000000200000000000000000000000,
                  0x0000000000000000000000000002200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000020000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000200000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2516
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000020,
                  0x0000000000002000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000002000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000200000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200020000000000002000002,
                  0x0000000000000000000200000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5036
            (packedWordAppend 2520
              freelyPackedNat%[
                  0x20000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000002000000000000000002000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2516
              freelyPackedNat%[
                  0x200000000000000000000000000220000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x2000000000000000000000000000022000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000200000000000000000000,
                  0x0000002000020000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000220,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000020000020000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000
                ]))

/-- Chunk 26 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk26 : ℕ :=
  packedWordAppend 10088
          (packedWordAppend 5044
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000200000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000002000002000000000000000000000000000000000000000002000
                ]
              freelyPackedNat%[
                  0x20000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000002000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000
                ])
            (packedWordAppend 2520
              freelyPackedNat%[
                  0x200000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002020000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000200000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  0x0000200000000020000000000000000000000000002000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000
                ]))
          (packedWordAppend 5044
            (packedWordAppend 2520
              freelyPackedNat%[
                  0x2000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000002000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000020020000000000000000000000002000000,
                  0x0000000000200000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000002000000000000000000020000000000000000000,
                  0x0000002000000000000000000002020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000002000000000000000000000
                ])
            (packedWordAppend 2520
              freelyPackedNat%[
                  0x200000000000000000000000000020000000000002000000002,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000020000000000000000000000000200000000000000,
                  0x0000200000002000000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000002000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000020000000000000000000
                ]))

/-- Chunk 27 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk27 : ℕ :=
  packedWordAppend 10088
          (packedWordAppend 5044
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000202000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000200000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000020000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2520
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000020000000000000,
                  0x0000000000000000000000200002000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5044
            (packedWordAppend 2520
              freelyPackedNat%[
                  0x200000000000000000000000002000,
                  0x0000000000000000000000000000000000200000000000000000000000200000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000200000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000002000000000020000000000000000000200000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000020000000200000000000000000020000000000000000000000200000,
                  0x0000000000000000000000200000000000000002000000000000000000000000
                ])
            (packedWordAppend 2520
              freelyPackedNat%[
                  0x200000000000020,
                  0x0000000000000000000000002000000000000000000000000000000002000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000020,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000002000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000002000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))

/-- Chunk 28 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk28 : ℕ :=
  packedWordAppend 10084
          (packedWordAppend 5040
            (packedWordAppend 2520
              freelyPackedNat%[
                  0x2000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000002000000000000200000002000000000000000000000,
                  0x0000000000000000000000000020000000000000000002000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000200000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2520
              freelyPackedNat%[
                  0x2000000000020000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000020000000020000000000000,
                  0x0000000000000000000000000020000200000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5040
            (packedWordAppend 2520
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2520
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000002000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000002000000000000000000000002,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000020000
                ]))

/-- Chunk 29 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk29 : ℕ :=
  packedWordAppend 10084
          (packedWordAppend 5040
            (packedWordAppend 2520
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000020000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000000000000000000020202000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2520
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000002000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000202000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000200000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5040
            (packedWordAppend 2520
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000200000000000000000000000000000000000000000000000002,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2520
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000
                ]))

/-- Chunk 30 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk30 : List ShiftMaskRow :=
  [
   ⟨1,
    (packedWordAppend 20252 candidate27AlternateSparse767Via20254MasksChunk0
      candidate27AlternateSparse767Via20254MasksChunk1)⟩,
   ⟨2,
    (packedWordAppend 20244 candidate27AlternateSparse767Via20254MasksChunk2
      candidate27AlternateSparse767Via20254MasksChunk3)⟩,
   ⟨3,
    (packedWordAppend 20252 candidate27AlternateSparse767Via20254MasksChunk4
      candidate27AlternateSparse767Via20254MasksChunk5)⟩,
   ⟨4,
    (packedWordAppend 20208 candidate27AlternateSparse767Via20254MasksChunk6
      candidate27AlternateSparse767Via20254MasksChunk7)⟩,
   ⟨5,
    (packedWordAppend 20236 candidate27AlternateSparse767Via20254MasksChunk8
      candidate27AlternateSparse767Via20254MasksChunk9)⟩,
   ⟨6,
    (packedWordAppend 20236 candidate27AlternateSparse767Via20254MasksChunk10
      candidate27AlternateSparse767Via20254MasksChunk11)⟩,
   ⟨7,
    (packedWordAppend 20252 candidate27AlternateSparse767Via20254MasksChunk12
      candidate27AlternateSparse767Via20254MasksChunk13)⟩,
   ⟨8,
    (packedWordAppend 20212 candidate27AlternateSparse767Via20254MasksChunk14
      candidate27AlternateSparse767Via20254MasksChunk15)⟩,
   ⟨9,
    (packedWordAppend 20240 candidate27AlternateSparse767Via20254MasksChunk16
      candidate27AlternateSparse767Via20254MasksChunk17)⟩,
   ⟨10,
    (packedWordAppend 20056 candidate27AlternateSparse767Via20254MasksChunk18
      candidate27AlternateSparse767Via20254MasksChunk19)⟩,
   ⟨11,
    (packedWordAppend 20216 candidate27AlternateSparse767Via20254MasksChunk20
      candidate27AlternateSparse767Via20254MasksChunk21)⟩,
   ⟨12,
    (packedWordAppend 20232 candidate27AlternateSparse767Via20254MasksChunk22
      candidate27AlternateSparse767Via20254MasksChunk23)⟩,
   ⟨13,
    (packedWordAppend 20152 candidate27AlternateSparse767Via20254MasksChunk24
      candidate27AlternateSparse767Via20254MasksChunk25)⟩,
   ⟨14,
    (packedWordAppend 20180 candidate27AlternateSparse767Via20254MasksChunk26
      candidate27AlternateSparse767Via20254MasksChunk27)⟩]

/-- Chunk 31 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk31 : List ShiftMaskRow :=
  [⟨15,
      (packedWordAppend 20200
        (packedWordAppend 10100
          (packedWordAppend 5052
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000002000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000002000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000002000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x20000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000020000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000200000,
                  0x0000000200000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5048
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x2,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000002002000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000020000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x20,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000002,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000002000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 10100
          (packedWordAppend 5048
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000020000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000020000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000200020000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000220000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000
                ])
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x200000000000000000000200000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000020000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000,
                  0x0000200000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5048
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x2000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000
                ])
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x2000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000200000000000020000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000200000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 32 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk32 : List ShiftMaskRow :=
  [⟨16,
      (packedWordAppend 20072
        (packedWordAppend 10036
          (packedWordAppend 5020
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000
                ]
              freelyPackedNat%[
                  0x20000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000
                ])
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x20000000000000000,
                  0x0020000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2020000000000000000000000000000000000000000000000000000,
                  0x0000000000002000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5016
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x20000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000002000000000000000000000000020000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000020000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 10036
          (packedWordAppend 5016
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x200000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000020000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000020000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5016
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x200000000000200000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000202000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000
                ])
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000002000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000
                ]))))⟩,
   ⟨17,
    (packedWordAppend 20168 candidate27AlternateSparse767Via20254MasksChunk28
      candidate27AlternateSparse767Via20254MasksChunk29)⟩]

/-- Chunk 33 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk33 : List ShiftMaskRow :=
  [⟨18,
      (packedWordAppend 19780
        (packedWordAppend 9892
          (packedWordAppend 4944
            (packedWordAppend 2472
              freelyPackedNat%[
                  0x2000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2472
              freelyPackedNat%[
                  0x200000000000000000000000002000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020020000000000000000000020000000000000000000000000200000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000
                ]))
          (packedWordAppend 4944
            (packedWordAppend 2472
              freelyPackedNat%[
                  0x200000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000020,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2472
              freelyPackedNat%[
                  0x2000000,
                  0x0000000000000020000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020020002000000002000000000000002000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000200000000000000000000000200000000002000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 9888
          (packedWordAppend 4944
            (packedWordAppend 2472
              freelyPackedNat%[
                  0x200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000200000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000002000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000200000000000000000000000000002000000000000
                ])
            (packedWordAppend 2472
              freelyPackedNat%[
                  0x20000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000020020000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000002000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000002000000000000000000200000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4944
            (packedWordAppend 2472
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2472
              freelyPackedNat%[
                  0x2000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000020000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 34 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk34 : List ShiftMaskRow :=
  [⟨19,
      (packedWordAppend 20132
        (packedWordAppend 10068
          (packedWordAppend 5032
            (packedWordAppend 2516
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000002000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000020000020000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000
                ])
            (packedWordAppend 2516
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5032
            (packedWordAppend 2516
              freelyPackedNat%[
                  0x2000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000200000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020200020000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000002000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2516
              freelyPackedNat%[
                  0x200000000000000000200000000000000000000000002000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000002000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000020000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  0x0000000200000020000000000000000000000000000000002000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000020000000000000000000020000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 10064
          (packedWordAppend 5032
            (packedWordAppend 2516
              freelyPackedNat%[
                  0x2002000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2516
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000020000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000200000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5032
            (packedWordAppend 2516
              freelyPackedNat%[
                  0x2000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2516
              freelyPackedNat%[
                  0x20000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000200,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0002000000000000000000000000000000000000000000000200000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000020000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000,
                  0x0000020000000000000000002200000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 35 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk35 : List ShiftMaskRow :=
  [⟨20,
      (packedWordAppend 20060
        (packedWordAppend 10028
          (packedWordAppend 5016
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x200000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000,
                  0x0000000000000000000000000000200000000000000000000020000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5012
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x20000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000020000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2504
              freelyPackedNat%[
                  0x20000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000020000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000020000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000
                ])))
        (packedWordAppend 10028
          (packedWordAppend 5016
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2508 0x0 0x0))
          (packedWordAppend 5012
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x20000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2504
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000,
                  0x0000000000000000002000000000000020000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000020000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 36 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk36 : List ShiftMaskRow :=
  [⟨21,
      (packedWordAppend 19820
        (packedWordAppend 9912
          (packedWordAppend 4956
            (packedWordAppend 2476
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000002000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2476 0x0
              freelyPackedNat%[
                  0x200000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4956
            (packedWordAppend 2476
              freelyPackedNat%[
                  0x200000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2476
              freelyPackedNat%[
                  0x2000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000020000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000200000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 9908
          (packedWordAppend 4956
            (packedWordAppend 2476
              freelyPackedNat%[
                  0x200000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2476
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4952
            (packedWordAppend 2476
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2476
              freelyPackedNat%[
                  0x20000000000002000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 37 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk37 : List ShiftMaskRow :=
  [⟨22,
      (packedWordAppend 20076
        (packedWordAppend 10036
          (packedWordAppend 5020
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000002000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000
                ])
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x20000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5016
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000002000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 10036
          (packedWordAppend 5020
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x20000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5016
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x2,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2508
              freelyPackedNat%[
                  0x20000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000
                ]))))⟩]

/-- Chunk 38 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk38 : List ShiftMaskRow :=
  [⟨23,
      (packedWordAppend 18996
        (packedWordAppend 9496
          (packedWordAppend 4748
            (packedWordAppend 2376
              freelyPackedNat%[
                  0x200000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2372
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4748
            (packedWordAppend 2372 0x0
              freelyPackedNat%[
                  0x2000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2372
              freelyPackedNat%[
                  0x20000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000200000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 9496
          (packedWordAppend 4748
            (packedWordAppend 2376
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000002000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2372 0x0 0x0))
          (packedWordAppend 4748
            (packedWordAppend 2372
              freelyPackedNat%[
                  0x2000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000020000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2372 0x2000000000000000000000000000000000000
              freelyPackedNat%[
                  0x2000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩,
    ⟨24,
      (packedWordAppend 19504
        (packedWordAppend 9752
          (packedWordAppend 4876
            (packedWordAppend 2436
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  9 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2436
              freelyPackedNat%[
                  0x200000000000000000,
                  9 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4876
            (packedWordAppend 2436
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000
                ])
            (packedWordAppend 2436 0x2000000000000000000000000000000000000000000000000
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 9752
          (packedWordAppend 4876
            (packedWordAppend 2436
              freelyPackedNat%[
                  0x200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2436
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4876
            (packedWordAppend 2436
              freelyPackedNat%[
                  0x200000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2436
              freelyPackedNat%[
                  0x200,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000020000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 39 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk39 : List ShiftMaskRow :=
  [⟨25,
      (packedWordAppend 18596
        (packedWordAppend 9296
          (packedWordAppend 4648
            (packedWordAppend 2324
              freelyPackedNat%[
                  0x200000,
                  9 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2324
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0))
          (packedWordAppend 4648
            (packedWordAppend 2324 0x0
              freelyPackedNat%[
                  0x20000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2324
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 9296
          (packedWordAppend 4648
            (packedWordAppend 2324
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2324
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4648
            (packedWordAppend 2324
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2324
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩,
    ⟨26,
      (packedWordAppend 16300
        (packedWordAppend 8148
          (packedWordAppend 4076
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000000000000000000,
                0x0000000002000000000000000000000000000000000000000000000000000000,
                9 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000200000,
                4 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000000000000000000000,
                4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000200000000000000000,
                9 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 4072
            freelyPackedNat%[
                0x20,
                0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000020000000000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000020000000000000000000000000000000000000000000000000000000000,
                3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000002000000000000000000000000000000,
                4 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x2000000000000000000000000000000))
        (packedWordAppend 8148 (packedWordAppend 4076 0x0 0x0)
          (packedWordAppend 4072
            freelyPackedNat%[
                0x2000000000000000000,
                14 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x20000000000000000000000000,
                5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000002000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000
              ])))⟩,
    ⟨27,
      (packedWordAppend 18916
        (packedWordAppend 9460
          (packedWordAppend 4728
            (packedWordAppend 2364
              freelyPackedNat%[
                  0x2000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2364
              freelyPackedNat%[
                  0x200000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4728 (packedWordAppend 2364 0x0 0x0)
            (packedWordAppend 2364 0x0 0x0)))
        (packedWordAppend 9456
          (packedWordAppend 4728 (packedWordAppend 2364 0x0 0x0)
            (packedWordAppend 2364 0x0
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4728
            (packedWordAppend 2364
              freelyPackedNat%[
                  0x2000000000000000002000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x20000000000000000000000000000000000000000000000000000000000000000000000)
            (packedWordAppend 2364 0x0
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 40 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk40 : List ShiftMaskRow :=
  [⟨28,
      (packedWordAppend 18824
        (packedWordAppend 9412
          (packedWordAppend 4704
            (packedWordAppend 2352
              freelyPackedNat%[
                  0x2000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2352
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0))
          (packedWordAppend 4704
            (packedWordAppend 2352
              freelyPackedNat%[
                  0x200000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2352 0x0 0x0)))
        (packedWordAppend 9412
          (packedWordAppend 4704 (packedWordAppend 2352 0x0 0x0)
            (packedWordAppend 2352
              freelyPackedNat%[
                  0x2000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000020000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4704
            (packedWordAppend 2352
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2352 0x0 0x0))))⟩,
    ⟨29,
      (packedWordAppend 18632
        (packedWordAppend 9316
          (packedWordAppend 4656
            (packedWordAppend 2328
              freelyPackedNat%[
                  0x2000000,
                  9 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2328 0x0 0x0))
          (packedWordAppend 4656
            (packedWordAppend 2328 0x0
              freelyPackedNat%[
                  0x2000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2328
              freelyPackedNat%[
                  0x2000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000
                ]
              0x0)))
        (packedWordAppend 9316
          (packedWordAppend 4656
            (packedWordAppend 2328 0x0
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2328
              freelyPackedNat%[
                  0x20,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0))
          (packedWordAppend 4656
            (packedWordAppend 2328
              freelyPackedNat%[
                  0x200,
                  9 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2328
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0))))⟩,
    ⟨30,
      (packedWordAppend 16536
        (packedWordAppend 8268
          (packedWordAppend 4136
            (packedWordAppend 2068
              freelyPackedNat%[
                  0x20000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2068 0x0 0x0))
          (packedWordAppend 4132
            (packedWordAppend 2068 0x0
              freelyPackedNat%[
                  0x2000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2064 0x0
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8268
          (packedWordAppend 4132 (packedWordAppend 2068 0x0 0x0)
            (packedWordAppend 2064 0x0 0x0))
          (packedWordAppend 4132 (packedWordAppend 2068 0x0 0x0)
            (packedWordAppend 2064 0x0 0x0))))⟩,
    ⟨31,
      (packedWordAppend 13532
        (packedWordAppend 6764
          (packedWordAppend 3384
            freelyPackedNat%[
                0x20000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000200,
                12 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x20000000000000000002000000000000000000000000000000000000000)
          (packedWordAppend 3380 0x0
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000000000000000000,
                0x2000000000000000000000000000000000000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]))
        (packedWordAppend 6764 (packedWordAppend 3384 0x20000000000 0x0)
          (packedWordAppend 3380 0x0 0x0)))⟩,
    ⟨32,
      (packedWordAppend 17560
        (packedWordAppend 8780
          (packedWordAppend 4392
            (packedWordAppend 2196
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2196 0x0 0x0))
          (packedWordAppend 4388 (packedWordAppend 2196 0x0 0x0)
            (packedWordAppend 2192 0x0 0x0)))
        (packedWordAppend 8780
          (packedWordAppend 4388 (packedWordAppend 2196 0x0 0x0)
            (packedWordAppend 2192 0x0 0x0))
          (packedWordAppend 4388 (packedWordAppend 2196 0x0 0x0)
            (packedWordAppend 2192 0x0 0x0))))⟩]

/-- Chunk 41 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk41 : List ShiftMaskRow :=
  [⟨33,
      (packedWordAppend 17276
        (packedWordAppend 8640
          (packedWordAppend 4320
            (packedWordAppend 2160
              freelyPackedNat%[
                  0x2000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2160 0x0 0x0))
          (packedWordAppend 4320
            (packedWordAppend 2160 0x0
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2160 0x0 0x0)))
        (packedWordAppend 8636
          (packedWordAppend 4320 (packedWordAppend 2160 0x0 0x0)
            (packedWordAppend 2160 0x0 0x0))
          (packedWordAppend 4316 (packedWordAppend 2160 0x0 0x0)
            (packedWordAppend 2156 0x0
              freelyPackedNat%[
                  0x200000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩,
    ⟨34,
      (packedWordAppend 13076
        (packedWordAppend 6540
          (packedWordAppend 3268
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000000000,
                12 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 3268 0x0
            freelyPackedNat%[
                0x2000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000020000000000000000000000000000,
                9 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]))
        (packedWordAppend 6536
          (packedWordAppend 3268
            freelyPackedNat%[
                0x20000000000000000000000,
                12 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 3268 0x0 0x0)))⟩,
    ⟨35,
      (packedWordAppend 13212
        (packedWordAppend 6604
          (packedWordAppend 3304
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000000000000000,
                12 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 3300 0x0 0x0))
        (packedWordAppend 6604 (packedWordAppend 3304 0x0 0x0)
          (packedWordAppend 3300 0x0 0x0)))⟩,
    ⟨36,
      (packedWordAppend 19500
        (packedWordAppend 9752
          (packedWordAppend 4876
            (packedWordAppend 2436
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  9 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2436 0x0 0x0))
          (packedWordAppend 4876 (packedWordAppend 2436 0x0 0x0)
            (packedWordAppend 2436 0x0
              freelyPackedNat%[
                  0x2000,
                  9 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 9748
          (packedWordAppend 4876 (packedWordAppend 2436 0x0 0x0)
            (packedWordAppend 2436 0x0 0x0))
          (packedWordAppend 4872 (packedWordAppend 2436 0x0 0x0)
            (packedWordAppend 2436 0x0 0x0))))⟩,
    ⟨38,
      freelyPackedNat%[
          0x2000000000000000,
          33 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000020
        ]⟩,
    ⟨39,
      freelyPackedNat%[
          0x2000000000000000000000000000000000000000000,
          60 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨40,
      (packedWordAppend 19264
        (packedWordAppend 9632
          (packedWordAppend 4816
            (packedWordAppend 2408
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  9 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2408 0x0 0x0))
          (packedWordAppend 4816 (packedWordAppend 2408 0x0 0x0)
            (packedWordAppend 2408 0x0 0x0)))
        (packedWordAppend 9632
          (packedWordAppend 4816 (packedWordAppend 2408 0x0 0x0)
            (packedWordAppend 2408 0x0 0x0))
          (packedWordAppend 4816 (packedWordAppend 2408 0x0 0x0)
            (packedWordAppend 2408 0x0 0x0))))⟩]

/-- Chunk 42 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk42 : List ShiftMaskRow :=
  [⟨41,
      (packedWordAppend 20192
        (packedWordAppend 10096
          (packedWordAppend 5048
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000200000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x20000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000
                ]))
          (packedWordAppend 5048
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000
                ])
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x20000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000
                ])))
        (packedWordAppend 10096
          (packedWordAppend 5048
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x200000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000
                ])
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5048
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000020000000000000000000
                ])
            (packedWordAppend 2524
              freelyPackedNat%[
                  0x2000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000020000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000
                ]))))⟩,
    ⟨44,
      (packedWordAppend 13692
        (packedWordAppend 6848
          (packedWordAppend 3424
            freelyPackedNat%[
                0x200000000000000000000000,
                13 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 3424 0x0 0x0))
        (packedWordAppend 6844 (packedWordAppend 3424 0x0 0x0)
          (packedWordAppend 3420 0x0 0x0)))⟩,
    ⟨45,
      (packedWordAppend 10152
        (packedWordAppend 5076
          (packedWordAppend 2540
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000000000000000000,
                9 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 2536 0x0 0x0))
        (packedWordAppend 5076 (packedWordAppend 2536 0x0 0x0)
          (packedWordAppend 2536 0x0 0x0)))⟩]

/-- Chunk 43 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk43 : List ShiftMaskRow :=
  [⟨47,
      (packedWordAppend 12668
        (packedWordAppend 6332
          (packedWordAppend 3168
            freelyPackedNat%[
                0x200000000000000000000000,
                12 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 3164 0x0 0x0))
        (packedWordAppend 6332 (packedWordAppend 3168 0x0 0x0)
          (packedWordAppend 3164 0x0 0x0)))⟩,
    ⟨50,
      (packedWordAppend 8552
        (packedWordAppend 4276
          (packedWordAppend 2140
            freelyPackedNat%[
                0x20000000000000000000000,
                8 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 2136 0x0 0x0))
        (packedWordAppend 4276 (packedWordAppend 2136 0x0 0x0)
          (packedWordAppend 2136 0x0 0x0)))⟩,
    ⟨53,
      (packedWordAppend 9628
        (packedWordAppend 4816
          (packedWordAppend 2408
            freelyPackedNat%[
                0x20000000000000000000000000,
                9 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 2408 0x0 0x0))
        (packedWordAppend 4812 (packedWordAppend 2408 0x0 0x0)
          (packedWordAppend 2404 0x0 0x0)))⟩,
    ⟨82,
      (packedWordAppend 19864
        (packedWordAppend 9932
          (packedWordAppend 4968
            (packedWordAppend 2484
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2484
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000020000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000002000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000
                ]))
          (packedWordAppend 4964
            (packedWordAppend 2484
              freelyPackedNat%[
                  0x2000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000
                ])
            (packedWordAppend 2480
              freelyPackedNat%[
                  0x20000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 9932
          (packedWordAppend 4964
            (packedWordAppend 2484
              freelyPackedNat%[
                  0x2000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2480
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000
                ]))
          (packedWordAppend 4964
            (packedWordAppend 2484
              freelyPackedNat%[
                  0x2000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2480
              freelyPackedNat%[
                  0x2000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000000000
                ]))))⟩]

/-- Chunk 44 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk44 : List ShiftMaskRow :=
  [⟨123,
      (packedWordAppend 18964
        (packedWordAppend 9480
          (packedWordAppend 4740
            (packedWordAppend 2372
              freelyPackedNat%[
                  0x20000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2368
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4740
            (packedWordAppend 2368
              freelyPackedNat%[
                  0x20000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2368
              freelyPackedNat%[
                  0x20000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 9480
          (packedWordAppend 4740
            (packedWordAppend 2372
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2368
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002
                ]
              freelyPackedNat%[
                  0x2000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4740
            (packedWordAppend 2368
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2368
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 45 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk45 : List ShiftMaskRow :=
  [⟨164,
      (packedWordAppend 20028
        (packedWordAppend 10016
          (packedWordAppend 5008
            (packedWordAppend 2504
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000200000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2504 0x0
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000020000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5008
            (packedWordAppend 2504
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000020000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2504 0x0
              freelyPackedNat%[
                  0x20000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 10012
          (packedWordAppend 5008
            (packedWordAppend 2504
              freelyPackedNat%[
                  0x20000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000
                ])
            (packedWordAppend 2504
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000,
                  9 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 5004
            (packedWordAppend 2504
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000200,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2500
              freelyPackedNat%[
                  0x200000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩,
    ⟨205,
      (packedWordAppend 19784
        (packedWordAppend 9892
          (packedWordAppend 4944
            (packedWordAppend 2472
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2472
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4944
            (packedWordAppend 2472
              freelyPackedNat%[
                  0x2000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x20000000000000000000)
            (packedWordAppend 2472
              freelyPackedNat%[
                  0x200,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 9892
          (packedWordAppend 4944
            (packedWordAppend 2472
              freelyPackedNat%[
                  0x200000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2472
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4944
            (packedWordAppend 2472
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000020000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2472
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0))))⟩]

/-- Chunk 46 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk46 : List ShiftMaskRow :=
  [⟨246,
      (packedWordAppend 19372
        (packedWordAppend 9688
          (packedWordAppend 4844
            (packedWordAppend 2420
              freelyPackedNat%[
                  0x200000000000000000000000000000,
                  9 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2420 0x0
              freelyPackedNat%[
                  0x20000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4844
            (packedWordAppend 2420 0x0
              0x200000000000000000000000000000000000000000000000000000000000000000)
            (packedWordAppend 2420 0x0
              freelyPackedNat%[
                  0x2000,
                  9 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 9684
          (packedWordAppend 4844
            (packedWordAppend 2420
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2420
              freelyPackedNat%[
                  0x2000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000
                ]
              0x0))
          (packedWordAppend 4840
            (packedWordAppend 2420
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000,
                  9 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2420
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩,
    ⟨287,
      (packedWordAppend 17488
        (packedWordAppend 8744
          (packedWordAppend 4372
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0))
          (packedWordAppend 4372
            (packedWordAppend 2184 0x0
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)))
        (packedWordAppend 8744
          (packedWordAppend 4372 (packedWordAppend 2184 0x0 0x0)
            (packedWordAppend 2184 0x0 0x0))
          (packedWordAppend 4372
            (packedWordAppend 2184 0x20000000000000000000000000000000000000000000000000000
              0x0)
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0))))⟩,
    ⟨328,
      (packedWordAppend 16092
        (packedWordAppend 8048
          (packedWordAppend 4024
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000,
                15 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 4024 0x0
            freelyPackedNat%[
                0x2000,
                9 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]))
        (packedWordAppend 8044
          (packedWordAppend 4024
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000000000000000000,
                13 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x200000000000000000000000000000000,
                15 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 4020 0x0 0x0)))⟩,
    ⟨369,
      (packedWordAppend 16340
        (packedWordAppend 8168
          (packedWordAppend 4084
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000000000000000000000,
                15 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 4084 0x0
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000200000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]))
        (packedWordAppend 8168 (packedWordAppend 4084 0x0 0x0)
          (packedWordAppend 4084 0x0 0x0)))⟩,
    ⟨410,
      (packedWordAppend 13304
        (packedWordAppend 6652
          (packedWordAppend 3328
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000000000000000000000,
                12 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 3324 0x0 0x0))
        (packedWordAppend 6652
          (packedWordAppend 3324 0x0
            freelyPackedNat%[
                0x2000000000000000000,
                4 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3324 0x0 0x0)))⟩]

/-- Chunk 47 of the table `candidate27AlternateSparse767Via20254Masks`. -/
private def candidate27AlternateSparse767Via20254MasksChunk47 : List ShiftMaskRow :=
  [⟨451,
      (packedWordAppend 16912
        (packedWordAppend 8456
          (packedWordAppend 4228
            (packedWordAppend 2116
              freelyPackedNat%[
                  0x20000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2112 0x0 0x200000000000000000000000))
          (packedWordAppend 4228 (packedWordAppend 2112 0x0 0x0)
            (packedWordAppend 2112 0x0 0x0)))
        (packedWordAppend 8456
          (packedWordAppend 4228 (packedWordAppend 2112 0x0 0x0)
            (packedWordAppend 2112 0x0 0x0))
          (packedWordAppend 4228 (packedWordAppend 2112 0x0 0x0)
            (packedWordAppend 2112 0x0 0x0))))⟩]

private def candidate27AlternateSparse767Via20254Masks : List ShiftMaskRow :=
  candidate27AlternateSparse767Via20254MasksChunk30 ++
    candidate27AlternateSparse767Via20254MasksChunk31 ++
    candidate27AlternateSparse767Via20254MasksChunk32 ++
    candidate27AlternateSparse767Via20254MasksChunk33 ++
    candidate27AlternateSparse767Via20254MasksChunk34 ++
    candidate27AlternateSparse767Via20254MasksChunk35 ++
    candidate27AlternateSparse767Via20254MasksChunk36 ++
    candidate27AlternateSparse767Via20254MasksChunk37 ++
    candidate27AlternateSparse767Via20254MasksChunk38 ++
    candidate27AlternateSparse767Via20254MasksChunk39 ++
    candidate27AlternateSparse767Via20254MasksChunk40 ++
    candidate27AlternateSparse767Via20254MasksChunk41 ++
    candidate27AlternateSparse767Via20254MasksChunk42 ++
    candidate27AlternateSparse767Via20254MasksChunk43 ++
    candidate27AlternateSparse767Via20254MasksChunk44 ++
    candidate27AlternateSparse767Via20254MasksChunk45 ++
    candidate27AlternateSparse767Via20254MasksChunk46 ++
    candidate27AlternateSparse767Via20254MasksChunk47
private def candidate27AlternateSparse767Via20254Rows (r : Fin 40508) : Fin 1 × ℕ :=
  (0, ShiftMaskRow.select candidate27AlternateSparse767Via20254Masks r.val)
private def candidate27AlternateSparse767Via20254Tail :=
  periodicSquarefreeChoiceTail (P := 40508) (by decide)
    (fun _ : Fin 1 ↦ candidate27AlternateSparse767Via20254Option0)
    candidate27AlternateSparse767Via20254Rows
    (by
      intro r hs
      have h2 : r.val % 4 ≠ 0 :=
        prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      have hr : candidate27RadicalWord40508D20254D4Required.testBit r.val = true :=
        by
        rw [candidate27RadicalWord40508D20254D4Guard r]
        simp only [decide_eq_true h2]
      have hg :=
        detSeventyFourRadicalShiftMasks (by decide)
          candidate27RadicalWord40508D20254D4Criterion 875 17517 (by decide)
          candidate27RadicalWord40508D20254D4Values
          candidate27AlternateSparse767Via20254Masks (by decide +kernel)
          (by decide +kernel) (by decide +kernel) r hr
      simpa only [candidate27AlternateSparse767Via20254Rows,
        candidate27AlternateSparse767Via20254Option0, candidate27OrdinaryOption,
        DetSeventyFourLocalCriterion.radical, Bool.true_and, Nat.cast_one, mul_one,
        one_mul] using hg)
private def candidate27AlternateSparse767Via20254B (v : Fin 1) : BitPlane.InitialBatch :=
  (#[candidate27AlternateSparse767Via20254B0] : Array BitPlane.InitialBatch).getD v.val
    candidate27AlternateSparse767Via20254B0
private theorem candidate27AlternateSparse767Via20254Checked (v : Fin 1) :
    (candidate27AlternateSparse767Via20254B v).check
        candidate27AlternateSparse767Via20254C candidate27AlternateSparse767Via20254Step =
      true :=
  by
  fin_cases v
  · exact candidate27AlternateSparse767Via20254Check0

/-- Chunk 0 of the table `candidate27AlternateSparse767Via20254HeadPacked`. -/
private def candidate27AlternateSparse767Via20254HeadPackedChunk0 : List ℕ :=
  [freelyPackedNat%[0x4c00000000,
      0x48000441003c000380d0300002c0a0240002007018000140400c000080100000],
    freelyPackedNat%[0x6400000000,
      0x000000000060000000005c000000005800000000540000000000000000005000],
    freelyPackedNat%[0x8000000000,
      0x7c0000000078000000000000000000740000000070000000006c000000006800],
    freelyPackedNat%[0x9c00000000,
      0x98000000000000000000940000000090000000008c0000000088000000008400],
    freelyPackedNat%[0xb000000000,
      0xac000000000000000000a8000000000000000000a400000000a0000000000000],
    freelyPackedNat%[0xd000000000,
      0xcc00000000c800000000c400000000c000000000bc00000000b800000000b400],
    freelyPackedNat%[0xe400000000,
      0x00000000000000000000e000000000dc00000000d800000000d4000000000000],
    112173586448750440094580985295737863934659064086668474532238155091048984012800,
    freelyPackedNat%[0x10c00000000,
      0x000000000108000000000000000001040000000000000000010000000000fc00],
    freelyPackedNat%[0x12400000001,
      0x200000000000000000011c000000000000000001180000000114000000011000],
    freelyPackedNat%[0x13000000000,
      0x000000000000000000012c000000000000000000000000000000000000012800],
    freelyPackedNat%[0x14400000000,
      0x000000000140000000013c000000013800000001340000000000000000000000],
    freelyPackedNat%[0x15c00000000,
      0x000000000158000000000000000001540000000150000000014c000000014800],
    151386419273687144446830330154458230273887044066450485748734976000,
    freelyPackedNat%[0x18800000001,
      0x840000000180000000017c000000017800000000000000000000000000017400],
    freelyPackedNat%[0x1a000000001,
      0x9c00000000000000000198000000019400000000000000000190000000018c00],
    freelyPackedNat%[0x1b400000001,
      0xb000000001ac000000000000000001a8000000000000000001a4000000000000],
    freelyPackedNat%[0x1cc00000001,
      0xc80000000000000000000000000001c400000001c000000001bc00000001b800],
    194169537764077412562451704358591506660400904580911966230438477824,
    199106051435865931100751271089439411251463844456042778541990871040,
    205688069665336330901272876548610644208160965957039800297694816256,
    freelyPackedNat%[0x20800000002,
      0x040000000200000000000000000001fc0000000000000000000000000001f800],
    freelyPackedNat%[0x21800000000,
      0x0000000000000000000214000000000000000000000000000210000000020c00],
    203534564021434616478855271313670660737376944499195904,
    208024297051319233631980042381336642823297437727195136,
    191919254943409293393343278591517271404544,
    freelyPackedNat%[0x24000000000,
      0x000000000000000000023c000000000000000000000000000000000000023800],
    freelyPackedNat%[0x25400000000,
      0x00000000025000000000000000000000000000024c0000000248000000024400],
    273196960544292898577487792754873032591308870070681396786488044309904908877824,
    231969539877370525115312344147047890301149642005569536,
    285861720304882701667440298588816602886757975631248033204461137595504634363904,
    freelyPackedNat%[0x28400000000,
      0x000000000000000000000000000002800000000000000000027c000000000000],
    273153756515567138314368313661579878619492063317161210446602209280,
    freelyPackedNat%[0x2b000000000,
      0x00000000000000000002ac00000002a800000002a400000002a0000000029c00],
    freelyPackedNat%[0x2b800000000,
      0x000000000000000000000000000000000000000000000000000000000002b400],
    318428245402907500712351419831268866203439994168883529884994232497847113089024,
    320237496796952602968313505414652495156699801340912184921624880771884749160448,
    freelyPackedNat%[0x2d400000002,
      0xd0000000000000000000000000000000000000000000000002cc00000002c800],
    226543027189224590306539919360,
    freelyPackedNat%[0x2e800000000,
      0x00000000000000000000000000000000000000000000000002e400000002e000],
    341948513528949389610233065103781478135080263390497009990827248673464292212736, 0,
    259975728327832194693482422330101747154944,
    freelyPackedNat%[0x30c00000000,
      0x0000000003080000000304000000000000000003000000000000000000000000],
    220676381741154304,
    360041027472605855047515630307735647647550219103412219720723064743781262688256,
    300812113001995762236355227008996236462842641094017024,
    freelyPackedNat%[0x33000000000,
      0x0000000000000000000000000000032c00000000000000000000000000032800],
    0,
    freelyPackedNat%[0x33400000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0x33c00000000,
      0x0000000000000000000000000000000000000000000000000000000000033800],
    257491528171359097179017838592,
    312784734415010518942279813158608026734684059117551616,
    freelyPackedNat%[0x35400000003,
      0x500000000000000000000000000000000000000000000000034c000000034800],
    240942580064321536,
    freelyPackedNat%[0x36000000000,
      0x0000000000000000000000000000035c00000000000000000000000000000000],
    freelyPackedNat%[0x36800000000,
      0x0000000000000000000000000000000000000003640000000000000000000000],
    399844558147969498324629550687910706304950357595182120211956213308070077399040,
    302170741825793355555476651399410171772928,
    304893000761160863263183899334543543369728, 278536508839210561852302950400,
    412509317907938946196471973816583266020995850981756279074001491952525476102144,
    freelyPackedNat%[0x39800000003,
      0x9400000000000000000000000000000000000000000000000000000000000000],
    0,
    freelyPackedNat%[0x3a400000003,
      0xa000000000000000000000000000039c00000000000000000000000000000000],
    289677969192778984326395068416,
    freelyPackedNat%[0x3b000000000,
      0x0000000003ac0000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0x3b400000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0x3c800000003,
      0xc4000000000000000003c00000000000000000000000000003bc00000003b800],
    368158108450537245426763845852126250805071916902121472,
    freelyPackedNat%[0x3e400000003,
      0xe0000000000000000003dc000000000000000000000000000000000000000000],
    414667148444943922623052575647948716187351765189113055783914831872, 0, 259072, 0,
    freelyPackedNat%[0x40400000000,
      0x00000000040000000003fc00000000000000000000000000000000000003f800],
    387613618246703919756970885087975919935937390112145408,
    freelyPackedNat%[0x41800000000,
      0x0000000000000000000414000000000000000000000000000410000000000000],
    freelyPackedNat%[0x42400000000,
      0x000000000420000000000000000000000000000000000000041c000000000000],
    299489375220137984,
    439349716804762013255376771742812584830390476124165823514078609408, 274432,
    333005870567767293947864416256,
    492116379258593830550176686286923608376397434829307878918341374081103311142912,
    339195570764194195322360316928,
    499353384835926092764149872849966602617226808870574932420161140656599753293824, 0, 0,
    freelyPackedNat%[0x45c00000000,
      0x0000000000000000000000000000045800000000000000000000000000045400],
    315251973915934720, 0, 0,
    462386780607258897845546340298615491900148778243035941600959135744,
    freelyPackedNat%[0x46c00000000,
      0x0000000000000000000468000000000000000000000000000000000000000000],
    freelyPackedNat%[0x47400000000,
      0x0000000000000000000000000000000000000000000000000000000000047000],
    517445898779256748299082839257574088219300243974581270551326078535361798078464,
    392005286692921109909807547761396979891200, 0,
    freelyPackedNat%[0x49c00000004,
      0x9800000004940000000490000000048c00000004880000000484000000000000],
    freelyPackedNat%[0x4a000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0x4a400000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    405616581369758648448342532058667708055552,
    450469880664680221060412925261155403401156694009446400,
    546393921088585797154975585509746065182617740140991411561190474537340080488448,
    498587880868325430772955662314877203009768967286974698594628534272,
    415144487643921259197259776670326551740416,
    553630926665918059368948772072789059423447114182593946813656573537834651090944, 0,
    freelyPackedNat%[0x4d000000000,
      0x000000000000000000000000000004cc00000000000000000000000000000000],
    510106412769573873068040446592778656927171590485592262581898182656,
    513397421884681720809781333624836175841179748433248624266132324352, 0, 0, 0, 320512,
    469925390460829200707540006372262777008089926138331136, 0, 0, 322560,
    355784370562269184, 0, 0, 0, 0]

/-- Chunk 1 of the table `candidate27AlternateSparse767Via20254HeadPacked`. -/
private def candidate27AlternateSparse767Via20254HeadPackedChunk1 : List ℕ :=
  [432839170723826152517865966200352187351040, 0,
    freelyPackedNat%[0x4fc00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    396140812571321687967719751680,
    freelyPackedNat%[0x50400000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0x51000000000,
      0x0000000000000000000000000000050c00000000000000000508000000000000],
    486387744903724491178186312327978988941494350302412800,
    freelyPackedNat%[0x51800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 334848,
    freelyPackedNat%[0x52400000000,
      0x0000000000000000000520000000000000000000000000000000000000000000],
    495367210963934731431965390711959486296070333885579264, 0, 0, 0,
    546307513030640405995449768609040367654268307390348514631738195968, 0, 0,
    498360366316739247884110898477590779438515749694472192,
    freelyPackedNat%[0x53c00000000,
      0x0000000000000000000538000000000000000000000000000000000000000000],
    609717719890243091527241470786471611409656411837631878715469715690442039754752,
    460061760077108802602482469247750621888512,
    freelyPackedNat%[0x55000000000,
      0x000000000000000000000000000000000000000000000000054c000000000000],
    422137553396314673740601360384, 0,
    freelyPackedNat%[0x55800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0,
    freelyPackedNat%[0x55c00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 469589666350895079579456958255840132161536,
    570990081390976312503887194574931863579980055313848388105673900032,
    572635585947779702669929275529957975733992081240485792445315940352, 0, 0,
    394064967395275776, 395190867301761024, 0,
    freelyPackedNat%[0x58000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    361472, 438230773907024617314289975296, 0,
    freelyPackedNat%[0x58c00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0x59000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    647711999171237468150600197392347984554228976723868849689740741302403056271360,
    488645478898467633533405936272019151650816, 0, 445658414142736898963684720640,
    541761118938917740943087970166287702012497561074532352, 0,
    543257696615544585531328096538634993802345997414694912,
    451848114339163800338180714496, 412079365904400384, 0,
    663995261720235058132039867159194721596095068317032609413764583295376852779008,
    607191181651525029555184129259306443960047752506213109138443993088, 0, 0, 0, 0,
    669423015903234254792519757081476967276717098848234510853114157545747780730880, 0,
    555230318028559342237252682688246784299367396806754304,
    506340161978356433633501415858471098646528, 461751634653446842537373335552,
    freelyPackedNat%[0x5d800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 464227514732017603087171584000, 0, 0, 0, 385024, 0,
    567202939441574098943177736779193424670132708068156416, 0, 427841964600197120,
    428967864507039744, 0, 430093764413882368, 521312586122877726025889898585468899950592,
    0, 475368975085586025561263702016, 0, 0, 0, 0,
    524034845058245233733596895444923045642240, 0, 0, 0, 0,
    577678983177962011060861281718768891481282520666865664, 0,
    526757103993612741441303892304377191333888,
    freelyPackedNat%[0x61400000000,
      0x0000000000000000000000000000000000000006100000000000000000000000],
    0, 641746777355270356440437981197366696943266987597096146705957519360, 0, 0, 0,
    643392281912591562482592950379924047448249723462729726569306128384,
    709226546578561696969372283178213435601278656077048454741677702048467919044608, 0, 0,
    646683291027233974566902888745038748458215195193996886296003346432, 0,
    freelyPackedNat%[0x62800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0,
    freelyPackedNat%[0x63000000000,
      0x000000000000000000062c000000000000000000000000000000000000000000],
    0, 406528,
    freelyPackedNat%[0x63800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 597134492974110990707988734211888051038942294678962176, 450359962737049600, 0,
    0, 0, 0, 496413955753437490234548813824,
    freelyPackedNat%[0x64800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 548535175476552803102959867180010356867072, 0, 413696, 0,
    503841595989606887246122079232,
    673011363944983874933446148257958510431569170359482255478576119808, 0, 0, 0,
    461618961805475840,
    676302373059015683325692334031071057547904440775401323836278308864,
    616590002770259970355116186705007210596602068691058688, 0, 464996661526003712, 0,
    freelyPackedNat%[0x67c00000006,
      0x7800000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0,
    freelyPackedNat%[0x68000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0x68400000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    470626161060216832, 0, 0,
    759885585619887532467184589119514395287084274368266201508940395051929913691136,
    431104, 0, 0, 0, 0, 475129760687587328, 0,
    633052357213155260825762492660723422530006492855140352, 0, 0,
    524886576657001236557228670976, 0,
    636045512566408950002243639198126370154261842703155200, 0, 0,
    579841153233279141741590331063733032321024, 0, 0, 0, 0,
    640535245596870686049666321899826235420138327580344320, 483011060035485696, 0, 0, 0,
    707566959648118598126636748499660717142576422222439341239901880320,
    779787350957551253555610852167882629449365052982673173453222167303289982418944, 0, 0,
    0, 781596602351884319109104148808643378009572396493073807266338692053413625069568, 0,
    0, 0, 0,
    freelyPackedNat%[0x6c400000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    488640559569698816, 0, 0, 0, 592091318442432926426271816931276687933440, 446464, 0, 0,
    0, 0, 492018259290226688, 0, 0, 0, 0, 542217737206996560405816410112, 0, 0, 0, 0,
    597535836313167941841685810650184979316736, 0, 0, 0, 0,
    659990755392438463414093356190967236715625597101932544, 0, 0, 0, 0,
    727313014335973070632496378690348923202369252610042299600085188608, 0, 0, 0, 0,
    801498367689548040197530411857011612171853175107480779210620464304773694226432, 0,
    549645377442708842055211155456, 0, 0,
    freelyPackedNat%[0x6f400000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 456704, 0, 0, 0,
    freelyPackedNat%[0x6fc00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    504403158265495552, 0, 0, 0,
    738831546237221512927581162968250376737248403669477358643525451776,
    557073017678421123704605900800, 0, 0,
    742122555351863925011891101333365077747213875400744518370222669824, 0,
    freelyPackedNat%[0x71400000000,
      0x0000000000000000000000000000071000000000000000000000000000000000],
    0, 0, 0, 0, 680942842865214287649460837259170584518092090423842816, 0, 0, 0, 0,
    750350078138469955222665947246151830272127554728912417686965714944, 0, 0, 0, 0,
    826827887210210957946436564827662092014755984253089652594251810806504691335168, 0, 0,
    0, 0,
    freelyPackedNat%[0x72800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 470016, 0, 0, 0, 517913957147607040, 519039857054449664, 0, 0, 0, 0,
    571928298149845687003395391488, 0, 0, 0, 0,
    630202943537578034334169772963634727616512,
    694412041954855888943625996677483848827241164739444736, 0, 0, 0,
    695908619631482733531866569946185322639368839663452160, 0, 0, 0, 0,
    766805123711682015644215639071725335321954913385248216320451805184, 0, 0, 0, 0,
    844920401153541613481369531235269577616829419357095990725417058307741117841408, 0, 0,
    0, 0,
    freelyPackedNat%[0x75000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 480256, 0, 0, 0,
    850348155336540810141849421157551823297451449888297892164766632558112045793280,
    530298856122875904, 0, 0, 0, 0, 584307698542699489752386633728, 0,
    643814238214415572872704757260905456074752, 0, 0,
    645175367682099326726558255690632528920576, 0, 0, 0, 0,
    710874396397751179414272302633200060760645588903526400, 0, 0, 0,
    589259458699841010851983130624,
    784905673842215282107920300079856190876765007907217594817286504448, 0, 0, 0, 0,
    864822166491205334569795794283637811779110197971502962669698830559101186998272, 0, 0,
    0, 0,
    freelyPackedNat%[0x77c00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 491520, 541557855191302144, 596687098935553292501377875968, 0, 0,
    543809655004987392, 0, 0, 0, 0, 599162979014124053051176124416, 0, 0, 0,
    877486926251536793444248870768963051700561602544307399361514503809966685552640,
    661508921294304372972800236847357403070464, 0, 0, 0, 0,
    728833328517273314473159181857617746506177687991615488, 0, 0, 0, 0,
    803006223972748548571624961087987046431575102429186973314121203712, 0, 0, 0, 0,
    884723931828869055658222057332006045941390976585909934613980602810461256155136, 0, 0,
    0, 0,
    freelyPackedNat%[0x7a800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 502784, 0, 0, 0, 0, 553942754166571008, 0, 0, 0, 0,
    739309372253661226590843805042967430883546937727909888, 0, 0, 0, 0,
    673759086503458157657481722714901058682880, 0, 0, 0, 0,
    742302527606914915767324341275931010815326762307682304, 0, 508928, 0, 0,
    819461269545960608993174652913560551481402461085522771947607293952, 0, 0, 0, 0,
    902816445772199711193155023739613531543464411689916272745145850311697682661376, 0, 0,
    0, 0,
    freelyPackedNat%[0x7d000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000]]

/-- Chunk 2 of the table `candidate27AlternateSparse767Via20254HeadPacked`. -/
private def candidate27AlternateSparse767Via20254HeadPackedChunk2 : List ℕ :=
  [0, 0, 0, 0, 0, 513024, 0, 0, 0, 0, 565201753234997248, 0, 0, 0, 0,
    622683839760546278274259484672, 0, 0, 0, 0,
    686009251712611942342163208582444714295296, 0, 0, 0, 0,
    755771726696556517061489500694244275124475836623749120, 0, 0, 0, 0,
    832625306004530257330414406374019355521264348010591410854396166144, 0, 0, 0, 0,
    917290456926864235621101396865699520025123159773121343250078048312686823866368, 0, 0,
    0, 0,
    freelyPackedNat%[0x7f000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    920908959715530366728087990147221017145537846793922610876311097812934109167616, 0, 0,
    0, 0, 522240, 0, 0, 0, 0, 575334852396580864, 0, 0, 0, 0,
    633825300114114700748351602688, 0, 0, 0, 0,
    698259416921765727026844694449988369907712, 0, 0, 0, 0,
    769240925786198118355654660112557539433624910939815936, 0, 0, 0, 0,
    847434847020421111709809129017035510066108970801293629624533647360, 0, 0,
    772234081139451807532135806649960487057880260787830784, 0,
    935382970870194891156034363273307005627196594877127681381243295813923250372608, 0, 0,
    583216151744479232, 0,
    freelyPackedNat%[0x82000000000,
      0x000000000000000000081c000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 533504, 0, 0, 0, 0, 587719751371849728, 0, 0, 0, 0,
    647442640546253883772241969152, 0, 0, 0, 0,
    713231841066287019419233177176986171211776, 0, 0, 0, 0,
    785703280229093408826300966068273751367029335103897600, 0, 0, 0, 0,
    865535397150954378173513790025166365620919065323263008121368346624, 0, 0, 0, 0,
    953475484813525546690967329680914491229270029981134019512408543315159676878848, 0, 0,
    0, 955284736207858612244460626321675239789477373491534653325525068065283319529472,
    freelyPackedNat%[0x84400000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 542720, 0, 0, 0, 0, 597852850533433344, 0, 0, 0, 0,
    658584100899822306246334087168, 0, 0, 0, 0,
    725482006275440804103914663044529826824192, 0, 0, 0, 0,
    799172479318735010120466125486587015676178409419964416, 0, 0, 0, 0,
    880344938166845232552908512668182520165763688113965226891505827840, 0, 0, 0, 0,
    969758747362523136672406999447761228271136121574739723830457266066272460734464, 0, 0,
    0, 549888,
    freelyPackedNat%[0x86800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 551936, 0, 0, 0, 0, 607985949695016960, 0, 0, 0, 0,
    669725561253390728720426205184, 0, 0, 0, 0,
    737732171484594588788596148912073482436608, 0, 0, 0, 0,
    812641678408376611414631284904900279985327483736031232, 0, 0, 0, 0,
    895154479182736086932303235311198674710608310904667445661643309056, 0, 0, 0, 0,
    986042009911520726653846669214607965313002213168345428148505988817385244590080, 0, 0,
    0, 0,
    freelyPackedNat%[0x88800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 744537818823013358057863641060708846665728, 561152, 0, 0, 0, 0,
    618119048856600576, 0, 0, 0, 0, 680867021606959151194518323200, 0, 0, 0, 0,
    749982336693748373473277634779617138049024, 0, 0, 0, 0,
    826110877498018212708796444323213544294476558052098048,
    909964020198626941311697957954214829255452933695369664431780790272, 0, 0, 0,
    911609524755948147353852927136772179760435669561003244295129399296, 0, 0, 0, 0,
    freelyPackedNat%[0x8,
      0xac00000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0,
    freelyPackedNat%[0x8b000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 570368, 0, 0, 0, 0, 628252148018184192, 692008481960527573668610441216,
    0, 0, 0, 693246421999812953943509565440, 0, 0, 0,
    923128056657196589648937711414673633295314820620438303338569662464,
    764954760838269665865666117506614939353088, 0, 0, 0, 0,
    842573231940913503179442750278929756227880982216179712, 0, 0, 0, 0,
    928064570329160207775402618962345684810263028217339042928615489536, 0, 0, 0, 0,
    freelyPackedNat%[0x8,
      0xd400000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0,
    freelyPackedNat%[0x8d800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 580608, 0, 0,
    freelyPackedNat%[0x8,
      0xe000000000000000000000000000000000000000000000000000000000000000],
    0, 640637046993453056, 0, 0, 0, 0, 705625822392666756692500807680, 0, 0, 0, 0,
    777204926047423450550347603374158594965504, 0, 0, 0, 0,
    856042431030555104473607909697243020537030056532246528, 0, 0, 0, 0,
    942874111345051062154797341605361839355107651008041261698752970752, 0, 0, 0, 0,
    freelyPackedNat%[0x8,
      0xf800000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0,
    freelyPackedNat%[0x8fc00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 589824, 0, 0, 0, 0, 649644246248194048, 0, 0, 0, 0,
    715529342706949798891693801472, 0, 0, 0, 0,
    788093961788893481381175590811975177732096, 0, 0, 0, 0,
    868015052443569861179532495846854811034051455924305920, 0, 0, 0, 0,
    956038147803620710492037095065820643394969537933109900605541842944, 0, 0, 0, 0,
    freelyPackedNat%[0x9,
      0x1800000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0,
    freelyPackedNat%[0x91c00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 598016, 0, 0, 0, 0, 658651445502935040, 0, 0, 0, 0,
    725432863021232841090886795264, 0, 0, 0, 0,
    798982997530363512212003578249791760498688, 0, 0, 0, 0,
    879987673856584617885457081996466601531072855316365312, 0, 0, 0, 0,
    969202184262190358829276848526279447434831424858178539512330715136, 0, 0, 0, 0,
    freelyPackedNat%[0x9,
      0x3800000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0,
    freelyPackedNat%[0x93c00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 606208, 0, 0, 0, 607232, 0, 0, 0, 0, 668784544664518656, 0, 0, 0, 0,
    736574323374801263564978913280, 0, 0, 0, 0,
    811233162739517296896685064117335416111104, 0, 0, 0, 0,
    893456872946226219179622241414779865840221929632432128, 0, 0, 0, 0,
    984011725278081213208671571169295601979676047648880758282468196352, 0, 0, 0, 0,
    freelyPackedNat%[0x9,
      0x5c00000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0,
    freelyPackedNat%[0x96000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 615424, 0, 0, 0, 0, 677791743919259648, 0, 0, 0, 0,
    746477843689084305764171907072, 0, 0, 0, 0,
    822122198480987327727513051555151998877696, 0, 0, 0, 0,
    905429494359240975885546827564391656337243329024491520, 0, 0, 0, 0,
    997175761736650861545911324629754406019537934573949397189257068544, 0, 0, 0, 0,
    freelyPackedNat%[0x9,
      0x7c00000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0,
    freelyPackedNat%[0x98000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 623616, 0, 0, 0, 0, 686798943174000640, 0, 0, 0, 0,
    756381364003367347963364900864, 0, 0, 0, 0,
    833011234222457358558341038992968581644288, 0, 0, 0, 0,
    917402115772255732591471413714003446834264728416550912, 0, 0, 0, 0,
    1010339798195220509883151078090213210059399821499018036096045940736, 0, 0, 0, 0,
    freelyPackedNat%[0x9,
      0x9c00000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0,
    freelyPackedNat%[0x9a000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 631808, 0, 0, 0, 0, 695806142428741632, 0, 0, 0, 0,
    766284884317650390162557894656, 0, 0, 0, 0,
    843900269963927389389169026430785164410880, 0, 0, 0, 0,
    929374737185270489297395999863615237331286127808610304, 0, 0, 0, 0,
    1023503834653790158220390831550672014099261708424086675002834812928, 0, 0, 0, 0,
    freelyPackedNat%[0x9,
      0xbc00000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0,
    freelyPackedNat%[0x9c000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 640000, 0, 0, 0, 0, 704813341683482624, 0, 0, 0, 0,
    776188404631933432361750888448, 0, 0, 0, 0,
    854789305705397420219997013868601747177472, 0, 0, 0, 0,
    941347358598285246003320586013227027828307527200669696, 0, 0, 0, 0,
    1036667871112359806557630585011130818139123595349155313909623685120, 0, 0, 0, 0,
    freelyPackedNat%[0x9,
      0xdc00000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0,
    freelyPackedNat%[0x9e000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 648192, 0, 0, 0, 0, 713820540938223616, 0, 0, 0, 0,
    786091924946216474560943882240, 0, 0, 0, 0,
    865678341446867451050825001306418329944064, 0, 0, 0, 0,
    953319980011300002709245172162838818325328926592729088, 0, 0, 0, 0,
    1049831907570929454894870338471589622178985482274223952816412557312, 0, 0, 0, 0,
    freelyPackedNat%[0x9,
      0xfc00000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0,
    freelyPackedNat%[0xa0000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 656384, 0, 0, 0, 0, 722827740192964608, 0, 0, 0, 0,
    795995445260499516760136876032, 0, 0, 0, 0,
    876567377188337481881652988744234912710656, 0, 0, 0, 0,
    965292601424314759415169758312450608822350325984788480, 0, 0, 0, 0,
    1062995944029499103232110091932048426218847369199292591723201429504, 0, 0, 0, 0,
    freelyPackedNat%[0xa,
      0x1c00000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def candidate27AlternateSparse767Via20254HeadPacked : Array ℕ :=
  
    (candidate27AlternateSparse767Via20254HeadPackedChunk0 ++
      candidate27AlternateSparse767Via20254HeadPackedChunk1 ++
      candidate27AlternateSparse767Via20254HeadPackedChunk2).toArray
private def candidate27AlternateSparse767Via20254Head (r : Fin 40508) : ℕ :=
  ((candidate27AlternateSparse767Via20254HeadPacked.getD (r.val / 32) 0) >>>
      (10 * (r.val % 32))) %
    1024

private def candidate27AlternateSparse767Via20254AddrPacked : Array ℕ :=
  #[freelyPackedNat%[0x2202102001f01e01d01c01b01a01901,
      0x501401301201101000f00e00d00c00b00a009008007006005004003002001000],
    freelyPackedNat%[0x4204104003f03e03d03c03b03a03903,
      0x803703603503403303203103002f02e02d02c02b02a029028027026025024023],
    freelyPackedNat%[0x6206106005f05e05d05c05b05a05905,
      0x805705605505405305205105004f04e04d04c04b04a049048047046045044043],
    freelyPackedNat%[0x8a08908808708608508408308208108,
      0x007f07e07d07c07b07a07907807706e06d06c06b06a069068067066065064063],
    freelyPackedNat%[0xdc0db0da0d90d80d70d60d50d40d30d,
      0x20d10d00cf0ce0aa0a90a80a70a60a50a40a30a20a10a009f09e09d09c08c08b],
    freelyPackedNat%[0x11410b10a10910810710610510410310,
      0x21010f80f70f60f50f40f30f20f10f00ef0ee0ed0ec0eb0ea0e90e80df0de0dd],
    freelyPackedNat%[0x16616516416316216116015f15e15d15,
      0xc15b15a15914914814714614514412011f11e11d11c11b11a119118117116115],
    freelyPackedNat%[0x18918818718618518418318218118017,
      0xf17e17d17c17b17a17917817417317217117016f16e16d16c16b16a169168167],
    freelyPackedNat%[0x1f71f61f51f41f31f21f11f01ef1df1d,
      0xe1dd1dc1db1da1d91c91c81c71c61c51c41c31c219119018f18e18d18c18b18a],
    freelyPackedNat%[0x28628528127127026f23f23e23d23c23,
      0xb2372362352342332322292282272262252242232222211fd1fc1fb1fa1f91f8],
    freelyPackedNat%[0x2cf2ce2cd2cc2cb2ca2c92c02bf2bb2b,
      0xa2b92b82b72b62b52b42b32b229929829729629229129028f28e28a289288287],
    freelyPackedNat%[0x32f32e31e31d31c31b31a31631531431,
      0x33123113012f12f02ef2ee2ed2ec2e32e22e12e02d72d62d52d42d32d22d12d0],
    freelyPackedNat%[0x42341f41e41d41c41b41a41941841741,
      0x641540c40b4073a53a43a339a399398397396372371368367366365361331330],
    freelyPackedNat%[0x4f64f54ec4eb4ea4e64e54e44cb4ca4c,
      0x64bd4bc4bb4b74ae4ad49449349249147847745e45d45c438437436435434424],
    freelyPackedNat%[0x6106005f05ef5ee5ed5ec5e35df5de5d,
      0xa5b75ae5ad5a45a359f59b58258157d57c5785545445435425035024f94f84f7],
    freelyPackedNat%[0x81e80e80c7f37f27f17ce7ab76c74974,
      0x073f7267257247237137116c167167066766365f656655654653614613612611],
    freelyPackedNat%[0x95895795695295194894793e93a93690,
      0x68fd8fc8f38ef8ee8cb8ca8ba8aa8a987986986586486384a84984882f826822],
    freelyPackedNat%[0xb51b50b4cb4bb3bb2bb22b21b18b14b0,
      0xbb02aa0a9fa9ea95a94a93a8fa7fa7ba04a03a029f99f59dd99e99d97a962959],
    freelyPackedNat%[0xd15d11cf9cf8ce0c91c88c87c48c44c4,
      0x0c37c28c19c15c14bfcbfbbd8bcfbcebcdbccbc8bc4bc3bbabb6bb2ba9b79b61],
    freelyPackedNat%[0xec1ec0ebdebaeb7eafeacea4e8ce8be8,
      0xae7be73e72e71e62e61e5de3ae17e13e0be03dd3dcbdcadc9db1d99d98d22d19],
    74913590988727725959691525860]
private def candidate27AlternateSparse767Via20254Addr (r : ℕ) : ℕ :=
  ((candidate27AlternateSparse767Via20254AddrPacked.getD (r / 32) 0) >>>
      (12 * (r % 32))) %
    4096

private def candidate27AlternateSparse767Via20254Which (r : Fin 40508) (j : ℕ) : Fin 1 :=
  ⟨((candidate27AlternateSparse767Via20254Addr
          (candidate27AlternateSparse767Via20254Head r + j)) /
        4096) %
      1,
    Nat.mod_lt _ (by decide)⟩
private def candidate27AlternateSparse767Via20254Start (r : Fin 40508) (j : ℕ) :=
  (candidate27AlternateSparse767Via20254Addr
      (candidate27AlternateSparse767Via20254Head r + j)) %
    4096
private def candidate27AlternateSparse767Via20254I (r : Fin 40508) : Bool :=
  (List.range
        (((candidate27AlternateSparse767Via20254Tail.cost r - r.val) / 40508) / 4096 +
          1)).all
    fun j ↦
    BitPlane.rangeCheck 1 40508
      (BitPlane.chunkBound 40508 4096 (candidate27AlternateSparse767Via20254Tail.cost r)
        r.val j)
      (BitPlane.chunkBase 40508 4096 r.val j)
      (candidate27AlternateSparse767Via20254Start r j)
      (candidate27AlternateSparse767Via20254B
          (candidate27AlternateSparse767Via20254Which r j)).edges
      (candidate27AlternateSparse767Via20254B
          (candidate27AlternateSparse767Via20254Which r j)).target
private def candidate27AlternateSparse767Via20254ActivePart0 : List ℕ :=
  [1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 22, 23, 25, 29, 33, 41, 45,
    49, 53, 61, 65, 69, 73, 77, 85, 89, 93, 97, 101, 105, 109, 113, 121, 125, 133, 137,
    145, 153, 157, 161, 165, 169, 173, 177, 181, 185, 189, 197, 201, 205, 209, 221, 225,
    229, 237, 245, 249, 257]
private def candidate27AlternateSparse767Via20254ActivePart1 : List ℕ :=
  [261, 269, 277, 285, 289, 293, 297, 305, 313, 317, 321, 337, 349, 361, 365, 369, 373,
    381, 385, 389, 393, 397, 405, 413, 417, 425, 429, 433, 437, 449, 461, 465, 469, 473,
    477, 481, 485, 493, 497, 505, 509, 517, 525, 533, 537, 541, 545, 549, 553, 557, 569,
    573, 581, 593, 597, 613, 617, 629, 641, 645, 657, 661, 673, 685]
private def candidate27AlternateSparse767Via20254ActivePart2 : List ℕ :=
  [693, 697, 701, 705, 709, 721, 733, 749, 753, 773, 781, 785, 801, 813, 833, 849, 861,
    865, 869, 873, 885, 893, 905, 921, 929, 937, 941, 945, 973, 981, 985, 997, 1005, 1021,
    1025, 1029, 1033, 1041, 1045, 1057, 1061, 1065, 1069, 1073, 1085, 1089, 1117, 1141,
    1145, 1177, 1185, 1189, 1209, 1213, 1217, 1225, 1249, 1253, 1277, 1289, 1293, 1305,
    1353, 1357]
private def candidate27AlternateSparse767Via20254ActivePart3 : List ℕ :=
  [1385, 1393, 1397, 1405, 1413, 1453, 1461, 1465, 1477, 1489, 1505, 1517, 1533, 1597,
    1601, 1629, 1641, 1681, 1697, 1701, 1721, 1725, 1733, 1773, 1789, 1801, 1821, 1841,
    1845, 1849, 1869, 1893, 1901, 1929, 1961, 1969, 1977, 2009, 2013, 2061, 2073, 2077,
    2089, 2133, 2141, 2173, 2177, 2181, 2193, 2201, 2205, 2213, 2217, 2221, 2225, 2257,
    2265, 2269, 2281, 2285, 2293, 2337, 2401, 2417]
private def candidate27AlternateSparse767Via20254ActivePart4 : List ℕ :=
  [2421, 2429, 2445, 2449, 2469, 2481, 2493, 2501, 2517, 2525, 2533, 2581, 2593, 2633,
    2661, 2665, 2681, 2689, 2697, 2725, 2745, 2817, 2829, 2845, 2853, 2965, 2993, 3005,
    3009, 3037, 3065, 3073, 3085, 3141, 3145, 3149, 3153, 3157, 3161, 3165, 3197, 3229,
    3245, 3269, 3273, 3281, 3321, 3349, 3369, 3373, 3417, 3469, 3485, 3497, 3509, 3537,
    3541, 3649, 3697, 3777, 3813, 3977, 3981, 4061]
private def candidate27AlternateSparse767Via20254ActivePart5 : List ℕ :=
  [4073, 4125, 4133, 4141, 4157, 4177, 4221, 4257, 4305, 4317, 4333, 4337, 4469, 4561,
    4593, 4605, 4625, 4633, 4653, 4677, 4701, 4713, 4797, 4893, 4961, 4973, 5009, 5013,
    5045, 5121, 5125, 5157, 5245, 5249, 5289, 5373, 5405, 5417, 5433, 5453, 5513, 5545,
    5553, 5617, 5633, 5641, 5669, 5753, 5773, 5781, 5945, 6001, 6029, 6057, 6109, 6153,
    6273, 6337, 6345, 6353, 6405, 6437, 6501, 6541]
private def candidate27AlternateSparse767Via20254ActivePart6 : List ℕ :=
  [6601, 6765, 6929, 6989, 7017, 7037, 7093, 7221, 7257, 7349, 7421, 7537, 7549, 7585,
    7645, 7729, 7749, 7913, 7965, 8077, 8129, 8193, 8197, 8201, 8241, 8245, 8357, 8405,
    8433, 8485, 8569, 8573, 8733, 8765, 8773, 8865, 8889, 8897, 9061, 9137, 9225, 9297,
    9389, 9549, 9553, 9573, 9717, 9753, 9881, 10045, 10053, 10189, 10209, 10373, 10537,
    10701, 10857, 10865, 11029, 11193, 11241, 11357, 11521, 11677]
private def candidate27AlternateSparse767Via20254ActivePart7 : List ℕ :=
  [11685, 11829, 11849, 11957, 12013, 12029, 12161, 12177, 12341, 12505, 12669, 12833,
    12965, 12997, 13161, 13325, 13361, 13489, 13653, 13817, 13981, 14145, 14297, 14309,
    14473, 14541, 14637, 14801, 14921, 14965, 15129, 15293, 15457, 15493, 15529, 15621,
    15785, 15929, 15949, 16113, 16277, 16441, 16605, 16769, 16933, 17097, 17105, 17261,
    17425, 17473, 17589, 17753, 17917, 18081, 18245, 18409, 18573, 18737, 18901, 19065,
    19229, 19257, 19393, 19557]
private def candidate27AlternateSparse767Via20254ActivePart8 : List ℕ :=
  [19721, 19885, 20049, 20213, 20305, 20377, 20453, 20529, 20541, 20705, 20869, 21033,
    21197, 21361, 21525, 21689, 21817, 21853, 22017, 22181, 22345, 22509, 22673, 22837,
    23001, 23105, 23165, 23329, 23493, 23657, 23821, 23985, 24149, 24313, 24477, 24621,
    24641, 24805, 24969, 25133, 25297, 25333, 25461, 25625, 25789, 25953, 26117, 26153,
    26281, 26421, 26445, 26609, 26773, 26937, 27101, 27265, 27385, 27429, 27593, 27757,
    27921, 28085, 28249, 28413]
private def candidate27AlternateSparse767Via20254ActivePart9 : List ℕ :=
  [28577, 28741, 28905, 29069, 29233, 29397, 29561, 29725, 29889, 30053, 30217, 30381,
    30545, 30709, 30873, 31037, 31073, 31201, 31365, 31529, 31693, 31857, 32021, 32185,
    32349, 32513, 32677, 32841, 33005, 33169, 33333, 33497, 33661, 33825, 33989, 34153,
    34317, 34481, 34645, 34809, 34973, 35137, 35301, 35465, 35629, 35793, 35957, 36121,
    36285, 36449, 36613, 36777, 36941, 37105, 37269, 37433, 37597, 37761, 37925, 38089,
    38253, 38417, 38581, 38745]
private def candidate27AlternateSparse767Via20254ActivePart10 : List ℕ :=
  [38909, 39073, 39237, 39401, 39565, 39729, 39893, 40057]
private def candidate27AlternateSparse767Via20254Active : List ℕ :=
  candidate27AlternateSparse767Via20254ActivePart0 ++
  candidate27AlternateSparse767Via20254ActivePart1 ++
  candidate27AlternateSparse767Via20254ActivePart2 ++
  candidate27AlternateSparse767Via20254ActivePart3 ++
  candidate27AlternateSparse767Via20254ActivePart4 ++
  candidate27AlternateSparse767Via20254ActivePart5 ++
  candidate27AlternateSparse767Via20254ActivePart6 ++
  candidate27AlternateSparse767Via20254ActivePart7 ++
  candidate27AlternateSparse767Via20254ActivePart8 ++
  candidate27AlternateSparse767Via20254ActivePart9 ++
  candidate27AlternateSparse767Via20254ActivePart10
private theorem candidate27AlternateSparse767Via20254ActivePart0Word :
    normResidueBits candidate27AlternateSparse767Via20254ActivePart0 =
      ((0x10110101110011110111111111101011011011111111011111011110111777777 : ℕ) <<< 1) :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActivePart1Word :
    normResidueBits candidate27AlternateSparse767Via20254ActivePart1 =
      ((freelyPackedNat%[
          0x1001001100110010011000110010110011111110101,
          0x0110110111111100100111101101011111011110010010001110101111010101
        ] :
          ℕ) <<<
        261) :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActivePart2Word :
    normResidueBits candidate27AlternateSparse767Via20254ActivePart2 =
      ((freelyPackedNat%[
          0x110000000000010011001000001100000101110,
          0x0001101000000011000001000000110011111001101111000101001101000000,
          0x1110101000100101001111001000100001001000110100001100010010011111
        ] :
          ℕ) <<<
        693) :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActivePart3Word :
    normResidueBits candidate27AlternateSparse767Via20254ActivePart3 =
      ((freelyPackedNat%[
          0x100,
          0x0100000000000000010000000000101100110100000001111011010011100000,
          0x0010100000000001001100100000000000110000000101010000000100000010,
          0x1000001000011100001000010010001000000000101100001100010000000001,
          0x0010000001100000000000000010001001000100100110100000000010101101
        ] :
          ℕ) <<<
        1385) :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActivePart4Word :
    normResidueBits candidate27AlternateSparse767Via20254ActivePart4 =
      ((freelyPackedNat%[
          0x100000000000000000001100000,
          0x0000000000000000000000000000000000010000000010000000000000000000,
          0x1000000000001000000000000000000000000001100000010010010001000000,
          0x0000001000000000011000010000001000000000101100000100010000000100,
          0x0000011111110000000000000100101000000100000011001000000100000000,
          0x0000000000000000000101000100100000000000000000100001000000101010,
          0x0011000000100000000010010000000000010101000101001001000011000101
        ] :
          ℕ) <<<
        2421) :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActivePart5Word :
    normResidueBits candidate27AlternateSparse767Via20254ActivePart5 =
      ((freelyPackedNat%[
          0x100000000010000000000000001000000010000000,
          0x0000010101000000000000000100000000000000000000000000000100000000,
          0x0010000000000001000000100000010000000000000100000000000000000000,
          0x0000000000000000000010100001000000000000000000001000000101000100,
          0x0000000000000101000000010000000000000010000100010010000000100000,
          0x0000000000000001000000000110000000000000000000001000000011000000,
          0x0000000000001000000011000000001001000000000000000010000000000000,
          0x0000000000100000000000000000000100100000100000100001010000100100,
          0x0000010000000000000000000000100000000000000000000000000000000110,
          0x0010010000000000010000000010000000000100001000101010000000000001
        ] :
          ℕ) <<<
        4073) :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActivePart6Word :
    normResidueBits candidate27AlternateSparse767Via20254ActivePart6 =
      ((freelyPackedNat%[
          0x100000000000000000000000000000000000000100000000000000,
          0x0000000000000000000000000010000000000000000000000000000100000000,
          0x0001000000000000000000000000000000000000000010000000000000000000,
          0x0000000000000000000001010000000000000000000000000000000000000010,
          0x0000000000000000000000000000000000000001000000000000000000000000,
          0x0000000000000000100000000000000000000000000000000000000001000010,
          0x0000000000000000000000000000000010100000000000000000000000000000,
          0x0000000000010000000000000000000000000000000100000000100000000000,
          0x0000000000000000000000001000011000000000000000000000000000000000,
          0x0000001000000000000000000000010000000000000000010000000000000000,
          0x0000010000000000000000001000000000000000000000000000000000000000,
          0x0101000001000000000000000000000010100000001000000000000000000000,
          0x0000000000000000001100000000000000000000100000000000010000001000,
          0x0000000010000000000000000000000000001100000000011100000000000000,
          0x0100000000000010000000000000000000000000001000000000000100000000,
          0x0000000000000000000000000000000010000100000000000000000000100000,
          0x0000000001000000001001000000000000000000000000000010000000000000,
          0x0000100000000000000000000001000000001000000000000000000000000000,
          0x0000100000000000001000010000001000000000000001000000000000000000,
          0x0000000000000000000000100000000000000000000000000000000000000001
        ] :
          ℕ) <<<
        6601) :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActivePart7Word :
    normResidueBits candidate27AlternateSparse767Via20254ActivePart7 =
      ((freelyPackedNat%[
          0x1000000000000000000000000000000000000000010000000,
          0x0000000000000000000000000010000001000000000000000000000000000000,
          0x0000000000100000000000000000000000000000000000000001000000000000,
          0x0000000000000000000000000000100000000000000000000000000000000000,
          0x0000010000000000000000000000000000000000000000100000000000000000,
          0x0000000000000000000000010000000000000000000000000000000000000000,
          0x1000000000000000000000000000000000000000010000000000000000000000,
          0x0000000000000000001000000000000000000000000000000000000000010000,
          0x0000000000000000000000001000000000001000000000000000000000000000,
          0x0000000000000100000000000000000000000000000000000000101000000000,
          0x0000000000000000000000000000000100000000000000000000000000000000,
          0x0000000010000000000000000000000000000000000000000100000000000000,
          0x0000000000000000000000000010000000000000000000000000000000000000,
          0x0001000000000000000000000000000000000000000010000000000000000000,
          0x0000000000000000000001000010000000000000000000000000000000000010,
          0x0000000000000000000000000000000000000001000000000000000000000010,
          0x0000000100000000100000000000000000000000000000000000000001000000,
          0x0000000000000000000000000000000000100000000000000000000000000000,
          0x0000000000010000000000100000000000000000000000000000100000000000,
          0x0000000000000000000000000000010000000000000000000000010000000000,
          0x0000001000000000000000000000000000000000000000010010000000000000,
          0x0000000000000000000000001000000000000000000000000000000000000000,
          0x0100000000000000000000000000000000000000001000000000000000000000,
          0x0000000000000000000100000000000000000000000000000000000000001000,
          0x0000000000000000000000000000100000000100000000000000000000000000,
          0x0000000000000010000000000000000000000000000000000000000100000001,
          0x0000000000000000000000000000000010000000000000000000000000000000,
          0x0000000001000000000000000000000000000000000000000010000000000000,
          0x0000000000000000000000000001000000000000000000000000000000000000,
          0x0000100010000000000000000000000000000000010001000000000000010000,
          0x0000000000000000000000100001000000000000000000000000000000000001
        ] :
          ℕ) <<<
        11685) :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActivePart8Word :
    normResidueBits candidate27AlternateSparse767Via20254ActivePart8 =
      ((freelyPackedNat%[
          0x10000000000000000000000000000000000000000100000000000000000000,
          0x0000000000000000000010000000000000000000000000000000000000000100,
          0x0000000000000000000000000000000000000010000000000000000000000000,
          0x0000000000000001000000000000000000000000000000000000000010000000,
          0x0001000000000000000000000000000001000000000000000000000000000000,
          0x0000000000100000000000000000000000000000000000000001000000000000,
          0x0000000000000000000000000000100000000000000000000000000000000000,
          0x0000010000000000000000000000000000000000000000100000100000000000,
          0x0000000000000000000000010000000000000000000000000000000100000000,
          0x1000000000000000000000000000000000000000010000000000000000000000,
          0x0000000000000000001000000000000000000000000000000000000000010000,
          0x0000000000000000000000000000000000001000000000000000000000000000,
          0x0000100000000100000000000000000000000000000000000000001000000000,
          0x0000000000000000000000000000000100000000000000000000000000000000,
          0x0000000010000000000000000000000000000000000000000100001000000000,
          0x0000000000000000000000000010000000000000000000000000000000000000,
          0x0001000000000000000000000000000000000000000010000000000000000000,
          0x0000000000000000000001000000000000000000000000000000000000000010,
          0x0000000000000000000000000000000000000001000000000000000000000000,
          0x0000000000000000100000000000000000000000000000000000000001000000,
          0x0000000000000000000000000000000000100000000000000100000000000000,
          0x0000000000010000000000000000000000000000000000000000100000000000,
          0x0000000000000000000000000000010000000000000000000000000000000000,
          0x0000001000000000000000000000000000000000000000010000000000000000,
          0x0000000000000000000000001000000000000000000000000000000000000000,
          0x0100000000000000000000000000000000000000001000000001000000000000,
          0x0000000000000000000100000000000000000000000000000000000000001000,
          0x0000000000000000000000000000000000000100000000000000000000000000,
          0x0000000000000010000000000000000000000000000000000000000100000000,
          0x0000000000000000000000000000000010000000000000000000000000000000,
          0x0000000001000000000000000000000000000000000000000010010000000000,
          0x0000000010000000000000000001000000000000000001000000000000000000,
          0x0000100000000000000000000000000000000000000001000000000000000000,
          0x0000000000000000000000100000000000000000000000000000000000000001
        ] :
          ℕ) <<<
        19721) :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActivePart9Word :
    normResidueBits candidate27AlternateSparse767Via20254ActivePart9 =
      ((freelyPackedNat%[
          0x10000000000000000000000000000000000000000100000,
          0x0000000000000000000000000000000000010000000000000000000000000000,
          0x0000000000001000000000000000000000000000000000000000010000000000,
          0x0000000000000000000000000000001000000000000000000000000000000000,
          0x0000000100000000000000000000000000000000000000001000000000000000,
          0x0000000000000000000000000100000000000000000000000000000000000000,
          0x0010000000000000000000000000000000000000000100000000000000000000,
          0x0000000000000000000010000000000000000000000000000000000000000100,
          0x0000000000000000000000000000000000000010000000000000000000000000,
          0x0000000000000001000000000000000000000000000000000000000010000000,
          0x0000000000000000000000000000000001000000000000000000000000000000,
          0x0000000000100000000000000000000000000000000000000001000000000000,
          0x0000000000000000000000000000100000000000000000000000000000000000,
          0x0000010000000000000000000000000000000000000000100000000000000000,
          0x0000000000000000000000010000000000000000000000000000000000000000,
          0x1000000000000000000000000000000000000000010000000000000000000000,
          0x0000000000000000001000000000000000000000000000000000000000010000,
          0x0000000000000000000000000000000000001000000000000000000000000000,
          0x0000000000000100000000000000000000000000000000000000001000000000,
          0x0000000000000000000000000000000100000000000000000000000000000000,
          0x0000000010000000000000000000000000000000000000000100000000000000,
          0x0000000000000000000000000010000000000000000000000000000000000000,
          0x0001000000000000000000000000000000000000000010000000000000000000,
          0x0000000000000000000001000000000000000000000000000000000000000010,
          0x0000000000000000000000000000000000000001000000000000000000000000,
          0x0000000000000000100000000000000000000000000000000000000001000000,
          0x0000000000000000000000000000000000100000000000000000000000000000,
          0x0000000000010000000000000000000000000000000000000000100000000000,
          0x0000000000000000000000000000010000000000000000000000000000000000,
          0x0000001000000000000000000000000000000000000000010000000000000000,
          0x0000000000000001000000001000000000000000000000000000000000000000,
          0x0100000000000000000000000000000000000000001000000000000000000000,
          0x0000000000000000000100000000000000000000000000000000000000001000,
          0x0000000000000000000000000000000000000100000000000000000000000000,
          0x0000000000000010000000000000000000000000000000000000000100000000,
          0x0000000000000000000000000000000010000000000000000000000000000000,
          0x0000000001000000000000000000000000000000000000000010000000000000,
          0x0000000000000000000000000001000000000000000000000000000000000000,
          0x0000100000000000000000000000000000000000000001000000000000000000,
          0x0000000000000000000000100000000000000000000000000000000000000001
        ] :
          ℕ) <<<
        28577) :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActivePart10Word :
    normResidueBits candidate27AlternateSparse767Via20254ActivePart10 =
      ((freelyPackedNat%[
          0x10000000000000000000000000000000,
          0x0000000001000000000000000000000000000000000000000010000000000000,
          0x0000000000000000000000000001000000000000000000000000000000000000,
          0x0000100000000000000000000000000000000000000001000000000000000000,
          0x0000000000000000000000100000000000000000000000000000000000000001
        ] :
          ℕ) <<<
        38909) :=
  by decide +kernel
/-- Chunk 0 of the table `candidate27AlternateSparse767Via20254ActiveWord`. -/
private def candidate27AlternateSparse767Via20254ActiveWordChunk0 : ℕ :=
  packedWordAppend 10016
          (packedWordAppend 5008
            (packedWordAppend 2504
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000020000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000002000000000000000000000
                ])
            (packedWordAppend 2504
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000020,
                  0x0000000200000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000200
                ]))
          (packedWordAppend 5008
            (packedWordAppend 2504
              freelyPackedNat%[
                  0x200000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000002000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000020000000000000
                ]
              freelyPackedNat%[
                  0x20000000000200000000000,
                  0x0000000000000000002000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000200000200000000000000000000000000,
                  0x0000000020000000000000000000000000000000200000000200000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000020000000020,
                  0x0000000000000000000000000000000000000002000000000000000000000000
                ])
            (packedWordAppend 2504
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000002000020000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000002000000000000002000000000000000,
                  0x0000000000200000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000002000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000200000000,
                  0x2000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000002,
                  0x0020000000000000000002000000000000000000200000000000000000200000,
                  0x0000000000000000020000000000000000000000000000000000000000200000
                ]))

/-- Chunk 1 of the table `candidate27AlternateSparse767Via20254ActiveWord`. -/
private def candidate27AlternateSparse767Via20254ActiveWordChunk1 : ℕ :=
  packedWordAppend 10012
          (packedWordAppend 5008
            (packedWordAppend 2504
              freelyPackedNat%[
                  0x200000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000020000002000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000020000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000020000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000002020000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000020000200000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000020000000000000000000000,
                  0x2000000002000000002000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000002000000000000000000000000000
                ])
            (packedWordAppend 2504
              freelyPackedNat%[
                  0x2000000000020000000000000000000000000,
                  0x0000200000000000000000000000000000000000000002000000000000000000,
                  0x0000020000000000000000200000000000000000000000000000000000000002,
                  0x0020000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000020000000020000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000200000002000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000200020000000000000000000000000,
                  0x0000000200020000000000000200000000000000000000000000200002000000,
                  0x0000000000000000000000000000020200000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000020000000000000000,
                  0x0000000000002000000000002000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000002020000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000002000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000020000200000000000000000000000000000000020200000000
                ]))
          (packedWordAppend 5004
            (packedWordAppend 2504
              freelyPackedNat%[
                  0x200000000000000000,
                  0x0000000000000020000000020000000000000000000000000000000000020000,
                  0x2200000000000000000000000000000000000000020000000000000000000000,
                  0x2000000000000000002000000000000000000000200000000000000000020000,
                  0x0000000000000000000000000000000000002020000020000000000000000000,
                  0x0002020000000200000000000000000000000000000000000000022000000000,
                  0x0000000000020000000000002000000200000000000200000000000000000000,
                  0x0000000220000000002220000000000000002000000000000200000000000000,
                  0x0000000000000200000000000020000000000000000000000000000000000000,
                  0x0002000020000000000000000000020000000000000020000000020020000000
                ]
              freelyPackedNat%[
                  0x20000000000000000020000000000,
                  0x0000000000002000000002000000000000000000000000000000020000000000,
                  0x0002000020000002000000000000002000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000002000000000000002,
                  0x0000000002000000000000000200000002000000000000202020000000000000,
                  0x0020000000000000000000000000000020000000000200000000000020000002,
                  0x0000002000000000000020000000000000000000000000000000000000000202,
                  0x0000200000000000000000000200000020200020000000000000002020000000,
                  0x2000000000000002000020002002000000020000000000000000000020000000,
                  0x0022000000000000000000000200000002200000000000000000020000000220
                ])
            (packedWordAppend 2500
              freelyPackedNat%[
                  0x2002000000000000000020000000000000000000000,
                  0x0200000000000000000000200200000200000200002020000200200000002000,
                  0x0000000000000000000200000000000000000000000000000000220002002000,
                  0x0000000020000000020000000000200002000202020000000000002002000000,
                  0x0000000000000220000000000000000000000000000000000000000200000000,
                  0x2000000000000000000020000000000020000000000000000000000000022000,
                  0x0002002002000200000000000020000000000220000200000020000000002022,
                  0x0000020002000000020000000222222200000000000002002020000002000000,
                  0x2200200000020000000000000000000000000002020002002000000000000000,
                  0x0020000200000020202000220000002000000000200200000000000202020002
                ]
              freelyPackedNat%[
                  0x200200200002200020220002000000000000000200000000,
                  0x0020220022020000000222202202002220000000202000000000020022002000,
                  0x0000000022000000020202000000020000002020000020000222000020000200,
                  0x2000200000000020220000220002000000000200200000022000000000000000,
                  0x2000200200020020022020000000002020220200000022000000000002002200,
                  0x2000002200000202220000220200000002200000200000022002222200220222,
                  0x2000202002202000000222020200020020200222200200020000200200022020,
                  0x0002200020020022222020020022002200200220002200202200222222202020,
                  0x2202202222222002002222022020222220222200200200022202022220202022,
                  0x0220202220022220222222222202022022022222222022222022220222eeeeee
                ]))

private theorem candidate27AlternateSparse767Via20254ActiveWord :
    (packedWordAppend 20028 candidate27AlternateSparse767Via20254ActiveWordChunk0
      candidate27AlternateSparse767Via20254ActiveWordChunk1) =
      normResidueBits candidate27AlternateSparse767Via20254Active :=
  by
  simp only [candidate27AlternateSparse767Via20254Active, normResidueBits_append,
      candidate27AlternateSparse767Via20254ActivePart0Word,
      candidate27AlternateSparse767Via20254ActivePart1Word,
      candidate27AlternateSparse767Via20254ActivePart2Word,
      candidate27AlternateSparse767Via20254ActivePart3Word,
      candidate27AlternateSparse767Via20254ActivePart4Word,
      candidate27AlternateSparse767Via20254ActivePart5Word,
      candidate27AlternateSparse767Via20254ActivePart6Word,
      candidate27AlternateSparse767Via20254ActivePart7Word,
      candidate27AlternateSparse767Via20254ActivePart8Word,
      candidate27AlternateSparse767Via20254ActivePart9Word,
      candidate27AlternateSparse767Via20254ActivePart10Word]
  decide +kernel
private def candidate27AlternateSparse767Via20254ActiveTest (i : ℕ) : Bool :=
  if h : i < 40508 then candidate27AlternateSparse767Via20254I ⟨i, h⟩ else true
private theorem candidate27AlternateSparse767Via20254ActivePart0Valid :
    candidate27AlternateSparse767Via20254ActivePart0.all
        candidate27AlternateSparse767Via20254ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActivePart1Valid :
    candidate27AlternateSparse767Via20254ActivePart1.all
        candidate27AlternateSparse767Via20254ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActivePart2Valid :
    candidate27AlternateSparse767Via20254ActivePart2.all
        candidate27AlternateSparse767Via20254ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActivePart3Valid :
    candidate27AlternateSparse767Via20254ActivePart3.all
        candidate27AlternateSparse767Via20254ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActivePart4Valid :
    candidate27AlternateSparse767Via20254ActivePart4.all
        candidate27AlternateSparse767Via20254ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActivePart5Valid :
    candidate27AlternateSparse767Via20254ActivePart5.all
        candidate27AlternateSparse767Via20254ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActivePart6Valid :
    candidate27AlternateSparse767Via20254ActivePart6.all
        candidate27AlternateSparse767Via20254ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActivePart7Valid :
    candidate27AlternateSparse767Via20254ActivePart7.all
        candidate27AlternateSparse767Via20254ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActivePart8Valid :
    candidate27AlternateSparse767Via20254ActivePart8.all
        candidate27AlternateSparse767Via20254ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActivePart9Valid :
    candidate27AlternateSparse767Via20254ActivePart9.all
        candidate27AlternateSparse767Via20254ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActivePart10Valid :
    candidate27AlternateSparse767Via20254ActivePart10.all
        candidate27AlternateSparse767Via20254ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse767Via20254ActiveValid :
    candidate27AlternateSparse767Via20254Active.all
        candidate27AlternateSparse767Via20254ActiveTest =
      true :=
  by
  simp only [candidate27AlternateSparse767Via20254Active, List.all_append,
    candidate27AlternateSparse767Via20254ActivePart0Valid,
    candidate27AlternateSparse767Via20254ActivePart1Valid,
    candidate27AlternateSparse767Via20254ActivePart2Valid,
    candidate27AlternateSparse767Via20254ActivePart3Valid,
    candidate27AlternateSparse767Via20254ActivePart4Valid,
    candidate27AlternateSparse767Via20254ActivePart5Valid,
    candidate27AlternateSparse767Via20254ActivePart6Valid,
    candidate27AlternateSparse767Via20254ActivePart7Valid,
    candidate27AlternateSparse767Via20254ActivePart8Valid,
    candidate27AlternateSparse767Via20254ActivePart9Valid,
    candidate27AlternateSparse767Via20254ActivePart10Valid, Bool.true_and]

/-- Chunk 0 of the table `candidate27AlternateSparse767Via20254InitialCostWord`. -/
private def candidate27AlternateSparse767Via20254InitialCostWordChunk0 : ℕ :=
  packedWordAppend 10016
      (packedWordAppend 5008
        (packedWordAppend 2504
          freelyPackedNat%[
              0x20000000000000000000000000000000000000000200000000,
              0x0000000000000000000000000000000020000000000000000000000000000000,
              0x0000000002000000000000000000000000000000000000000020000000000000,
              0x0000000000000000000000000002000000000000000000000000000000000000,
              0x0000200000000000000000000000000000000000000002000000000000000000,
              0x0000000000000000000000200000000000000000000000000000000000000002,
              0x0000000000000000000000000000000000000000200000000000000000000000,
              0x0000000000000000020000000000000000000000000000000000000000200000,
              0x0000000000000000000000000000000000020000000000000000000000000000,
              0x0000000000002000000000000000000000000000000000000000020000000000
            ]
          freelyPackedNat%[
              0x20000000000000000000,
              0x0000000000000000000002000000000000000000000000000000000000000020,
              0x0000000000000000000000000000000000000002000000000000000000000000,
              0x0000000000000000200000000000000000000000000000000000000002000000,
              0x0000000000000000000000000000000000200000000000000000000000000000,
              0x0000000000020000000000000000000000000000000000000000200000000000,
              0x0000000000000000000000000000020000000000000000000000000000000000,
              0x0000002000000000000000000000000000000000000000020000000000000000,
              0x0000000000000000000000002000000000000000000000000000000000000000,
              0x0200000000000000000000000000000000000000002000000000000000000000
            ])
        (packedWordAppend 2504
          freelyPackedNat%[
              0x2000000000000000000000000000000,
              0x0000000000200000000000000000000000000000000000000002000000000000,
              0x0000000000000000000000000000200000000000000000000000000000000000,
              0x0000020000000000000000000000000000000000000000200000000000000000,
              0x0000000000000000000000020000000000000000000000000000000000000000,
              0x2000000000000000000000000000000000000000020000000000000000000000,
              0x0000000000000000002000000000000000000000000000000000000000020000,
              0x0000000000000000000000000000000000002000000000000000000000000000,
              0x0000000000000200000000000000000000000000000000000000002000000000,
              0x0000000000000000000000000000000200000000000000000000000000000000
            ]
          freelyPackedNat%[
              0x200000000000000000000000000000000000000002,
              0x0000000000000000000000000000000000000000200000000000000000000000,
              0x0000000000000000020000000000000000000000000000000000000000200000,
              0x0000000000000000000000000000000000020000000000000000000000000000,
              0x0000000000002000000000000000000000000000000000000000020000000000,
              0x0000000000000000000000000000002000000000000000000000000000000020,
              0x0000000200000000000000000000000000000000000000002000000000000000,
              0x0000000000000000000000000200000000000000000000000000000000000000,
              0x0020000000000000000000000000000000000000000200000000000000000000,
              0x0000000000000000000020000000000000000000000000000000000000000200
            ]))
      (packedWordAppend 5008
        (packedWordAppend 2504
          freelyPackedNat%[
              0x200000000000,
              0x0000000000000000000000000000020000000000000000000000000000000000,
              0x0000002000000000000000000000000000000000000000020000000000000000,
              0x0000000000000000000000002000000000000000000000000000000000000000,
              0x0200000000000000000000000000000000000000002000000000000000000000,
              0x0000000000000000000200000000000000000000000000000000000000002000,
              0x0000000000000000000000000000000000000200000000000000000000000000,
              0x0000000000000020000000000000000000000000000000000000000200000000,
              0x0000000000000000000000000000000020000000000000000000000000000000,
              0x0000000002000000000000000000000000000000000000000020000000000000
            ]
          freelyPackedNat%[
              0x20000000000200000000000,
              0x0000000000000000002000000000000000000000000000000000000000020000,
              0x0000000000000000000000000000000000002000000000000000000000000000,
              0x0000000000000200000000000000000000000000000000000000002000000000,
              0x0000000000000000000000000000000200000200000000000000000000000000,
              0x0000000020000000000000000000000000000000200000000200000000000000,
              0x0000000000000000000000000020000000000000000000000000000000000000,
              0x0002000000000000000000000000000000000000000020000000000000000000,
              0x0000000000000000000002000000000000000000000000000000020000000020,
              0x0000000000000000000000000000000000000002000000000000000000000000
            ])
        (packedWordAppend 2504
          freelyPackedNat%[
              0x2000000000000000000000000000000000,
              0x0000000200000000000000000000000000000000000000002000020000000000,
              0x0000000000000000000000000200000000000000000000000000000000000000,
              0x0020000000000000000000000000000000000000000200000000000000000000,
              0x0000000000000000000020000000000000000000000000000000000000000200,
              0x0000000000000000000000000000000000000020000000000000000000000000,
              0x0000000000000002000000000000000000000000000000000000000020000000,
              0x0000000000000000000000000000000002000000000000002000000000000000,
              0x0000000000200000000000000000000000000000000000000002000000000000,
              0x0000000000000000000000000000200000000000000000000000000000000000
            ]
          freelyPackedNat%[
              0x200000000000000000000000000000000000000002000,
              0x0000000000000000000000000000000000000200000000000000000000000000,
              0x0000000000000020000000000000000000000000000000000000000200000000,
              0x2000000000000000000000000000000020000000000000000000000000000000,
              0x0000000002000000000000000000000000000000000000000020000000000000,
              0x0000000000000000000000000002000000000000000000000000000000000000,
              0x0000200000000000000000000000000000000000000002000000000000000000,
              0x0000000000000000000000200000000000000000000000000000000000000002,
              0x0020000000000000000002000000000000000000200000000000000000200000,
              0x0000000000000000020000000000000000000000000000000000000000200000
            ]))

/-- Chunk 1 of the table `candidate27AlternateSparse767Via20254InitialCostWord`. -/
private def candidate27AlternateSparse767Via20254InitialCostWordChunk1 : ℕ :=
  packedWordAppend 10012
      (packedWordAppend 5008
        (packedWordAppend 2504
          freelyPackedNat%[
              0x200000000000000,
              0x0000000000000000000000000020000000000000000000000000000000000000,
              0x0002000000000000000000000000000000000000000020000000000000000000,
              0x0000000000000020000002000000000000000000000000000000000000000020,
              0x0000000000000000000000000000000000000002000000000000000000000000,
              0x0000000000000000200000000000000000000000000000000000000002000000,
              0x0000000000000000000000000000000000200000000000000000000000000000,
              0x0000000000020000000000000000000000000000000000000000200000000000,
              0x0000000000000000000000000000020000000000000000000000000000000000,
              0x0000002000000000000000000000000000000000000000020000000000000000
            ]
          freelyPackedNat%[
              0x20000000000020000000000000000000000000,
              0x0000000000000002000000000000000000000000000000000000002020000000,
              0x0000000000000000000000000000000002000000000000000000000000000000,
              0x0000000000200000000000000000000000000000000000000002000000000000,
              0x0000000000000000000000000000200000000000000000000000000000000000,
              0x0000020000000000000000000000000000000000000000200000000000000000,
              0x0000000000000000000000020000200000000000000000000000000000000000,
              0x2000000000000000000000000000000000000000020000000000000000000000,
              0x2000000002000000002000000000000000000000000000000000000000020000,
              0x0000000000000000000000000000000000002000000000000000000000000000
            ])
        (packedWordAppend 2504
          freelyPackedNat%[
              0x2000000000020000000000000000000000000,
              0x0000200000000000000000000000000000000000000002000000000000000000,
              0x0000020000000000000000200000000000000000000000000000000000000002,
              0x0020000000000000000000000000000000000000200000000000000000000000,
              0x0000000000000000020000000000000000000000000000000000000000200000,
              0x0000000000000000000000000000000000020000000000000000000000000000,
              0x0000000000002000000000000000000000000000000020000000020000000000,
              0x0000000000000000000000000000002000000000000000000000000000000000,
              0x0000000200000002000000000000000000000000000000002000000000000000,
              0x0000000000000000000000000200000000000000000000000000000000000000
            ]
          freelyPackedNat%[
              0x200000000000000000000000000000000000000002000000,
              0x0000000000000000000000000000000000200020000000000000000000000000,
              0x0000000200020000000000000200000000000000000000000000200002000000,
              0x0000000000000000000000000000020200000000000000000000000000000000,
              0x0000002000000000000000000000000000000000000000020000000000000000,
              0x0000000000002000000000002000000000000000000000000000000000000000,
              0x0200000000000000000000000000000000000000002020000000000000000000,
              0x0000000000000000000200000000000000000000000000000000000000002000,
              0x0000000000000000000000000000000000000200000000000000000000000000,
              0x0000000000000020000200000000000000000000000000000000020200000000
            ]))
      (packedWordAppend 5004
        (packedWordAppend 2504
          freelyPackedNat%[
              0x200000000000000000,
              0x0000000000000020000000020000000000000000000000000000000000020000,
              0x2200000000000000000000000000000000000000020000000000000000000000,
              0x2000000000000000002000000000000000000000200000000000000000020000,
              0x0000000000000000000000000000000000002020000020000000000000000000,
              0x0002020000000200000000000000000000000000000000000000022000000000,
              0x0000000000020000000000002000000200000000000200000000000000000000,
              0x0000000220000000002220000000000000002000000000000200000000000000,
              0x0000000000000200000000000020000000000000000000000000000000000000,
              0x0002000020000000000000000000020000000000000020000000020020000000
            ]
          freelyPackedNat%[
              0x20000000000000000020000000000,
              0x0000000000002000000002000000000000000000000000000000020000000000,
              0x0002000020000002000000000000002000000000000000000000000000000000,
              0x0000000200000000000000000000000000000000000000002000000000000002,
              0x0000000002000000000000000200000002000000000000202020000000000000,
              0x0020000000000000000000000000000020000000000200000000000020000002,
              0x0000002000000000000020000000000000000000000000000000000000000202,
              0x0000200000000000000000000200000020200020000000000000002020000000,
              0x2000000000000002000020002002000000020000000000000000000020000000,
              0x0022000000000000000000000200000002200000000000000000020000000220
            ])
        (packedWordAppend 2500
          freelyPackedNat%[
              0x2002000000000000000020000000000000000000000,
              0x0200000000000000000000200200000200000200002020000200200000002000,
              0x0000000000000000000200000000000000000000000000000000220002002000,
              0x0000000020000000020000000000200002000202020000000000002002000000,
              0x0000000000000220000000000000000000000000000000000000000200000000,
              0x2000000000000000000020000000000020000000000000000000000000022000,
              0x0002002002000200000000000020000000000220000200000020000000002022,
              0x0000020002000000020000000222222200000000000002002020000002000000,
              0x2200200000020000000000000000000000000002020002002000000000000000,
              0x0020000200000020202000220000002000000000200200000000000202020002
            ]
          freelyPackedNat%[
              0x200200200002200020220002000000000000000200000000,
              0x0020220022020000000222202202002220000000202000000000020022002000,
              0x0000000022000000020202000000020000002020000020000222000020000200,
              0x2000200000000020220000220002000000000200200000022000000000000000,
              0x2000200200020020022020000000002020220200000022000000000002002200,
              0x2000002200000202220000220200000002200000200000022002222200220222,
              0x2000202002202000000222020200020020200222200200020000200200022020,
              0x0002200020020022222020020022002200200220002200202200222222202020,
              0x2202202222222002002222022020222220222200200200022202022220202022,
              0x0220202220022220222222222202022022022222222022222022220222eeeeee
            ]))

private def candidate27AlternateSparse767Via20254InitialCostWord : ℕ :=
  packedWordAppend 20028 candidate27AlternateSparse767Via20254InitialCostWordChunk0
    candidate27AlternateSparse767Via20254InitialCostWordChunk1

private theorem candidate27AlternateSparse767Via20254InitialValid (r : Fin 40508) :
    candidate27AlternateSparse767Via20254I r = true :=
  by
  apply
    ShiftMaskRow.initial_sparse_all (fun w ↦ (875 * w ^ 2 + 36) / 37) (by decide)
      candidate27AlternateSparse767Via20254Masks
      candidate27AlternateSparse767Via20254Active
      candidate27AlternateSparse767Via20254InitialCostWord
     candidate27AlternateSparse767Via20254ActiveWord (by decide +kernel)
      candidate27AlternateSparse767Via20254I _
      candidate27AlternateSparse767Via20254ActiveValid r
  intro v hv
  change
    candidate27AlternateSparse767Via20254Tail.cost v = 0 ∨
      candidate27AlternateSparse767Via20254Tail.cost v < v.val at hv
  unfold candidate27AlternateSparse767Via20254I
  apply List.all_eq_true.mpr
  intro j _
  exact BitPlane.chunkRangeCheck_empty hv

theorem candidate27AlternateSparse767Via20254_universal_of_comp {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 767).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 767)
      (B :=
      oneTwoFiveNeighborTwentySevenUpgradeMatrix
        candidate27AlternateSparse767Via20254Code)
      (by decide +kernel)
  apply
    candidate27AlternateSparse767Via20254Tail.universal_of_bitplane_chunks_comp (width :=
      4096) (by decide) candidate27AlternateSparse767Via20254C (by decide +kernel)
      candidate27AlternateSparse767Via20254B candidate27AlternateSparse767Via20254Step
      (by decide) candidate27AlternateSparse767Via20254Checked
      candidate27AlternateSparse767Via20254Which
      candidate27AlternateSparse767Via20254Start _ _ hc f (hf.trans he)
  · intro r j hj
    exact
      List.all_eq_true.mp (candidate27AlternateSparse767Via20254InitialValid r) j
        (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  · intro b e he
    have h : (candidate27AlternateSparse767Via20254B b).exceptions = [] := by
      fin_cases b
      rfl
    rw [h] at he
    contradiction

end Freely290
