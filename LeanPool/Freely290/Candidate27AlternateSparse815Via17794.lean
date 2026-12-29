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
public import LeanPool.Freely290.Candidate27RadicalWord35588D17794D4
public import LeanPool.Freely290.BitPlaneChunkedPeriodic
public import LeanPool.Freely290.Candidate27AlternateSparse815Via17794Batches000
public import LeanPool.Freely290.ChunkedRangeEmpty
public import LeanPool.Freely290.PackedNormResidueBlocks

/-! # Candidate 27 alternate sparse 815 via 17794

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

private def candidate27AlternateSparse815Via17794Code :
    OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (6, 15, 25)
private def candidate27AlternateSparse815Via17794Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix
        candidate27AlternateSparse815Via17794Code)
      35588 :=
  candidate27OrdinaryOption candidate27RadicalWord35588D17794D4Criterion (by decide) 923
    (by
      intro t w y hy
      exact
        candidate27_represents_of_even_adjugate_coset
          candidate27AlternateSparse815Via17794Code (d := 923) (by decide +kernel)
          (by decide +kernel) w y hy)

/-- Chunk 0 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk0 : ℕ :=
  packedWordAppend 8896
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xccecccecccccccccccecccceccccccecccccceccccccc,
                  0xcccecccccccccceecccccccccccccccccceeeccccccccecccccccccccccccccc,
                  0xcceccccecccceeececcceeccccccccccceccccccccccecccecceccceccecccce,
                  0xccccceccccccecccccccccecceccccccececccccecccccecececceccccccceec,
                  0xcccecccecccceccccecccccccccceccceccccceeeccccceecccccccccccccccc,
                  0xccccccccccccccccccccccccccceccecccccccccceccceeccccccccccceccccc,
                  0xccceccccccccecccccccccccccccccccccccccccccceeccecccccccccccececc,
                  0xccececccccceccccccccccecccccecccccccccccccccccccccccceccceccccce,
                  0xceccccceccccccceccccececccccccccccccececccceccccccccccccccccccce
                ]
              freelyPackedNat%[
                  0xccccceeeccccceccccceeccccccccccccecccccccccc,
                  0xccccccceccceccccceccceccccccecccccccccccccccccccceccececcccccccc,
                  0xcccccccccecccccccccccccccccccccccceccceccccccceccccccecccccccccc,
                  0xcceececccccceccceeccccccccccccccccccccecccceecceccececcccceccccc,
                  0xeccccccccecccccecccccccccecccceccccccccccccecceccceccccceccccccc,
                  0xcececccecceccccccccceccccccccccccceccceccececcccecccccccccceccce,
                  0xccccccccccccccccccccceccccccececcccccccccecccccccccccccccccccece,
                  0xccccceecccccceccccccccccccccccccccececceeccecccecccccccccccccecc,
                  0xcccccccecceecceccecccccceccccccccececcececcccccccccccceccccccccc
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xccecccccccccccccccccccccecccccceeccccceccccc,
                  0xcccccccececccccccccccceccecccceccccccccecccccccccceececccccccccc,
                  0xcccccceecccccccececccccccccceccccccccceccccccccceecceccceccccccc,
                  0xcccccecececccccceccccececceccccccceecccccccccccccccccccccccccccc,
                  0xceccccccccceecccccccecccccceccccceecccccccceccceeccccccccccccccc,
                  0xeccccccccceeeccccceecccccecccccccccccccceccccecccccccecceccccece,
                  0xcccccccccccccecccecceccccccccceccceccceeccccccececcccccccccecccc,
                  0xccccceccccecccceccccccccccccccccccccececccccccccccccecccceeccecc,
                  0xcccccccceccccccccccccccccecceccccccececccceecccccccccccceccccccc
                ]
              freelyPackedNat%[
                  0xceccccecccecccecccccccccccccecccccceccccceec,
                  0xcccccccccccecccecccccccccececccceccccccceccccceccceccecccccccccc,
                  0xccccccceccccccccceccccccceeccccccecccccccccccccccccccccceccccecc,
                  0xccccccecccceccccccececcececcccccccccccecccccccccecceeccccccecccc,
                  0xccccccccccccccceecceccecccccceccccccecececcccecccccceccccecccccc,
                  0xceeccccecccccccccccccccccccccccccccceccccceeccccccccccccccecccce,
                  0xcccccccccceccceececccccccccccccecccceccccccccccceccccccceccccccc,
                  0xcccccccccccceecccccccccecccceccccceccccccecccccccccecceccccccccc,
                  0xceccceececcecccecceccccccceccccccccccccccecccceccccccccccccccecc
                ]))
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xcccececcccccecccccceccccecececcccccccccccccc,
                  0xcccccccccccccccececcccceececceecccccccccccceccccccccccccceeccecc,
                  0xceccecccccceccccccccccecceccccccccceccccccececcccccececcccccccce,
                  0xccccccccccccccccccccececcccccccccccccceccccccccccccccccceecccccc,
                  0xccccceeeccccccccccccecccccccecccccccceccececccceecccccececcccccc,
                  0xcccccecccccccececccecccccccccccccccceccceccccceecccccceccecceccc,
                  0xcccccccccccceccccecccccceccccccceecccceccceccccccccccccccccccccc,
                  0xccccccccceeecccccceccccccccccceecccccccccecccceccccccecccccccccc,
                  0xccceccccecececccccccccceccccceeccccccceccccceccccccecccccccececc
                ]
              freelyPackedNat%[
                  0xcecccccecccccceeccccceccccccececcccceeccccec,
                  0xececccccccccccccccccccceccccccccceccccccccccecccecccccccccccccce,
                  0xccccccccccceeccecccccceccccccecccccccccccccecccccccccecccecceeec,
                  0xccccccccccccccccccccccccccccecccccccccccececccecccccccccecceccce,
                  0xcccccccccccececccecceccececccccccccccceccccccccceccecccccceccccc,
                  0xcccccccccccccccececcccceecccccceccccceeccccccccccccecceccccccccc,
                  0xcccccccccecccceeccecccccccccccccccceccccccccccecceeccecccccceccc,
                  0xccceccceccccccccccccecccecceccccccccececcccccccceccccccccccccccc,
                  0xecccceccceccccecccccccccccccccecccccccccceecccccecccccccecccccec
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xcccccccccccccececccccccccccccccceccccccecece,
                  0xccececccccecccccecccccccceccccecccccccecceccccccccccecccccceccec,
                  0xceeccecccccccccececccccccccccecccecceccccccccccccccccceccccecccc,
                  0xccccccccccceccceccccccceccccccccccccccccccccccecccccccccceececcc,
                  0xcecccccccceccececccccccceccceeccccceccccceeccccccccccccceccccccc,
                  0xccecccccceccccccccceeccccceccceccecccccccceccccccececccceccccecc,
                  0xccccceccccccccccccececccccccccccccccecccccccccececcccccccccccccc,
                  0xccceeececcccccecccccceccccecccccccccccecccccceeecccccceccccccccc,
                  0xcceecccccccccecccccccccceccecccceccccccccccceccceccccccecccccccc
                ]
              freelyPackedNat%[
                  0xceccceccceecccccccccccccccccccceccccecccecce,
                  0xcecccceccccccccccecccccccccceeccccccecccccceccccecccccccccceccce,
                  0xcccccccecccccccceccecccccccccccccececcccccccccceecccccccececcecc,
                  0xcecccccceccccececccccccccecccecceecccccccccccccccccccceccccccccc,
                  0xecccccccccceeccccccccccccceccccecccccccccceccceccccceecccccceecc,
                  0xccccccccccecccccccccecccecceccccecccccccccccececcccececcccceeccc,
                  0xcccccccccecccccccccccccecceccceccccccceccccceccccceecceccccccccc,
                  0xeccccccecccccccecceccecececceccccccccccccccccceccccccccceccccccc,
                  0xccccccccccccccccccccceccccccccccccccecccccccceccceeccccccecccccc
                ]))

/-- Chunk 1 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk1 : ℕ :=
  packedWordAppend 8896
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xccecccccccccceececceeccccccecccccceccccccccc,
                  0xccccccceccceccecccceccccceccccceccceccecccccccccccccecececcceecc,
                  0xcceccccccccccccccecccccecccccccceccccecccccccccccccccccccceccccc,
                  0xcceccccccceccccecccecccccceccceececcccccccccccceccececcccccececc,
                  0xcccccccceccccccccccccccecccceeccecccecccccccececcccccccccccceccc,
                  0xeccecceccccccececcccceccccccccccccccccccccecccccecccccceccccccec,
                  0xcccccccccccccecccccececcccceecccccccccccceccecccccccccceecccccce,
                  0xccccccccecccccccccececccceccccccceccccceeccccccccceccccccecccecc,
                  0xecccccccccccccccceeccccccccceccccccccceccccccccccecccceccccecccc
                ]
              freelyPackedNat%[
                  0xccceecccccccceccececcccccccccccccceccceccccc,
                  0xeeeccccceccccccccccccccececcccccecccceccccccccccccccceccececcccc,
                  0xeeccccececccccecccccecccccccccceccceccccccecccccccececcceccccccc,
                  0xccccceccccccecccccceccceccceececcecccecccccccccceecccccccccccecc,
                  0xccccecccccccccceccccccccceeccccccccccccccecccceeececccccccccccec,
                  0xeccccecccccccceccccecccceeccecceeeccccceccccccecccccccececceecce,
                  0xccccccccccccccccccccccceccccccceccccceccccccccecccccccccccccccec,
                  0xccccccccceeccccccccecceccccccccccccccccccccccccccceecccccceecccc,
                  0xcccccccccccecccccceccccccccccccccccccccccccceccccccccccceecccccc
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xcccccccccccccccececcceccccccccceccccececcccc,
                  0xccccceccecceeccecceccccccccccccccecccccccececceccccccccecccceccc,
                  0xcccececccceccccccccccccccccccccceecccccccccccccccccccecccccccccc,
                  0xccceececcccccccccccccccececcccecccccceecccccceccccceccccccccccec,
                  0xcceccecccccccccccccecccecccccccccecccccccccecccccccccceccccecccc,
                  0xecececcccccccccceccccecccecccccccccccccccccccceccceccccccecccccc,
                  0xecccccccecccceeccecccccccccceccccccceccccccccccccceccccecececcce,
                  0xeccccccccccccecccccccccccceecccccceccecccccceccccccccceccccccecc,
                  0xcccceccccccecececccccceccccccecccccccccccccccceccceccececccccccc
                ]
              freelyPackedNat%[
                  0xccccccccccceccccccccccccccecccccceccccceeccc,
                  0xccccceccccececcccccccccccceccecccccceeeccccceccccccecccccccccccc,
                  0xcccceccecccccccecccccccececccccccccceccccceccceccccccccceccccccc,
                  0xecceccccccccceccccccceecccceccceccccccccceccccccccccccccecccccee,
                  0xeccccccccccccccccccceececcccccccccccceccccecccccccceccccccccceec,
                  0xcccccccccccccccccceecccccccecccccccceccccccecccccceccceccccceecc,
                  0xecceecccccccccccccccccccccececcecccecceccccccceccccceccceccececc,
                  0xcccccccccccccecccecccccecccccccecccccccccccceeecccccccceccceccec,
                  0xcccccccccccccccecccccceeccecceeeccccccccccccccccccccececcccccccc
                ]))
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xcccceccccecccccccccccccccccceecccccccccccccc,
                  0xeccccceececcccecccccccccccccecccccccceccccecccceccccccccccccccec,
                  0xcccccecccccccecccccccccccececccccccccccccececcccecccccccccccecec,
                  0xcccceecccceccccccceccccccecccccccecccccecceccceccecccccccccccccc,
                  0xccecccccceeccecceccccccecccecccccceccccececccccccccccccccceccccc,
                  0xccceccccccccccccccccccccccccccceccccceecccccceccccccececcccccecc,
                  0xcccceccccecccccccceccececcccceccccccecccccccccccceecccccccecccce,
                  0xecccccccccecccceccccceccccceccceccceccccceccccccccccecccecccccec,
                  0xecccccccccccceccccccccccccececcccecccccccccceccceccccceccccccccc
                ]
              freelyPackedNat%[
                  0xcccccceccccccccccccccceccceecccccceccccccccc,
                  0xcceccccccccccecccceccccceccccccecccccccececcecccecccccceccccecec,
                  0xcceccccceecccccceccccccccccccccececccecceccececccceccccccccecccc,
                  0xecccccccceccccecccccccccccccccccccccecccccceccccccceccccceececcc,
                  0xcccecccccccccccecccccccccccecccccceeececcecccccccccccccceccccccc,
                  0xcccccecccecccecccccccececcccccccceecccccccccecccccccccecececccee,
                  0xccccccececceccccccccccccccccceccecccccceccccccccccccccecccccccec,
                  0xccccecccccccecccceeccccccccceccccecccccceccccccccecccceccccecccc,
                  0xcccecccccceccccceecccccccececceecceccccccccccceccccccccccceeccec
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xceecceccecccccccccceccceececcccccccceccccccc,
                  0xeeccccccccecccccccccecccccccccceccccccccceeeccccceecccccceccccec,
                  0xececccccceccceececcccccccccccccccccccccccecccccccecccccecccccecc,
                  0xcccccccccccecccecccccccccccecccccccccccceccccceccccccccccccccccc,
                  0xcccceeccccccececcecccccccccccccecccccceccccccecccccccccceccccccc,
                  0xcccccccccceecccccccccccecccecccccccccccececccccccccccccccccccccc,
                  0xcccecccceeeccccceccccccccccccccececccccceccceccecccccceccceccccc,
                  0xceccccccecccccccccccceccceccccecccceccccccecccccccceccccccccccce,
                  0xceccccccccccccccccccceccccccecccccceeccccccecccceecceccccccccccc
                ]
              freelyPackedNat%[
                  0xeccccccccccccccceccececccceccceccccccccccecc,
                  0xccccccccccccccecceeccccccccceccccccccccecccccccccecccccccccecccc,
                  0xcccceccccccececcecececccccccccceecccceccceccececcccccccccccccccc,
                  0xcccccccceecccccccecccccccccccecececccccccccceecccccceccccccccccc,
                  0xeccccccceccecccecccccceccccccecccccccccecccccccccccccccccccccccc,
                  0xeccccceecceccecccecccccccccccececccccccccecccecceccccccccecccccc,
                  0xcccccecccccccccccccccccccccecccccceecccccceccccccecccccccceccccc,
                  0xceccceccecccceccccccccccccccccccccececceecccccccccccceecccccccec,
                  0xeccecccccccecccccccececcceccccceccccccceccecccccccccececcccceece
                ]))

/-- Chunk 2 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk2 : ℕ :=
  packedWordAppend 8888
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000002000200000220000022000000000000000000,
                  0x0002020020002002000000020000020002002020000000000000002000000000,
                  0x2000000000000000000002220000000020000002000000000000000020000002,
                  0x2002002220000000000000000000020200000000000000000020000000000000,
                  0x0000022000000000000002000002200000020000000000000200000000200002,
                  0x0000200000000000000000000020000000200000000000202000000000000020,
                  0x2000020000000000020200000220000200000000000000200000002000000002,
                  0x0000002000000000000000020000002200200200000020002000000000002020,
                  0x0000000000000002000000002000000000000000000000000000200000220000
                ]
              freelyPackedNat%[
                  0x20000002000000002000000000002000000002002,
                  0x0200000200000000000000000002200000002000020000000000200002000002,
                  0x0000020002000200000200000000002000200000202000000000000200000000,
                  0x0000202000020000000000200020000020000000000000002000000000000000,
                  0x2000220000002000000000002000000000020000200000200000020000000202,
                  0x0020002000000000002020002000002000000020000000000000020200020020,
                  0x0202000020000000020000200000000200002000000000000000000000200000,
                  0x0200000002000002202000000200000000000200000000000200000022202002,
                  0x0000000000000020000000000002000000020000000202000000000220000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000020202000220000002020020000000000,
                  0x0000000200200000020000000000000000000000200000000000002000022000,
                  0x0000002000020000002000000002000020000200000000000000200000220000,
                  0x0002020020002000000000002000000000002200200220020020000000000200,
                  0x0220000000000020000000220000000020000000002000000000020000000002,
                  0x2200000220000002000020202000000200022000000000000000000000000002,
                  0x0000000200000000000200000000000002000200000000000200000000000000,
                  0x0000200000000000000000000022000000202002000000000000020000002000,
                  0x0002000000000020000000000000000022000000000002000000000000000200
                ]
              freelyPackedNat%[
                  0x200002220000020000,
                  0x0000000000202000000000020000000002000200000000000002000000000000,
                  0x2000200002000020000002000000002000000000002020000000000000000000,
                  0x0000000200000002000000200002200200000000000200000000000000020020,
                  0x2000020000000000000020000000000000000200220000000000000000000020,
                  0x0000000020000000002000000002000000200002020200000000002200002000,
                  0x2002020000000000000000000000000220000000200000000000202020000000,
                  0x0002200000020000000000020000000200200020000000000000200000000020,
                  0x0000000000000000000000020000022002002000000000000000202000000000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20002002000000002000000000002000000000000000,
                  0x0000002000000220000002000000200000000000000020002000000020000000,
                  0x0000000000000202002000000000000022000000020200200000002000000020,
                  0x2000200000200000002002000000000202000002202002000200000000000200,
                  0x0020000002000000200000000002000000000022000000000000000000222000,
                  0x0000020000000000000000000020000200002220000022000000000002000000,
                  0x0000200020000002000000020000020000000000000000200200000020200000,
                  0x2000002020200200000002200002000200002000020000000000200020000022,
                  0x2000000200000000000000000000000000000000000000000002002000000000
                ]
              freelyPackedNat%[
                  0x22000000000002000000002000000000000000,
                  0x0000000000000000000000002200000000000000202000020200000020000000,
                  0x0002000002000000000000000000000000200000000020200000000000002000,
                  0x0202000000000000020200002000000000000000000020000020200000000000,
                  0x2200000000000020000000000000000020002000002000000000000000000000,
                  0x0000000000000202000000000000000000200000000000000000000000020002,
                  0x0000000200000020000000000002200000000200002000000000000000000002,
                  0x0000220020020200000000000200000000200000200000000020000200000000,
                  0x0000000200020000020000000020200020020000000002000000000000020002
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x202000020000000000200020000000000000000000,
                  0x0020000002000000000000200000000000000000002020000022000000200000,
                  0x0000000000000002020022000000000000000000002000000000200220020020,
                  0x0000020000000020200202000000000000020000000000020000000000000000,
                  0x0000000000002200000000000000000020200000000000020020000200000000,
                  0x2000000000022000000000000000000220000000202000000000020000000002,
                  0x0000000002200000020000000000002020200000000000202002000000022000,
                  0x0000000000000000000000000020000000002200000002000000200000220000,
                  0x0000200002000000000000000200000000022200000020000000000000000000
                ]
              freelyPackedNat%[
                  0x200002000000020020000202000000000000000002,
                  0x0000000000002000200022000000202000000000020000000002000020000200,
                  0x0000000000000000002020000000000000200002200000000000000000000000,
                  0x0000000200200000020200002000000000000020000000020000200020000000,
                  0x0000000000200000020000022000000000000200020000000002020000200000,
                  0x0020000020002002000000000000000002000000000200000002200000020000,
                  0x0000000000000000002000020000000020000200000020000202000000000000,
                  0x2000000000200200000000000000000000000000020002002000000200000020,
                  0x2020000200000020000200000002200002000000000000000000000000000000
                ]))

/-- Chunk 3 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk3 : ℕ :=
  packedWordAppend 8888
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2200000000000000200002000000000020002202,
                  0x0000000000000200002000000000002000000020000000000000000000220000,
                  0x0000020000200000200000020000000000002000000000020002200002000200,
                  0x2000000020000000000000020000200000000000000000000202000000200000,
                  0x0200002020200000000000000000000000000000020200000220200200000000,
                  0x0000020000000000000220020002002000000200000000002000000000000200,
                  0x0000202000000200000000000200000000000000000000202000000000000000,
                  0x2000000000000000002200000000000222000000000000000000002000000002,
                  0x0020200002200000202000000000000200000002020000000000000000000020
                ]
              freelyPackedNat%[
                  0x20000020000000200200200000000000000020000,
                  0x2000000200000002200002000200000000000000000000000000000022200000,
                  0x0200000000000220000000002000020000002000000000000020000202020000,
                  0x0000002000002200000002000000000000000000002020002000002000000220,
                  0x0000200000020200000220000202020000000000000000000020000000002000,
                  0x0000000200000000000000000020000000000022002000000200000000000000,
                  0x0000002000000000200000022200000000000000000000000000000200000000,
                  0x0002020002000000000000200020000000000020200020000020200000000000,
                  0x0200000000020020000002000000000000000000002020000022000000200000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x22000000000000000200000000000000000020000220,
                  0x0200000000000000002000000000020022002000000000000020002000000000,
                  0x0002000000200000000202000000000200000000000000020000200020000200,
                  0x0000000000000200000000002200000200000002000002000000000000002020,
                  0x0000000000000002000000202020020200000200000200000000200002000000,
                  0x0000200000000002000000000200220020000000002020000000000020002002,
                  0x0000000000000000020000200000000000000020002000000020000000000000,
                  0x0000000002000000000022000000200000000200202000000000000220000020,
                  0x0000220000000000000000000000020000002000000000200000020002002000
                ]
              freelyPackedNat%[
                  0x20000002020000200002000000020000000000,
                  0x0020200000000000000020000000002020000000000000000002220200000020,
                  0x0000000000200000000000200000022200000020000000000022000000000200,
                  0x0000000020000000200000000000200020000000000000000200020002200000,
                  0x0000000000000002000020002002020000200000000002000000000022000000,
                  0x2000000200002000000000020002000000020000000020020000000000000202,
                  0x0000000000022000000020200200000000000000020200000000020000002200,
                  0x0000000000000000002000000000200000000002200000000000002000020000,
                  0x0000002000200000220000000200000000000020000000002000000200002000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x202000020200000220000000000002000000,
                  0x0000000000200020000000200000200000200020000000002000000200000002,
                  0x0020020202002000000000000000002000000000200000000000000000000000,
                  0x0000020000000000000020000000020002200000020000000020000000000220,
                  0x0002200000000000002000000000000000020000002000020000020000020002,
                  0x0020000000000000202020002200002000000000000002000002000000002000,
                  0x0200000000000000000000200000002000000020000200000000002000220000,
                  0x0000000000020020200000020000000000002000000000000002000022000000,
                  0x2000000020200000000000000000200000200000020200000200000000000000
                ]
              freelyPackedNat%[
                  0x2000002000000200000020000000000000020,
                  0x0000202000000200000000000020020000000000020000002000000002000000,
                  0x0002020000200000002000002200000000020000000000200000000000000000,
                  0x0022000000000000000000020000000000200002000020000000220000000020,
                  0x0202000000000000000200020000022200000000000000000000202000000200,
                  0x0020000000000000002002020000022000020200000000000200000000002000,
                  0x2000000000000002020002000000000000200000020000002000200022020020,
                  0x0020000000000220000000000020000002000000000020000000002200000000,
                  0x0000002000022200000000000002000000200000000200002000022000002020
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000002020020002000000000000000,
                  0x0000000020000000200000200000000200000000000000020000000000220000,
                  0x0000200200000000000000000000000000022000000220000000000000000000,
                  0x0002000000000000000000000000020000000000022000000000000000000000,
                  0x2020002000000000000002020000000000200000220000020000000000000020,
                  0x0000002020020000000020000200000020200002000000000000000000000220,
                  0x0000000000000000002000000000000002020000000000000000202000020000,
                  0x0022000000200000200000000002000200000000000000002000200000000000,
                  0x0000000020000000000200002000020202000000000002000020002000000000
                ]
              freelyPackedNat%[
                  0x20000000000200000000000000200002,
                  0x2002000000000000000000200000000000002000020202000020000000000002,
                  0x0000000000002000000000020000002000000000200000020000002000000202,
                  0x0200000000000002000000000000000020002002020000000000000000000200,
                  0x0000000000002000000200000220000000020000202000000000000020020000,
                  0x0022200000000000000000000000000000200200000000000000020200000000,
                  0x0020000020002000000000200000002002000000000200000002200002000200,
                  0x0000000200000000000000200000222000000000000000000022000000000000,
                  0x0000000020000000020000000002200000000000000000002200000002000000
                ]))

/-- Chunk 4 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk4 : ℕ :=
  packedWordAppend 8892
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000002000000020200220020000000000000000000,
                  0x0000200000000000002000000002000000000000000000000000002200000000,
                  0x2002000000000000000000000000000220000002200000000000000020000002,
                  0x0000000000000000000000000200000000000020000000000000000000002020,
                  0x0020000000002000020200000000002000000000000000000000000000200000,
                  0x0020000200000000200002000000202000020000000000000000000002200000,
                  0x0000000000000020000000000000220000000000000000002020000200000020,
                  0x0000002000002000000000020002002000000000000020002000000000200000,
                  0x0000000000000002000000000202000000000000020000200020000000000000
                ]
              freelyPackedNat%[
                  0x200000020000002000000020000220020,
                  0x0000000002000000020000000000000000002020000020000000000000200000,
                  0x0000000220000002002000000200000000000000002000000200000020202000,
                  0x0002000000000000000000000002000200200000000000000000000020000000,
                  0x0000000200000020000022000000002000020200000000000002002000000202,
                  0x0000020000002000000000000000020020000000000000002020000000000200,
                  0x0002000000000000020000000000200000000000000000220000200020000000,
                  0x0000000000000000020000022200000000000000000002202000000000000000,
                  0x0000000000002000000000220000000000000000000220000000200000000200
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000000200020000002000000000000000000000,
                  0x0000000202002000200000000000000002000200202000000000000000000020,
                  0x0000000000000000000000000022000000000000200200000000000000002000,
                  0x0002000000220000000000000000000002020000000000000200000000000000,
                  0x0000000000200000000000000200000020200002000000000000020000000020,
                  0x0000000000000000000000020000002000000020000000000000200000000000,
                  0x0020200002000000000002000000022000000000000000000020000000200000,
                  0x2002000000200000000000000002000000200000020000002000200000020000,
                  0x0020000000000000000200000000200000000000000000000000000020000002
                ]
              freelyPackedNat%[
                  0x20000002020000002000000000000000000002,
                  0x0020200000200000020000000000002200000002000022000000000200002000,
                  0x0020000020000000200000000000000000000200000200000000000000000000,
                  0x0000000202000020000000000000020000000000000000000002000000000000,
                  0x0000000200000002000000000002000000000020000000000000000020000000,
                  0x2020020002000000200000020002000000200000020000000000000020000020,
                  0x0200200000000000000020000200000000000002000000000000000000000200,
                  0x0000200000002000002202000000200000000000200000000000200000022202,
                  0x0000000000000000020000000000002000200000000000202000000000020000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000020200000020000000020020000000,
                  0x0000000000200200000000000000000000020000000200000200000002000002,
                  0x0000000002000020000000000000002000000000200000000000000200000220,
                  0x0000002020022002000000000002000000000002200000220020000000000000,
                  0x0000000200000000000000000020000000020000000000000000000020000000,
                  0x0002200000020000002000020202000000000020000000000000000000000000,
                  0x0020000000200000200000200000000000002000200000000000000000000000,
                  0x0200000000000000000000000000020000000200002000000000000020000002,
                  0x0000002000000000020000000000000000002000000000000000200000000000
                ]
              freelyPackedNat%[
                  0x20200000000000000000000000002000000200000000,
                  0x0000000000002020000002000200200000020002000000200000020000000000,
                  0x0020002000000000200000020000000020000000000020000000000000000000,
                  0x0020000002000000220000002000022002000000000002000000000000000200,
                  0x2000000200020000000000000000000000000002002200000000020000000000,
                  0x2000000000200000000000000000020000000020020202000000000022000020,
                  0x0020020200000000000000000000000002200000002000000000002020200000,
                  0x0000020000000000000000000200000000000000200000020000002000000000,
                  0x2000000000000000000000000200000220020000002000000000002020000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000020000000020000000000020000000000000,
                  0x0000000020000002200000020000002000000002000000000020000000200000,
                  0x0000000000000002000022000000000000220000000202002000000000000000,
                  0x0020002000000000000000000000000002020000022020020002000000000002,
                  0x0000200000020000002000000000020000000000220000000000000000002220,
                  0x0000000200000000000000000000200000000020200000020000000000020000,
                  0x0000002000200200000020000200000200000020000000000002000000202000,
                  0x0000000020202002000000002000020002000000000000000000000000200000,
                  0x0220000022000000000000000000000000000000000000000000020020000000
                ]
              freelyPackedNat%[
                  0x20000000020000000020000,
                  0x0000000000000000000000000000000000000000002020000202000000000000,
                  0x0000000000020000000000000000000000000000200000002000000000000020,
                  0x0002020000000000000000000000000000000000000000200000020000002000,
                  0x0022000000000000200000000000000000200020000000002000000000000000,
                  0x0000000000002002000000000000000000002000000000000000000000000000,
                  0x0200000002000000200000000000022020000000000220000000000000000000,
                  0x0200002200200000000000000002000000002000002000000000200000000000,
                  0x0000002000000200000000000000200000000200000000000000000000000200
                ]))

/-- Chunk 5 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk5 : ℕ :=
  packedWordAppend 8892
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2002000000000000000000000200000000000000000,
                  0x0000200000020200000000002000000000000000000020200000020000000000,
                  0x0000000000000000020200220020000000000000000020000000000002200200,
                  0x0000000200000000202002020000000000000200000000000200000000000000,
                  0x0000000200000022000000000000000000002000000000000200000000000000,
                  0x0020000000000020200000000000000002200000002020000000000200000000,
                  0x0200000000002000000000000000000020202000000200000000000000000020,
                  0x0000000000000000000000000000200000000002000000020000002000002200,
                  0x0000000000200000000000000002000000000222000002200000000000000000
                ]
              freelyPackedNat%[
                  0x20000200000000002000000200000000000000000,
                  0x0002000000000200000000000000020200000000002000000000200000000000,
                  0x0000000000000000000202000000000000020000020020000000000200000000,
                  0x0000000020020000002020000000000000000002000000002000020002000200,
                  0x0000000000020000002000000200000000000020002000000000202000020000,
                  0x0000000002000200200000000000000000200000000000000000020000002000,
                  0x0000000000000000000200000000000002000020000002020020200000000000,
                  0x0200000000020022000000200000000000000000002200200000000000000002,
                  0x0202000020000000000020000000220000200000000000000000000000000002
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x220000000000000020000200000000000000200,
                  0x2000000000000020000000000000000000000000000000000000000000022000,
                  0x0000002000000000020000002000000000200200000000000000200200200000,
                  0x0000000002000000000000002000020000000000000020000020200000020000,
                  0x0020000202020000000000000000000000000000002000000022000020000000,
                  0x0000002000000000000022002000200200000020000000000200200000000000,
                  0x0000020200000020200000000000000000000000000000020200000000000000,
                  0x0200000000000000000220000000000002200000000000020000000200000000,
                  0x2002000000200000020200000000000020000000202000200000000000000002
                ]
              freelyPackedNat%[
                  0x2000000200000020000020000000000000002000,
                  0x0200000020000000220000200020000000000000000000000000000002220000,
                  0x0020000000000002000000000200000000000200000000000000000020202000,
                  0x0000000200000220000000200000200000020000000202000200000000000000,
                  0x0000020000002020000000000020000000000000000000000002000000000000,
                  0x0000000000002000000000000002000000000002200200000020000002000000,
                  0x0000000200000000020000002000000000000000000000000000000020000000,
                  0x0000202000200000000020020002000000000002000000002002020000000000,
                  0x0020000000002002000000000000000000000000000202000000200000020000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2200000000000020000000000000000000002000020,
                  0x0020000000000000000200000000002002200200000020000002000200000000,
                  0x0000000000020000000020200000000020000000000000002000020002000020,
                  0x0000000000000020000000000220000000000000200000200000000000000200,
                  0x0000000000000000200000020202002020000000000020000000020000200000,
                  0x0000020000000000200000020000020002000000000202000000000002000000,
                  0x2000000000000000002000000000000000000000000200000002000000000000,
                  0x0000000000200000000002200000020000000020020200000000000020000000,
                  0x0000022000000000000020000000002000000200000000002000002000200200
                ]
              freelyPackedNat%[
                  0x20000000020000000000000000000000000000,
                  0x0020000000000000000020000000000020000000000000000002220200000020,
                  0x0000000000000000000000200000020200000020000000000022000000000200,
                  0x0000000000020000200000000000200020000000000000000200000000200000,
                  0x0000000000000002000020002002000000000000000002000000000022000000,
                  0x2000000200000000000000000002000000000000000020020000000000000002,
                  0x0000000000022000000020200200020000002000000200000000000000002000,
                  0x0000000000000000002000000000200000000000200000000000000000020000,
                  0x0000000000200000020000000200000000000020000000000000200200000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x202000020200000000000000000002000000,
                  0x0000000200200020000000000000200000220020000000000000000200000000,
                  0x0020020002000000000000000000002000000000000000000000000000000000,
                  0x0000020000000000000020000000000002200000000000000020000000000220,
                  0x0000000000000000002000000000000000020002002000000000020000020002,
                  0x0020000000000000202000002000002000000000000002000002000000002000,
                  0x0200000000000000000000200000000000000020000000020000000000200200,
                  0x0000000000020020000000020200000000002000000000000002000022002000,
                  0x0000000000200000000000000000200000000000020200000200000000000000
                ]
              freelyPackedNat%[
                  0x2000002000000200000020000000000000020,
                  0x0000202000002200000000000020020000000000200000002000000002000000,
                  0x0002020000200000000000002200000000020000002000000200000000000000,
                  0x0022000000000200000000020000000000200000000000000000020000000020,
                  0x0202000000000000000000020000002200000200000000000000202000000200,
                  0x0000000000000000002002020000002000020000000200000200000000002000,
                  0x2000000200000002020002000000000000000000020000002000000020020020,
                  0x0020000000000020000000000020000002000000000020000000000200000000,
                  0x0000002000002202000000000000020000200000000200000000020000000020
                ]))

/-- Chunk 6 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk6 : ℕ :=
  packedWordAppend 8884
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20200000000000000000000200000000002002000200,
                  0x0000000000000000002000000000200200000000200002000000202000000000,
                  0x0000000000000000020000000000000000000020000000000000000000000000,
                  0x0000000020200002000000200000000000002000000000000000000000000000,
                  0x0000000020000000000000000000000000000002000020000202020000000000,
                  0x0000002000200000000000000000000000000000002000000000000002000022,
                  0x0000000000000200000000000000000000020000000020000200000000000000,
                  0x0000000000002000000000000000020000000002000000000000020000000020,
                  0x2000000000000020000000000000000200020000200000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000002000002000000000000000000,
                  0x0000000000002002000000220000002000000000000000000000000002000000,
                  0x0000000002000000000000200000000020000000000000000020000000000002,
                  0x0000000000000200020000000000000000000000000000000020000000000000,
                  0x0000002000000000000000000000000000000000000000002000000000000000,
                  0x0000200000000200000000000000020000002000200000220000000000000000,
                  0x0000000000002000020000002000000020000020002000020000000000000002,
                  0x0000000002000000000000000000000220000000000002002000000000000000,
                  0x0000000022002000020000000000000000000020000000000000000000020000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x22020000,
                  0x0000000000000000000000020000200000000000000000002000000000000002,
                  0x0000000000020200000000000002000000000000000000002000002000000000,
                  0x0000000000000000000200000000000020020000000000000000200000022000,
                  0x0000000002000200000000000000000000000000000020000000020000000000,
                  0x0000000000000000000000002000000000000020200000020000002000000000,
                  0x0000000002000002000000000000000000020000000020000020000000000000,
                  0x0000000200000200020002000000000000000020000000000000000000000002,
                  0x0000000000000020000200000000000000200000200000000000000000000000
                ]
              freelyPackedNat%[
                  0x2200000020000000000000000000000,
                  0x2000020000000000000000000020200000020000002000020000020000020000,
                  0x0002000000000000000020000000002020000000000000200002000000002000,
                  0x0000000000000000000000000000002000000020000020020000002000000000,
                  0x0000000000000020000000220200200000000000000000000000000000000000,
                  0x2000000020000000000020000000000000000000020202000000000000000000,
                  0x0000000000000000200000000020000000000000020000000000000000000002,
                  0x0000020000000000000000000002000000002000020000000000000000000000,
                  0x0002200000002020002002000000000000000000000002200000000020020000
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000200000002200000000200,
                  0x0000000000000000000000000000202000002000000020000000000000002000,
                  0x2200000000000000000000000000200000002000000000002000000000000020,
                  0x0000000000000020000000000002000000000000000000000000000220000000,
                  0x0000200000000000002000000200000020000000000200000000000000000000,
                  0x0000000000000020000000000020000000000000000000000000000000020200,
                  0x0000000000000000002000000002000200000000020002000000200000000000,
                  0x0000000020002000020000000000020000000000000000000000200000000000,
                  0x0000000020000002000000220000000000002002000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000200020000000000000000000000000,
                  0x0020022000000000000000000002000000000000000000020000000020000002,
                  0x0000000020000000000220000200020020200000000000000000000000002000,
                  0x0000020000000000020000000000000002000000000000000000200000002002,
                  0x0000000000200000000000000002000000000000000000000000200000200020,
                  0x0200000000000000020200000000000000000000000002000000000000000000,
                  0x0000000000000002000000220000002000000000000000200000000002000000,
                  0x0000000000000000000000002002000000000000020000000020000200000002,
                  0x0000000202000200000200000000000000000000000000000000000000200000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000002000000000000000002000000,
                  0x0000020000000000000000002200000000000000000000000000000000000200,
                  0x0022202000000000000000020000000000200020000002002000000000020000,
                  0x0000000000000002000000202000002000002000000000000000200002000200,
                  0x0020000000000000002000000000020000000000000000000000000000000000,
                  0x0000000000000000020020000000000200000000000000002000000002000000,
                  0x0000000000000000000000000000000002000200000000000002000000000000,
                  0x0200000000002000002000000000000000000000000000000000020200000000,
                  0x0000000000202000000000000020200000000000000000000000020000022200
                ]
              freelyPackedNat%[
                  0x2200000000000020000000000000000020,
                  0x0020000020002000000000000000000000000000000200000000000000000000,
                  0x2000000000000000000000000200000000000000000000000000000002002000,
                  0x0002000000000000000000000000020000220020020200000000000200000000,
                  0x2000000000000000200000000000000000000200020000000000000000200020,
                  0x0200000000000000000000000200020000200002000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000202000002000,
                  0x0000200000000000000000000202002200200000000000000000200000000000,
                  0x0200000020000000000000000000020000000000000002000000000000000000
                ]))

/-- Chunk 7 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk7 : ℕ :=
  packedWordAppend 8884
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000200000000000020,
                  0x0000000000000000000002000000002000000000020020000000000000000220,
                  0x0000002000000000000000000000020000000002000200020000000000000000,
                  0x2000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000002200000000200000000000000000000200000000,
                  0x0220000000000000200000000000000200000000000020020000202000000000,
                  0x0000000000000000000000000200020000000200000000000000000000002000,
                  0x0200002000000000000000000000000000000000000000002200000000000002,
                  0x0000000000000000000200000020200000000000000000020000000020000000
                ]
              freelyPackedNat%[
                  0x200020000000000000200000020000002000000000,
                  0x0000000200000000020000002000000000000020002002000000000000000000,
                  0x0000000000000000020000000200000000000000000000000000000000000020,
                  0x0002000000002000000000000000002000000000000000000002000000000000,
                  0x0000000200000020000000000000202020000200000020000000000000000002,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0020002202000000000000000000200000000000200000002000000000000000,
                  0x0000000000000002000000000020000002000000000000000000000002000200,
                  0x0002000200200000002000000000000002000020000000000000020000020200
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000020000000020000000000000000000000,
                  0x0000000000200000200200220000000000002000000000000020002000000200,
                  0x0000000000000000000000000000000000000200000020000000000000000000,
                  0x0000000000000202000000000000000200000000000000000200000000000002,
                  0x0000000000000200000000000000000002020000020000020000000000000000,
                  0x0000002020000000000000000000000002000002200000000000000000000000,
                  0x0000000000000000020000000220000200020000000000000000000000000000,
                  0x0022200000020000000000002000000000200000000000200000000000002000,
                  0x0000020000000000200000220000000200000200000000000000002000200000
                ]
              freelyPackedNat%[
                  0x2000000000000020000000000000002000000002000,
                  0x0000000000000000020000000002000000000020002000000000000000000000,
                  0x0000022000000000200000000000000000000000000000020002000200000000,
                  0x0000000000000000000000200000000000202000200000000020000000000000,
                  0x0000020200020000000000000000000020000000002002000000200000000000,
                  0x0000000002000000022000000000000220000000000002000000000000000000,
                  0x0002000022002000000000000000020000000000000020020000000000000200,
                  0x0200000000000000000000000000002020000000000000000000000000000002,
                  0x0002000020000000000000000000000000022000002000000000000020000000
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20002000020,
                  0x0000000000200000000200002000000000000000000000200000000020002002,
                  0x0000000000000000000000020002000000000000000000002000020000000000,
                  0x0000020002000000020000000000000000000000000000000002202000000000,
                  0x0000200002000000002000200000020000020000000000000020000000002000,
                  0x0000000000000200000020000000000000002000000002000000000000000002,
                  0x0000000000002020000000000000002000000000200000000000000000000022,
                  0x0200000000000000000000000000000000000000200000002000000000002000,
                  0x0000000000000000000002000020000000000020000000000200000000000002
                ]
              freelyPackedNat%[
                  0x2000200202000,
                  0x0000000000000000000000022000000000000020000200000000000000000000,
                  0x0000000000020000000000000000000000000000002000000002020020000000,
                  0x0002000020000000000020002000200000000000000000000000000000020000,
                  0x0000002200000000000002000000000000000200020000022000000000000000,
                  0x0000020000000002000000000002000000000002020000000000000200000000,
                  0x0000000000000000002000000200000000000002000002200200000000000000,
                  0x0000000000000000002020020000000000000000020000000002000000000000,
                  0x0000000000000000000000000000000200000000200002000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20020002000000000000020000000000000,
                  0x0002000000000002000002000002000000000000000000000020200002000020,
                  0x0000000000000000000200000000200002000000000000000000000000000020,
                  0x0000002000020002000000200002000000000000000200202000000202000000,
                  0x0000000000000000000200002200200020000000000000000000000020002000,
                  0x0000000000000000020000000000000000000000000020000000000000200000,
                  0x0000000000000000020000022000000000000200200000000002000000000000,
                  0x0000200000000000000002000000000000020000000000200000020000000000,
                  0x0000000000000220000000000000000000000000000000000000000200000000
                ]
              freelyPackedNat%[
                  0x2000000002000020000000000000002000200000000,
                  0x0000020000000000000020000000000000200000000000000000020200000220,
                  0x0000000000000000020000000000200000000002000000000000020000000000,
                  0x0000000000000000200020002202002000000000000000200000000000200000,
                  0x0000000000000000000000000000000000000020000222020000000000000000,
                  0x0000000000020000200000200200200000002000000000000002000020000000,
                  0x0000000000000000000020000000200000000000000000000000000000000000,
                  0x0000002000000000200200000000000000000000000000022000000020000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000
                ]))

/-- Chunk 8 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk8 : ℕ :=
  packedWordAppend 8892
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000200000000000000000000000000202000000,
                  0x0000002000000000000002000000000000000000000000000000000000000000,
                  0x0000000000000002000220000000000000000000000000000020000000000200,
                  0x0000000000000020000000000000000000000002000002000000020000000000,
                  0x0000202000000000000000020000000000000200000000000000000000000000,
                  0x0000000002000000200000002000000202000000200000000000000000000000,
                  0x0000000200020020000000000000000000000000000000200000000000002000,
                  0x0000002000000000020000000000000200000000000002000000000000000000,
                  0x0000000000002000000000000002000000020000020000000000002200000000
                ]
              freelyPackedNat%[
                  0x20000000000002000,
                  0x0000000002000000000020020002000000000000000000000002200000220020,
                  0x0200000000000000000200000000020000000000000000020000000000000000,
                  0x0000200000000002200000200000000000000200000000000020020000000000,
                  0x0000000000000020000000200000200000000000000000002000000000000000,
                  0x0000000000000200000000000000000000000000000000000002002000000000,
                  0x0000000000000000000000000000020000000000000000020000000000002000,
                  0x2000000000000020000000000000000000000000000000200000020000000000,
                  0x0000200000000000000000000002000000000000000002000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000000000000000000000000200000,
                  0x0000000000000020000000000000200000000000002002000000000000000000,
                  0x0000000000002000000000020000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000202000000,
                  0x0000000000200020000000000000000000000000000000200000002000000000,
                  0x0000000000000000020000000000000000000000000002002000000000000000,
                  0x0000000000002000000000000000000000000200000200020000002000000000,
                  0x0000200000000020002002000000000000000000000000000000000000000000,
                  0x2000000220000002000000200000000000000000002002000020000000000000
                ]
              freelyPackedNat%[
                  0x202000200000000000002000000000000200,
                  0x0000020000000000000200000200000002000000000000200000000002000000,
                  0x2000000000000000000000000000000200000000002000000000002000000000,
                  0x0000000000020000000000000000000000000000020000000000200200020000,
                  0x0000000000000000000000000000002000000000000000000002000000000200,
                  0x0000000200000002000000000200200000002000000000000000000000000000,
                  0x0000000000000202000002000000000000000000000000000000000000000000,
                  0x0020000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000200200000000000000000020000000020000000000200
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000200000002000,
                  0x0020000000000002000000000000000002000020000000000000000000000000,
                  0x2000000000000002000000000000200000000000000000000000000020000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000002000200000002000000200000000000000000000000000200000000,
                  0x0000000000000200000200200000000000000000000000000000000000000000,
                  0x2000020000000000000000000200000200000000002000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000000000200000000000000000000020000020000000000000000000
                ]
              freelyPackedNat%[
                  0x20000002000000000000020000000,
                  0x0020022002000000000200000000000002000000000000000000000000000000,
                  0x0000000000000000000000000002000002000000000000000000000000000200,
                  0x2000000000000020000000000000200000000000000000000000000000000000,
                  0x0000000000000200000000022002000200000000000000200000000000002020,
                  0x0200000002000000000000000000000000000000200000000000000000020000,
                  0x0000000020000000002000220000000000000000000000000200000000000000,
                  0x0000000000000000000020000000200200000020000000000000000020020000,
                  0x0000020000000000000002020000000000000000000020000200000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000020000220000000000,
                  0x0002000000000000000020000000000020000200000000000002000000000000,
                  0x0000020002000000000000000000000000002200000000000020000000000000,
                  0x0000000000000002000000000200000000000000000000200000000000000000,
                  0x2000000020000000000000000000000200000000000002000020000000020000,
                  0x2000000000000000000000000020000000000000000000000000002000000000,
                  0x0000200000000000000000000002000000000000200000200000000000000000,
                  0x0000000000000000020000000000000000000000000000000200020020000000,
                  0x0000000000000000000000020000000200000000000000000002000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  0x0000000200020000000000000000000000000200000000000000000000000000,
                  0x0200000020000002000000002000000000000000000000000000000202000000,
                  0x0020000000000000000000000000000000200200020020000002000000000000,
                  0x0200000000020000002000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000220000000000002000,
                  0x0000200000000200002000000000000000000000000002000000000200020000,
                  0x0000000000000000000000200000002002000000000000000000000000000000,
                  0x0000000020000020002000000000000000000000000000000022000000200000
                ]))

/-- Chunk 9 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk9 : ℕ :=
  packedWordAppend 8892
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000000000,
                  0x0000002020000000000200000020000000000000000000020000000202000000,
                  0x0002000000020000000000002000000020000000202000000000000000000000,
                  0x0000000002000000000020000000000000000002000000000000200200000020,
                  0x0000020000000000000200000000000002000200000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000002000000,
                  0x0000000000000020000000002000000000000000000000000000000202000002,
                  0x0000000200000220000000000002002000000000000000000200000000200000,
                  0x0000000000000000000000200200020000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000,
                  0x0000020000000000000000000000000000000220000020000000000000000000,
                  0x0000000002020000000000000000000000000002002000000000000000000000,
                  0x0000000000000000000000000000000000000020022000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000200000002,
                  0x0000000000000000000000000000000002002000020000000000000200000000,
                  0x2000200000020000002000000000000020000000002000000200000000020000,
                  0x0020000002000000000000000200000020000200000000000000000000200000,
                  0x0000000000000000000000002000000000000000000020020000000000000200
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000020000000000000,
                  0x0000000000000000000020020000200000000000200000000000000000000200,
                  0x0000020000000000000000000002000000002000020000000000000000000000,
                  0x0000020000002000000200000000000000000002000000020000000020000000,
                  0x0000000000000000000000002000000000200000000000002000000200000000,
                  0x0200000002000000000000000000000000000000200000000002000000000000,
                  0x0020000000000000000000200000020000002000000000000020000000002000,
                  0x2002000020000000000000000002000000000000000000000200000000000000,
                  0x0000000000000020000000000020000000000000000000000000000200000000
                ]
              freelyPackedNat%[
                  0x200200000000000000000200000000000000000000,
                  0x0000000000000000002000000000000000000000002000220000000000000000,
                  0x0000000000200200220000000000000000000000000000002000000000000000,
                  0x0000000020000002000000000000000200000200000000000000000000000000,
                  0x2000000000000000000000000000000000000000000200000000000020000000,
                  0x0002000200200000000000000000020000000020000000000000000000000000,
                  0x0000002002000000000000000000000000000000020000020000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000020,
                  0x0000200000000000000000000000000022000000200000000000000000000000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000000200000000000000002000000200,
                  0x0000000000000020000000000200000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000020000000200000200000000000000,
                  0x2020000000000000000000000000000002000000000000020200000200000000,
                  0x0000000000000000000000000000020000000000000000200000000000000000,
                  0x0000200200200020000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000002202000000000000020000200000000000000000,
                  0x0020020020000000200000020000000202002000000000000000000000000000,
                  0x2000000020000020000000000000000000000002000000000000000000002002
                ]
              freelyPackedNat%[
                  0x2000000200000000,
                  0x0000000020000002000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000200002000000000000000000020020020000,
                  0x0000000000200000002020000000000000000200000000200002000000000000,
                  0x0000000002200000000000000000000000000000000020020000000000000000,
                  0x0000000000000022000000000000000000000002000000200000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000020000000000200000020000000200000000000000,
                  0x0000020000000000000000000000000000002000200000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000200000000000000002000000200000,
                  0x0200000000002000000000000020000000000000000200000000000000000000,
                  0x0000000000000000000000020000000000000200000000200002020000000000,
                  0x0000000000000200000002000000200000000000000000000000000020000000,
                  0x0000000000000000000000000000000002000000000000000000002000000000,
                  0x0000200000000000000000000000000002000000020000000000000000000000,
                  0x2000000000000020000200000000200000000000000000000000000000002000,
                  0x0000000000000200000000000000000000000220000022000000000000000000,
                  0x0002020000002002000000020000000000002020000000000000000000200000
                ]
              freelyPackedNat%[
                  0x20000000000002020000000020002002000,
                  0x0000000000000000000002002002000000000000000000000000200000000000,
                  0x0020000200000000000000000022000000000000000000002002000020000000,
                  0x0000002000000000000000000000000000000000200000020000000200000000,
                  0x0000020000000000000002000000000000000000000000200000000000002000,
                  0x0000000000000000000020002002000000000000000020000000200000200000,
                  0x0200000000000000000200000000000000002000000002000000000000000000,
                  0x0000000002000002000000020000000020000000000000200000000000002002,
                  0x0200000200000020000000000000000000002000000000000000000000000000
                ]))

/-- Chunk 10 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk10 : ℕ :=
  packedWordAppend 8880
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000020000000000002000000000000000,
                  0x0020000200000000000000000000200000000000000000000000000000200000,
                  0x0000000000000000000000000020000000000000000000200000000000000020,
                  0x0000000000002000000000000000000000000000000000000000020000000000,
                  0x0000000000220000000000000000000000000000020000000000220000002000,
                  0x0000000000000000020000000000000002000000200000000000002000000000,
                  0x0000000200020002000000020200000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0020000000002020000220000000000002000000002000020000000000000000
                ]
              freelyPackedNat%[
                  0x2000000200000000000000000000000,
                  0x0000020000000000000000002000200200000000000000000000000000000000,
                  0x0002000000020000000000000000000000200000000000000000000000002000,
                  0x0200000000000000000000000020000000000200000000000000000000200000,
                  0x2000000200000020000000020000002000020000000000000200000000000000,
                  0x0000000000000020000000000000000000000000000000000000000002020000,
                  0x0000000002000000000000000020000000000000000000000000000000000000,
                  0x0200000000000000000200000000000020000000000000002000000000000000,
                  0x0000000000000000000000000000000000000002000002020000002000000200
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20002000000000000000000000000000000000000,
                  0x0002000020000000000000200000000000000000000020020000000000000000,
                  0x0200000000000000000000020000000020000000000000000000000000000000,
                  0x0000000000000000020000000000000000022000000000000020000000000000,
                  0x0000000000000000000200000002000002000000000000002000000020000000,
                  0x0000000000000002000200000020000002000000000000000000000200002000,
                  0x0000000000000000000000000000000000000000000000000000220000000000,
                  0x0000000000000000000000000000000020000000000000200002020000000000,
                  0x0020000000000000020000020000000000000020200020000020000000200000
                ]
              freelyPackedNat%[
                  0x200000000200002020000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0020000002000000000000020000000000000200222000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000202000200,
                  0x2000020000000000000000000000000000000020000000000000000000000000,
                  0x0002200000020000000000000000000000200000000000000000000000000000,
                  0x0000000000000002000000000000020002000000200000020002000000000000,
                  0x0000200000000000002000000000000000000000000020000200000000000000,
                  0x0000000000000000000000200000200000002000000000000000000000020000
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000020000000200000200,
                  0x0000000000020000000000200000000002000000200000000000000000002000,
                  0x0000000000000000020000000000000000020000000000000000000020000000,
                  0x0000000000000000000000000000000000000000020000000000000200000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0200000200000000000000020000000000000200002000000020000000000000,
                  0x0000000000000000000000000000000000000000000000002200200000000000,
                  0x0020000000000000000000000000200000000000000000000000000000000000,
                  0x0000020000000000000000000200020000000000000000000000000200000000
                ]
              freelyPackedNat%[
                  0x2000000002002000000000000000000,
                  0x0000000000220000000000000000002000000000020000000000000000000000,
                  0x0000000000000002000000000000000000000020200000000000000000000200,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000002200000000000000000000,
                  0x0000002002000000000000000020000000020000002000000000000000000000,
                  0x0000000000002000000000000000000002000000000000200000020000000000,
                  0x0000020200000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000002000000002000000000002020
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000000000000000000000000000000200000,
                  0x0000000020000000000000000000000000020202000000000200000000000000,
                  0x0000000000000000000000000000000000000000020000000200000000000020,
                  0x0000000000000000200000000000002002000000002020000000000000000000,
                  0x0000000000020000000000000000020000000000000000000020000000000020,
                  0x0000200000000000000000000200000200000000000002000000000000000000,
                  0x0020000000200000000000002000000000000020000000200000000000000000,
                  0x0202000020000000000000000000000000000000200020000000000000000000,
                  0x0200000000020000000000000000000000000200002000000000000000000002
                ]
              freelyPackedNat%[
                  0x20000000000220000020000000,
                  0x0000000200000000000000000000000000000000002000002200002020000000,
                  0x0000200000000002000200000020000000000000000000000000000000000000,
                  0x0000000000022020000000000000000000000000000000000000000000000002,
                  0x0000000002000000000000000200002200000000000000202000000000000000,
                  0x0002000000000002020000000000000000000000000020000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000002000000,
                  0x0002000000000000000000000000000000220000002200000000000000020000,
                  0x0000000000000000000000000000000000000000200000000000000000000002
                ]))

/-- Chunk 11 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk11 : ℕ :=
  packedWordAppend 8880
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000200000000002000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000200000000000200000002000002000000000000002000000000000,
                  0x0000200020000000002000000000000000000000000000000002000000000000,
                  0x0000000000200000000000000000000200000000002000000200000002000022,
                  0x0020000000000200000000000000000000020000202020000000000000000020,
                  0x0000000000002000000200000000000000000002000000200000000000000000,
                  0x2000000000000020000000000000000000020000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000200000020,
                  0x0000000000000002000000002000002000000000000000000000000002000000,
                  0x0200000002000000000000200000200020000000002000000000020000000000,
                  0x0000000020000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000020000200000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000002000000000002000000020000000002000000000000000000002,
                  0x0000000002000000020000000000002200000000000000002000000000000000,
                  0x0200000000000002000000000000000000000000000000000000002000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000,
                  0x0200000000000000000000002000020000000000000000000000000000000000,
                  0x0000000000002000000000000000002000020000000000020000000020000200,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0002000000200000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000200002000,
                  0x0000020000200000000000000000000000000200000000000002000000000000,
                  0x0000000000000020000000000000200000000000000200000002000000000000,
                  0x0000000000000200000020000000000200020000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000002000000000,
                  0x0000000000002000000000000002020000002000000000002000000000000200,
                  0x0000000000000000000000000200000202000000000000020000000000000200,
                  0x0020000000000000000000002000000200000000000002002000000000000000,
                  0x0002000000000002000000002020020000000000000000000000000000000200,
                  0x0200000000020000000000200000000000000000000000000002000000200000,
                  0x0000000000000000020000000000000000000000000000000020000020000000,
                  0x0000022000000000000002000000200000000000000000020000000000000000,
                  0x0000020000000200000000000000000000000000000000020000002002002000
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000002000000002,
                  0x0000000000000000000020000000002000000020000000000002000200000000,
                  0x0002020000000000000000000000000000000000000020000020000000000000,
                  0x0000000000000000200000000000020000020000000000000000000002200000,
                  0x0200000000000000000000000000000000000000000002000000000000000002,
                  0x0000000000000000200000000000002000000000000000000000000020000200,
                  0x0000020000000000000000000000000000002000000200000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000020000002000000020000000000000000000020000000000
                ]
              freelyPackedNat%[
                  0x20200002000000000000000000000000000,
                  0x0000200020000000002000000000000000000000000000000200000000000000,
                  0x0202000020200000000000200000000000002000000000000000000000000002,
                  0x0000000000000000000002020000000000020000002000000000002000000020,
                  0x0000020000002000000000000000000000000000000000000000000000000200,
                  0x2000000000000000000000000000000000020000000000020000000000000000,
                  0x0000000000000000020000000000000020000000000000002000000000000020,
                  0x0002000000000000000000002000022000000000000020000000000000000000,
                  0x0000000000000000000002000000000000000000000000000020000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000,
                  0x0000002000000000000000000000000000000200000000000000000000000000,
                  0x0000002000000000000000000200000000000000000000020020000200000200,
                  0x0000200000000000020000002000000020000020200000000000022000020002,
                  0x0000000002000000000020000000000200000020000000000000000000000000,
                  0x0000000000000000000200000000000000000200000000000020000000020000,
                  0x0000200000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000200000002,
                  0x0000000200000000000000000000002000000000000000000000000000000220
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000002000020000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000022020,
                  0x0000020000200000000000000000000000000200000200000002000002000000,
                  0x0020000000000000002000000000000000002000000000000200000000200000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000020000000000000000000000000000002000000002,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000200000200000000000000020000002000000000000020000000000020000
                ]))

/-- Chunk 12 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk12 : ℕ :=
  packedWordAppend 8888
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000200000000000000000000000000020000000200,
                  0x0002000000000000000000000000000000000002200000000000200000000000,
                  0x0000000000000000220000000000000000000000020000002000000000000000,
                  0x0000000000000000000000200000000000000000000002020002000000000200,
                  0x0020000000000002000002200200200000000000000200000000000020000000,
                  0x0000002000000200000020000000000000000000002200000000000000000000,
                  0x0000000000000020000000000000000002000000200000022000000000000200,
                  0x0000000020000002000000000000000000000000000000000000020000000000,
                  0x0000020000202000000000000000000200000000000000000000000020000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000020000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000002000000,
                  0x0000000000000000000002000000200000020000002000200000000000002000,
                  0x0000000000000200020020000000000000000000000000000000000002000000,
                  0x0000000000000000000002000000000000000200200000020000000000000000,
                  0x0000000000000000002000000000000000202000000000000000020002000000,
                  0x0002000000020000000000002000000000000020000000000000200000000000,
                  0x0002000002000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000020000000000000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000200000000000000000000002000020,
                  0x0000020000000000000200020020000000000000000020002000002000000000,
                  0x0000000000022000000000000000000000000000000000200000022000002000,
                  0x0000000000000000000200000000000000000000000000000000000000020000,
                  0x0000000000000000022000000000000000000000000000000000000000200000,
                  0x0000000002000000200000000000000000002000000000000000202000020000,
                  0x0000000200000002000002000000020000000000000020000000000000002000,
                  0x0000000000000200000022002002000000200000000002000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000020000000
                ]
              freelyPackedNat%[
                  0x20000000200,
                  0x0000000000000000020000000000000200000000000000020000000000020000,
                  0x0000000002000000000000002000002000000000000000000000000000202000,
                  0x0200000000002000000000200000000000000020000000000000002000020000,
                  0x0000000000000020000000000000000000000000000000000002020020000000,
                  0x0000000000000020000020000000200000000000000000000200000202000020,
                  0x0000000000002000000000000020000000000000000000002000000000000002,
                  0x0000000000000000000000000000000000000002000000200020020000000000,
                  0x0000000000000000020002000200000000000000000002000000000020000000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x202000002000000020000200000000000000000200,
                  0x2000000200000000000000000000000000000000000000000200000000000000,
                  0x0200000020000000000000200002000000000000000000002200000000020020,
                  0x0000000000000020000000000022000002200200200000000002000220000000,
                  0x0000200000002000000000000000000020000000000200000000022200000200,
                  0x0000000000200000000000000020000000000000000000000000000000000000,
                  0x0000000002000000000000020000000000000002000000000000000000200000,
                  0x0000000000000000220000000000020000000000000200000020000002000000,
                  0x0000200000000000000000000000000000020002000000000002000000000000
                ]
              freelyPackedNat%[
                  0x20200000000000000000000,
                  0x2000000000000200000000000000000000000000000000000000002000000000,
                  0x0000200000020000000000000000000020000000000000000000000000000000,
                  0x0000220000002000020000000000000002000000000000000000200000020000,
                  0x0000000000000000000000000002002000000000000000000000000000000000,
                  0x0000000020000000000000002000020000000000000020000020000002000000,
                  0x0000000000000000000002200000000000000000002000000000000000200000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000200000200020020002000000000000000000000002000000200
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  0x0002000000000000002000000000000000000000000000000000000000000000,
                  0x0000000020000000000000200000000000002000000000000000000000000000,
                  0x2000000020020000000002000000020000020000000000000000000020000002,
                  0x0000002000000000020000000000000000000000000000002000000000000000,
                  0x0000000000000000200000000020000000000000000000020000000000000000,
                  0x0000000000000000000200000020000000002002000000200000002000002000,
                  0x2002000000000000020000000000000200000000002000000000200000000000,
                  0x0000000000000000000000000000000000000000020020000000000200000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  0x0000000000000020002000000000002020000200000000000000000000000002,
                  0x0000000000000000000000002000000000202000000000000020000202000000,
                  0x0000000200000000000000000000000000000000200000000000002000000000,
                  0x0000200000000000000000000000000020000000000200000000000000000000,
                  0x2002000000000000000000002000000000000000000000000200020000000200,
                  0x0000000000000000000000000000000020000000000000000000000000200000,
                  0x0200000000000002000000000000000000000000000000000000000000200000,
                  0x0000000200000000000000200000000000020000000000000200020020000002
                ]))

/-- Chunk 13 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk13 : ℕ :=
  packedWordAppend 8884
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  0x0000000000000000000000000000000020200000200000002000000000000000,
                  0x0000020000220000000000000000000000000000002002000200200000020000,
                  0x0000000002020000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000200000000000000200000002000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000002,
                  0x0000000200000000000020000000000000000000020000000200000000000000,
                  0x0000000000000000200000000020000000000000002000000000000000000002,
                  0x0000000000000000000000000200000000000000000000000000000200002000
                ]
              freelyPackedNat%[
                  0x200000002020000000000000200020020000000,
                  0x0020000000200000000000000000000200000000020000000002000000000000,
                  0x0000000020000000000000000000020000000000000000000000000000000200,
                  0x2000000200000020000000000000200000000000002000000000000000000000,
                  0x0000000000000220000000000002000000000000020000002000000020000020,
                  0x0020020000000000000000020000000002000000000000000000000000000000,
                  0x0000000000000200000000000000000000000002000000000000000000000000,
                  0x0002000000000000000000000000000200000020000002000000200000000000,
                  0x0000000002000000000000020000000000000000000000000000000000200000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000020000000000200022020000000000,
                  0x0002000000000000000020000000000000000000000000002000000000000000,
                  0x2000000000000000000000020020000000000000022000020000002000000000,
                  0x0000000000000000002000000000000000000002000000000000000200002000,
                  0x0000000000000000000000000000000200000000000002000000000000020000,
                  0x0000000002200200000020000000000000000000000000000002000000200000,
                  0x0000000000000002000000000000000000002000000000000000002000000000,
                  0x0000000000000000000002000000000000000000000000000000000020200002,
                  0x0000002000000000000000000000020000000000000000000000000000000020
                ]
              freelyPackedNat%[
                  0x2002002000000000000000200002000000200,
                  0x0000020000020000000000000000000000000000000000220000000000000000,
                  0x0002000000000000000200000000000000000000200002000000000000000000,
                  0x0020000000000000020000000000000000000000000020000002000000200000,
                  0x0200000002000002000000000000000000000000200000000020000000000200,
                  0x0000000000000000000000000000220000000002000000000000000000000000,
                  0x0000002000000220000000000000000000000000000000000000000000000002,
                  0x0000000002002000200000000000000000200000200000000000000200000000,
                  0x0200200000020000000000000000000020200000200000000000000000000000
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000000000000002000000000000,
                  0x0000000020000000000000200020000000000000200000000000000002000200,
                  0x2000000000000000000002000000000000000200002000000000000000000000,
                  0x0002000000000020000002000000000000000000000000000020000000000000,
                  0x0000020000002000200200000000000002000000000000020000000000000000,
                  0x0000000000000000002000200000000020000000000000200000020000000000,
                  0x0000000200000000000000000000200020000000000000000000000000000000,
                  0x0000000000020000000000000000002000000000000002200000000000200000,
                  0x0000000000000000000200000000000000002000000200020020000000000000
                ]
              freelyPackedNat%[
                  0x20000002000020000000200000000000020000000,
                  0x0000000000200000000020000000000000000000020002000000000000020000,
                  0x0000000000002000000220000000000000000000200000000000000000000000,
                  0x0000002000000000002000000000020000000002000000020000000000000000,
                  0x0000000000200000020000002000000000020000000000000000000000000000,
                  0x0020000000000000000000000200000000000200000000000002020000000000,
                  0x0220000000002002000000000020000200000000000200000020000000000000,
                  0x0000000020000000000000000000000000000000000000000200000000002000,
                  0x2000002200000000000000000000000000000020000000000000000000000020
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000000000000000000020,
                  0x0000020000000200000000000200020000000002000000200000002000002000,
                  0x2002000000000000000002000000000200000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000200000200000,
                  0x0000000000000000000000000020000000000000000000000020000002000000,
                  0x0000000200000002000002000000000000002000002000000000000020000000,
                  0x0000000000000200000002000000020000200000000002000220000000000000,
                  0x0000020000000000000000000000000000000000002000020000000000000000,
                  0x0200000000000000000000200200000020000000200000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000200000020000000000000000000020000,
                  0x0000000000000000000000000000000220000000000000000000000000202000,
                  0x0200000002000002000000000000000002000000000000000000000002200000,
                  0x0000200000000020000000000000000000020000000000000000000020000000,
                  0x0000000000200020000020000000200000000000000000000000000002000000,
                  0x0000000002002020000000000020000000000000200000000000000000000020,
                  0x0000002000000000000000000200000020000002000000020020020000000000,
                  0x0000200000000000020000002000000000020000000002000000000000000200,
                  0x0020000000000000002020000000000000000000000022000002000000000000
                ]))

/-- Chunk 14 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk14 : ℕ :=
  packedWordAppend 8864
          (packedWordAppend 4432
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000020000200000000000000000000000000000,
                  0x0000000200000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000200000000200000000000000000000000000000,
                  0x0000000000002002000000000000020000000000000200000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000002000000000000000000000,
                  0x0000002000000000000000000000200000000000002000000000000000000000,
                  0x0000000000000000000000200020000000000000000200000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000220000200000000000000000,
                  0x0000000000000000002000000000000000000000000000000200000000000000,
                  0x0000000000020000200000000000000000000200000000000000000000000000,
                  0x0002000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002220000000000000,
                  0x0000000000000000200000000000202000200000000000000000000000000000,
                  0x0200000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000002002000000000000000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x2000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000202000000000000000,
                  0x0000000000000002000000002000000000000000000000000000000000200000,
                  0x0020000000000000000000000000000000000000000000000000020000000000,
                  0x0000000000000002000000000000000200000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0200020000000000000000000000000000002000000000020020000000000000,
                  0x2000000000000020000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000020000000020000200000000000020000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000200000,
                  0x0000000000000020000000000000000000000002000020000000000020000000,
                  0x0002000000000000020000200000000000000000000000002000000000000000,
                  0x0000000000000000000020000000000000000000000000000002000000000000,
                  0x0000000020000000000000000002000000000000000000002000020000000000,
                  0x0000020000000000000000000200000000000000000000000000000000000000,
                  0x0002000000000000002000020000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4432
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000200000000000,
                  0x0000000000000000000000000000000000000200002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000020000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0200000020000200000000000000020000000000000000000020000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000002000,
                  0x0000200002000000000000000200000000000000000020000000000000000000,
                  0x0000000000000000000000200020002000000020000000000000000000000000,
                  0x2000000000000002000000000000000000000000002000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000002000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000002000000000000000000000000020200000000000000000000000000000,
                  0x0000200000000000000200000000000000000000000000000200202000000000,
                  0x0020000000000000000000000002000000000020000000200000000000000000,
                  0x0000000000000000000200002000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000200000000000000000,
                  0x0000000000000000000000002000000000020000000000000000000000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000002000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000002000200000000000000000200000002000000000000000000200000,
                  0x0002000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020002000000000000000000000000000000200000000020,
                  0x2000000000000000000200000000000000000000000020000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000200000000000000000000000000,
                  0x0000002000020002000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000002000000002020000000000000000000000000000,
                  0x0020000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000020200000000000000000000000000000020000000,
                  0x2002000000000000000000000002000000000000000000000000000000000000,
                  0x2000000000000000000000020000000000000200000000000000000000000200,
                  0x0000000000000000002000000002000000000000000200000000000000002000
                ]))

/-- Chunk 15 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk15 : ℕ :=
  packedWordAppend 8864
          (packedWordAppend 4432
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x2000000000000000,
                  0x0000200000200000000000000000000000000000000000000000000000000000,
                  0x0000200000000000020000000000000000000000000000000000020000000000,
                  0x0000000000200000000000000020000200000000000000000002000000000000,
                  0x0000000020000000000000000000000000000000000000000200000000000000,
                  0x2000000000000002000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020002000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000002000,
                  0x0000020000000000000000000000000000000000000000020000000000000000
                ]
              freelyPackedNat%[
                  0x2000002000000000200000000,
                  0x0000000000002000000000002000000000000200000000000000200000000000,
                  0x0000000000000020000000000000002000000000000000200020000000200000,
                  0x0000000000000000000000000000000000000000000200000000000000020000,
                  0x2000000000000000000000000000000000020200000000000200000000000000,
                  0x0000200000000200000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000200002000000000000000000,
                  0x0000000000000200020000000202000000000020000000000000000000200020
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x20000200000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000002000000000,
                  0x0020000000020000000002000000000000000000000000000000020000000000,
                  0x0000000020000000000000000000000000200000000002000020000000000000,
                  0x0000002000000000000000000000000000000200000000000000000200000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000002000000000000000000000000000000,
                  0x0000000000200000000020000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000,
                  0x0000000000000000000000000000000000000000000000000000020000200000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000000000000000200000000000000000000000000000000200000000200000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000002000200000000000000,
                  0x0000000000000000000000000200000000000000020000000000000000000000,
                  0x0000000020000000000200000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000
                ]))
          (packedWordAppend 4432
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x20000000000000000000000000000,
                  0x0000000000000002000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000200002000000000000000202000200000000,
                  0x0000020020000000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000000000000000000002200000000020000000,
                  0x0000000000000000000000020000000000000000000020000000000000000000,
                  0x0000020000200000200000000000000000000000000002000000000000000000,
                  0x0000000000000020000000020000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000200002000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000,
                  0x0000000000000200000000000000202000000000000000000000000200000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000002000000000000000000000000020000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000200000000000000000000000000000000000200000000000000020000,
                  0x0000000000000000200020000000000000000000000000020000000020000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000000000000000000000020000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000002000020000000000000000000000000000000000000000000000020000,
                  0x0000000002000000000000000000000000000000000002000000000000000000,
                  0x0020200000000000000000200000002000000000000000000000020000000000,
                  0x0000000000000000000000002000000000000000020000000000000000000000,
                  0x0000000000000000200000000002000000000000002000000000000000200000,
                  0x0000000000000002000000000200000000000000000000000000000200000000
                ]
              freelyPackedNat%[
                  0x200000000000000000002000000000,
                  0x0000000200020000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000002000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000002000000020000000000000,
                  0x0000000002000000000000000000000000000200200000000000000200000000,
                  0x0000000000002000000000000000000000000000000000000000000002000000,
                  0x0000020000000000000000002000000000000000000000000000000000000000
                ]))

/-- Chunk 16 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk16 : ℕ :=
  packedWordAppend 8896
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000002000,
                  0x0000000000000000002000000002000000000000000000000000020000002000,
                  0x0000000000000002000000000000000000000000000002000000000000000000,
                  0x0000200000000000000000000000002000020000000020000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000200000000200000000000000,
                  0x0000000000000000000000000000020000000000020000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000002000002,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000200000,
                  0x0000000000000000000000000000000020000000000000200000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000002000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000020000002000,
                  0x0000000000000000000020000000000000002000000000000000000000000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000000000000000000020000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000002020000000000,
                  0x0002000020000000020000000000000000000000000000000000000000200000,
                  0x0020000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000020000,
                  0x0020000000000000000002000000200000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000002000000000000002000000000,
                  0x0000000200000000020000000000000000000020000000020000000000002000
                ]
              freelyPackedNat%[
                  0x20000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000200000000000000000000,
                  0x2020000200000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000020000002000000000002000000002000020000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000000000200000000000000200000020000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000200000,
                  0x0000000000000002000020000000000000000000000000000000000022000000,
                  0x0000000000000000000000000000000000020000000000000200002020000000,
                  0x0000000000000000000000000020000002000000000200000000020000000000
                ]
              freelyPackedNat%[
                  0x2000000002000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000002200000,
                  0x0000200000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000000000000000000000020000002000000000000000000,
                  0x0020000000000000000000000000000000000000200000000000000000000200,
                  0x0000000000000000000000000000000002000000000000000000000200000200,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0020002000000000000000000000000000000000000000200002000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000200
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200002000000000000020,
                  0x0000000000000000000020000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000200,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000002000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000220000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000020000002000000000000000000,
                  0x0000000000220000000000000000002000000000020000000000000000000000,
                  0x0000000000000002000000000000002000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000000002200000,
                  0x0000000020000000000000002000000000220000000000000000000000000000,
                  0x0020000002000000000000000020200002000000002000000000000000000000,
                  0x0000020000002000000000000000000002000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020
                ]))

/-- Chunk 17 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk17 : ℕ :=
  packedWordAppend 8896
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000000000000000000000000000000020002000000,
                  0x0000000000000000000020000000000000000000000200000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000020000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000002000000020000000000000000000000200200000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000020000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000020000000000000200000000000,
                  0x0020000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000002000000000000,
                  0x0000000000000200000002000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000220000000,
                  0x0200000000000000000000000000000022000000200000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000020000000000000000000000200,
                  0x0000000000000000000000000000200000000200000000000202000020000000,
                  0x0000000000000022000000000000000000000000000000000200000000000000,
                  0x0000020000002000000020000000000002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000002000000000000020,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000020000200000000200000000000000000,
                  0x0000000002000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000002000020000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000200000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000002000000000000000000,
                  0x0002020000000000000000002000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000200000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000200000000
                ]))
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x220000000000,
                  0x0000000000200000000200000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000002000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000200000000000000000000002000000200000000000200000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000020000000000000000000000000000020000,
                  0x2000000000000000000000020000000000000200000000000000000000000000,
                  0x0000000000000000000000000002000000000000020000200000000000000000,
                  0x0000000000000000002000000000000000000002000000000000000000000000,
                  0x0000000000000000022000000000000000000000000000000002000000020000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  2 × 0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000000000000000020000000000000000,
                  0x0000000000000000000000002200000000000000000000200000000000000000,
                  0x0000000000000000000000020000000000000000000200000000000002000000,
                  0x0000000002000000000000000000000000000000000000000020000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200002020000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000002000000000000000000000000000000,
                  0x0002000000200000002000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000020000200000000000000000000000000000000000200000000,
                  0x0000000000020000000000000020000000000000000000000000002000000000,
                  0x0000200000000000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000200000002000000200000000000000000000000000000000,
                  0x0000000000000000002002000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))

/-- Chunk 18 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk18 : ℕ :=
  packedWordAppend 8892
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000020000000000000000000000000002000000000000020000000000000,
                  0x0000000200000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000200,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0002000000000000000000000002000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000020000000000000000000000000020
                ]
              freelyPackedNat%[
                  0x2000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000002000000,
                  0x0000000002000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000020000000000000000000000000000020000000000000000000000000000,
                  0x0022000000000000000000000002000000000000000000000000000000000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000020,
                  0x0000000000000000000000000000002000000000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000200,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000
                ]
              freelyPackedNat%[
                  0x20200000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000002000000000000002000000000000000000,
                  0x0000000000000000000000000000020000000020200000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000022000000000000000000002,
                  0x0000000000000000000000000000000000002000000000000000000002000000,
                  0x0000020200000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000020000000000,
                  0x0000000000000020000002000000000000200020000000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000020000000000000000000200,
                  0x0000000200000000002000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000,
                  0x0000020000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000000000000000000002002000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000200000000000000020000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000200000000000000000000000000000000000000000000000002000,
                  0x0000000000000000000000000000000020000020020000000000000000000000,
                  0x0000020000000000000200000020000000000000000200000020000000000200
                ]
              freelyPackedNat%[
                  0x20000200000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200020000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000000000020020000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000020000000000000000000000000000002000,
                  0x0000000020000000000000000002200000000000000002000000000000000000
                ]))

/-- Chunk 19 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk19 : ℕ :=
  packedWordAppend 8892
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000000,
                  0x0000200000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000020000,
                  0x0000000000000000002000000000000020000000000000000000000020000000,
                  0x0000000000000000000000002000000000000000000000000020000000000000,
                  0x0000002000000000000002000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000002000000000000020000000000000000,
                  0x0000000000200020000000000000000000000000000002000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000200000000000202000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000002000000000000000020000000000000000000000000000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  0x0000000020000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000020000000000000000200000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000200000000000000000000200000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000200000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000200,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000200000000000020,
                  0x0000020000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000020000000000000200000000000,
                  0x0000000000000000000200022000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000202000000000000000000000000000,
                  0x0000000000000000000000000000200000000002000000000000000000000000,
                  0x0020000000000000000000000000000000000000000002000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000020000,
                  0x0000000000000000200000000000000000000000020000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000,
                  0x0002000000200000000000000000000000200000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000002,
                  0x0000000002000000000000000000000000200000000000000000000000200000,
                  0x0200000000000000000000000000000000000000000000000000000200000000,
                  0x0000020000002000000000000000000000000000000000020000000000002000,
                  0x0000000000000000002000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000020000000000000000000000000000000000002,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000002000200000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200002000000
                ]
              freelyPackedNat%[
                  0x2000000000000000,
                  0x0000000020000002000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000020000000000000000200000,
                  0x0000000000000000000000000000000000000000000000200020000200000000
                ]))

/-- Chunk 20 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk20 : ℕ :=
  packedWordAppend 8844
          (packedWordAppend 4420
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000200000000000000000020000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200020000000000000000000000000000000,
                  0x0000000000000000000000000000002000200000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000020000000000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x200200000000000000000,
                  0x0000000000200000000000000000000200000000002000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000020000002000000000000000000000000000000000000020000000,
                  0x0000000000200000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000020000200000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4420
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x2000000000000000000000000000200000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000002000000000000000000000000020000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000002000000000000000000002000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000020000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000200000000000000000000002000000000200,
                  0x0000000000000000000020000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x20000000000000000000000000000002000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000002,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000200000,
                  0x0000000000000000000000000000000000000000000002000000000000200000,
                  0x0000000000000000002000000200000000000000000200000000000000000000,
                  0x0000000000200000000000000000000000002000000000000000000020000020,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000200000000020000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000020000000200000000000000000000000000
                ]))

/-- Chunk 21 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk21 : ℕ :=
  packedWordAppend 8840
          (packedWordAppend 4420
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000200000200000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000020000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200020000000000000000000000000000000000000000200000000000000,
                  0x0000000000000200000000000000000200000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000020000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x200000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0020000000000000000200000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000
                ]))
          (packedWordAppend 4420
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x22000000200000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000002000000000000000000200000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000200002000002000000000,
                  0x0000000000000000000002000000000000000002000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000020000000002,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000000000000002000200,
                  0x0000000000000000000000000200000200000020000000000000000000000000
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x20000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000200000200000000000000,
                  0x2020000000000000000000020000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000020000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))

/-- Chunk 22 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk22 : ℕ :=
  packedWordAppend 8888
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000200,
                  0x0000000000000000000020000000000000000002000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000020000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000020000002000000000000000,
                  0x0000020000000000000200000000000000000000000000000000002000000000
                ]
              freelyPackedNat%[
                  0x2000000000000020000000000000000000020000,
                  0x0020000000000000000000000000002000000000000000200000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x2000000000000000000000000000220000020000002000000200000000000000,
                  0x0000002000000002000020000000000000000000000000000000000200000000,
                  0x0000000000002000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000002000200200000000000000000000000000020000,
                  0x0000000000000000200000000200000000000200000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000002000000000000020000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000020000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000002000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000020000002000000200000020000000000000200000000
                ]
              freelyPackedNat%[
                  0x20000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000200000000000000000000000000,
                  0x0200000020000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000200020000000000000000200000000000000,
                  0x0000000000000000000000000000000000200000020000000000000000000020,
                  0x0000000000000020000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000002000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  0x0000000000000002000000000000020000000000000200000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000200000020000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000002000,
                  0x0000000000000000020000000000000000020000000000000000200000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000002000200000000000000000000000000000020000002000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000200000000000002000000000000020,
                  0x0000000000000000200000000000000000000000200000020000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000020000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0220000000000002000000000000000000002000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000002000,
                  0x0200000000000000000000000000000000200000000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000020000000000,
                  0x0002000000000000020000000000000000000020000000000000200000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000002000000200000000000000000000000000000000002,
                  0x0000002000000200000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000200000000000000000000020000020000
                ]
              freelyPackedNat%[
                  0x20000000000000200000000000002000000000000000000000000000,
                  0x0000000000000000000002000000200000000000000000000200000000000000,
                  0x0000000000000200000020000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000200000020000000200000000,
                  0x0000000000020000000000000000000000000002000000000000020000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))

/-- Chunk 23 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk23 : ℕ :=
  packedWordAppend 8888
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000002000000200000000000000000000000020020,
                  0x0000000000002000000200000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000200000000000000000000200000000000000000000000020,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000200020000000000000000020000000000000000000000000000000000,
                  0x0000002000000200000020000000000000000020000000000000000000000020,
                  0x0000020000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000020000000000,
                  0x0000000000000000000000002000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000020000000000000200000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000220000020000000000000000000000000002000000200000000,
                  0x0000020000002000000000000000000000000000000000000000000000000202,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000002000000000020000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020020000000200000000000000000,
                  0x0022000000000000000000000000000000000000000020000000000000200000,
                  0x0000000000000002000000000000000000000000000200000020000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000200,
                  0x0000000000000000002000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000200000000000,
                  0x0000000020000000000000000000000000000000000000000020000002000000,
                  0x0000000000000000000000000000000000020000000000000002000000000000,
                  0x0000000000000000000000000000000000200000000002002000000000000000,
                  0x0000000000000000000200000020000000000000000000000000002000000000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000020000,
                  0x0002000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000020000000000000000000000000000000000,
                  0x2000000000000000000000000000000000020000000000000200000020000002,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000200000000000000,
                  0x0000000000002000000000000000000000000002000000000000020000002000,
                  0x0000020000000000020000000000000000000000000000000000000000000000,
                  0x0022000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000020200000000000000000020000002,
                  0x0000000000000000000000000002000000000000000000002000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000002000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000020000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000002000000200000020000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000,
                  0x0000000000000000000000000000000020000000000000000000020000000000,
                  0x0000000000000000000000000000000000000000000002000000200000000000,
                  0x0020000002000000000000020000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0200000000000020000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000200000000000000002000000000000000,
                  0x0000000000000000000200000000000000000000200000000000000000200000,
                  0x0000000000000000000000000000000000000002000000000000020000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x2000000200000000000002000000000000000000000000000000000000000000,
                  0x0000000200000200000000000000000000000000020000000000000200000020,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000002000,
                  0x0000000000000000000000000000000200000020000000000000000000020000,
                  0x0000000000000000000000020000000000000000000000000000000000000000
                ]))

/-- Chunk 24 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk24 : ℕ :=
  packedWordAppend 8876
          (packedWordAppend 4436
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000200000020,
                  0x0000000000002000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020
                ]
              freelyPackedNat%[
                  0x20000002000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000002000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000200000000000002000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000200000000000000000000000000000000002000000200000020000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0020000000000000000000000000000000000200000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000200000020000002000000000000000000000,
                  0x0000002000000000000020000000000000000000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000200000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4436
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000,
                  0x0000200000020000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000002,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000002000000200,
                  0x0000000000000000000000000000000000000000000000000000000000002000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000200,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000200000020000,
                  0x0000000000000000000000000000000000000000000020000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000002000000000000,
                  0x0000000000000000000000000000000000000000000200000020000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000002000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000002002000000000000000000000000000
                ]))

/-- Chunk 25 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk25 : ℕ :=
  packedWordAppend 8872
          (packedWordAppend 4436
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000200000020000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000,
                  0x0000000000000000000000000200000020000002000000000000000000000000,
                  0x0000000000000000020000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000020000002000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000200000000000002000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000200000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000200000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000200000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000002000000000000000000002000000000000020000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000002000000200,
                  0x0000000000020000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000002000000200000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4436
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000020000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000002000,
                  0x0002000000000000000000000000000200000000000000000000000000020000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000200000000000000000000000000020,
                  0x0000000000000000000000000020000000000000000000000000000000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  0x0000020000000000000000000020000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000,
                  0x0020000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000002000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))

/-- Chunk 26 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk26 : List ShiftMaskRow :=
  [
   ⟨1,
    (packedWordAppend 17792 candidate27AlternateSparse815Via17794MasksChunk0
      candidate27AlternateSparse815Via17794MasksChunk1)⟩,
   ⟨2,
    (packedWordAppend 17776 candidate27AlternateSparse815Via17794MasksChunk2
      candidate27AlternateSparse815Via17794MasksChunk3)⟩,
   ⟨3,
    (packedWordAppend 17784 candidate27AlternateSparse815Via17794MasksChunk4
      candidate27AlternateSparse815Via17794MasksChunk5)⟩,
   ⟨4,
    (packedWordAppend 17768 candidate27AlternateSparse815Via17794MasksChunk6
      candidate27AlternateSparse815Via17794MasksChunk7)⟩,
   ⟨5,
    (packedWordAppend 17784 candidate27AlternateSparse815Via17794MasksChunk8
      candidate27AlternateSparse815Via17794MasksChunk9)⟩,
   ⟨6,
    (packedWordAppend 17760 candidate27AlternateSparse815Via17794MasksChunk10
      candidate27AlternateSparse815Via17794MasksChunk11)⟩,
   ⟨7,
    (packedWordAppend 17772 candidate27AlternateSparse815Via17794MasksChunk12
      candidate27AlternateSparse815Via17794MasksChunk13)⟩,
   ⟨8,
    (packedWordAppend 17728 candidate27AlternateSparse815Via17794MasksChunk14
      candidate27AlternateSparse815Via17794MasksChunk15)⟩,
   ⟨9,
    (packedWordAppend 17792 candidate27AlternateSparse815Via17794MasksChunk16
      candidate27AlternateSparse815Via17794MasksChunk17)⟩,
   ⟨10,
    (packedWordAppend 17788 candidate27AlternateSparse815Via17794MasksChunk18
      candidate27AlternateSparse815Via17794MasksChunk19)⟩,
   ⟨11,
    (packedWordAppend 17684 candidate27AlternateSparse815Via17794MasksChunk20
      candidate27AlternateSparse815Via17794MasksChunk21)⟩]

/-- Chunk 27 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk27 : List ShiftMaskRow :=
  [⟨12,
      (packedWordAppend 17700
        (packedWordAppend 8848
          (packedWordAppend 4424
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000,
                  0x0000000020000000000000000200000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000020000000000000000000000000,
                  0x0020000000200000000000020000000002000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000020000000000000
                ]
              freelyPackedNat%[
                  0x200000000000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x22000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000020000000000000
                ]))
          (packedWordAppend 4424
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000020000000000,
                  0x0000000000000000020000000002000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x2000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000020000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000020000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000200000,
                  0x0020000000000000002000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8848
          (packedWordAppend 4424
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000200000000000000000000,
                  0x0000000000002000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000000000002000000000000000000000000002000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000020000000,
                  0x2000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000020000000002000000000000000000000000000000000000000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000020,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000
                ]
              freelyPackedNat%[
                  0x20020000000000,
                  2 × 0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4424
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x2000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000200000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002002000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000220200000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000
                ]
              freelyPackedNat%[
                  0x200000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000
                ]))))⟩]

/-- Chunk 28 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk28 : List ShiftMaskRow :=
  [⟨13,
      (packedWordAppend 17716
        (packedWordAppend 8856
          (packedWordAppend 4428
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000020020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000200020000000000000000000000000000000000000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x200,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000022000000000000002000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000002000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000020000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4428
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000200000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000020000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8856
          (packedWordAppend 4428
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x20000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000002000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000002000000000000000000000000000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000200,
                  0x0000000002000000000000000000000000000000000000002000000000000000,
                  0x0020000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000020
                ]))
          (packedWordAppend 4428
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020002000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000020000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x200000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000020000020000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000020000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000020000000
                ]))))⟩,
   ⟨14,
    (packedWordAppend 17776 candidate27AlternateSparse815Via17794MasksChunk22
      candidate27AlternateSparse815Via17794MasksChunk23)⟩]

/-- Chunk 29 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk29 : List ShiftMaskRow :=
  [⟨15,
      (packedWordAppend 17704
        (packedWordAppend 8852
          (packedWordAppend 4424
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x200000000000000000000000000000000000002000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000020000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000002020,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000000000000000000000000000000000000000000000000200000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4424
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000002000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8852
          (packedWordAppend 4424
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x2000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4424
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0200000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000000000000000000000000000020,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000
                ]))))⟩]

/-- Chunk 30 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk30 : List ShiftMaskRow :=
  [⟨16,
      (packedWordAppend 17180
        (packedWordAppend 8588
          (packedWordAppend 4296
            (packedWordAppend 2148
              freelyPackedNat%[
                  0x2000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2148
              freelyPackedNat%[
                  0x2000000200000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4292
            (packedWordAppend 2148
              freelyPackedNat%[
                  0x20200000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2144
              freelyPackedNat%[
                  0x2000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8588
          (packedWordAppend 4296
            (packedWordAppend 2148
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000,
                  0x0000000000000000000000000000000000000000002000000200000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2148
              freelyPackedNat%[
                  0x200000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000
                ]))
          (packedWordAppend 4292
            (packedWordAppend 2148
              freelyPackedNat%[
                  0x2000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2144
              freelyPackedNat%[
                  0x20000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 31 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk31 : List ShiftMaskRow :=
  [⟨17,
      (packedWordAppend 17436
        (packedWordAppend 8716
          (packedWordAppend 4360
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x200000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000020000000000000000000000000000000000200,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4356
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0002000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2176
              freelyPackedNat%[
                  0x200000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000220000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000002000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)))
        (packedWordAppend 8716
          (packedWordAppend 4360
            (packedWordAppend 2180 0x2000000000000000000000000000000000000000000
              freelyPackedNat%[
                  0x20000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4356
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x200000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2176
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩,
    ⟨18,
      (packedWordAppend 17224
        (packedWordAppend 8612
          (packedWordAppend 4304
            (packedWordAppend 2152
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2152 0x200000000000000000000000 0x2000000000000000))
          (packedWordAppend 4304
            (packedWordAppend 2152
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000
                ])
            (packedWordAppend 2152 0x0
              freelyPackedNat%[
                  0x2000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8612
          (packedWordAppend 4304
            (packedWordAppend 2152
              freelyPackedNat%[
                  0x2000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000002,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2152
              freelyPackedNat%[
                  0x20000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000002000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4304 (packedWordAppend 2152 0x0 0x0)
            (packedWordAppend 2152 0x2
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 32 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk32 : List ShiftMaskRow :=
  [⟨19,
      (packedWordAppend 16032
        (packedWordAppend 8016
          (packedWordAppend 4008
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000,
                15 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x2000000000000000000000000000000,
                10 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000200000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 4008
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000,
                5 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x2000000000000000000,
                13 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]))
        (packedWordAppend 8016
          (packedWordAppend 4008
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000,
                3 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x20000000,
                12 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 4008 0x0
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000020000000,
                0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000002000000000000000000000000000000000000000000000000000,
                5 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])))⟩,
    ⟨20,
      (packedWordAppend 14192
        (packedWordAppend 7096
          (packedWordAppend 3548
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000200000000000,
                0x0000000000000000000000000000000000000000002000000000000000000000,
                9 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000002000000000000000000000000000000000000000000000000000000000,
                4 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3548 0x20000000000000000000000000000000000
            freelyPackedNat%[
                0x200000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000020000000000000000000000000000000000000000000000000,
                4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000002000000000000000000000000,
                5 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]))
        (packedWordAppend 7096
          (packedWordAppend 3548
            freelyPackedNat%[
                0x20000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000200000000,
                12 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x200000,
                10 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000020000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3548
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000,
                9 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000020000000,
                0x0000000000000000000000000000000020000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)))⟩,
   ⟨21,
    (packedWordAppend 17748 candidate27AlternateSparse815Via17794MasksChunk24
      candidate27AlternateSparse815Via17794MasksChunk25)⟩,
    ⟨22,
      (packedWordAppend 16904
        (packedWordAppend 8452
          (packedWordAppend 4224
            (packedWordAppend 2112
              freelyPackedNat%[
                  0x20000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2112 0x0
              freelyPackedNat%[
                  0x20000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4224
            (packedWordAppend 2112
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2112 0x0
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8452
          (packedWordAppend 4224
            (packedWordAppend 2112
              freelyPackedNat%[
                  0x2000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2112 0x0 0x0))
          (packedWordAppend 4224
            (packedWordAppend 2112
              freelyPackedNat%[
                  0x2,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2112
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 33 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk33 : List ShiftMaskRow :=
  [⟨23,
      (packedWordAppend 16872
        (packedWordAppend 8436
          (packedWordAppend 4216
            (packedWordAppend 2108
              freelyPackedNat%[
                  0x2000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2108
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0))
          (packedWordAppend 4216 (packedWordAppend 2108 0x0 0x0)
            (packedWordAppend 2108
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8436
          (packedWordAppend 4216
            (packedWordAppend 2108
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2108 0x0 0x0))
          (packedWordAppend 4216 (packedWordAppend 2108 0x0 0x0)
            (packedWordAppend 2108 0x0 0x0))))⟩,
    ⟨24,
      freelyPackedNat%[
          0x20000000,
          37 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨25,
      freelyPackedNat%[
          0x2000000000000000000000000000000,
          46 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨26,
      (packedWordAppend 15604
        (packedWordAppend 7804
          (packedWordAppend 3900
            freelyPackedNat%[
                0x2000000000000000,
                15 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000,
                10 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3900 0x0 0x0))
        (packedWordAppend 7800 (packedWordAppend 3900 0x0 0x0)
          (packedWordAppend 3900
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)))⟩,
    ⟨27,
      (packedWordAppend 16456
        (packedWordAppend 8228
          (packedWordAppend 4112
            (packedWordAppend 2056
              freelyPackedNat%[
                  0x200,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2056 0x0 0x0))
          (packedWordAppend 4112
            (packedWordAppend 2056 0x0
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2056 0x0 0x0)))
        (packedWordAppend 8228
          (packedWordAppend 4112
            (packedWordAppend 2056
              freelyPackedNat%[
                  0x2000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2056 0x20000000000000000000 0x0))
          (packedWordAppend 4112
            (packedWordAppend 2056 0x0
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2056 0x0
              freelyPackedNat%[
                  0x20000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 34 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk34 : List ShiftMaskRow :=
  [⟨28,
      (packedWordAppend 17792
        (packedWordAppend 8896
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000000000000000000000002000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000020000002000000000000000000002000000000000000000,
                  0x0020000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000
                ]
              freelyPackedNat%[
                  0x200000020000000000000000000020000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000020000000000000000000000000002000000200000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000002000000000000000000002000000000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000002000000000000000,
                  0x0000000000002000000000000000000000000000000000020000000000000000,
                  0x0000000000020000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000200000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000200000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000020000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000200000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000200000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000200000000000000000000200000020000000000000000000000,
                  0x0000020000000000000000000020000000000000000000000000000000000000
                ])))
        (packedWordAppend 8896
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000200000020,
                  0x0000020000000000000000000000000000000000200000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000020000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000002000000,
                  0x0000000000000020000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000020000000000000000000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000,
                  0x0000000000200000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000020000000000000000000020000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000002000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000020,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000
                ]))
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  0x0000200000000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000200000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000,
                  0x0000000020000000000000000000000000002000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000200000
                ]))))⟩]

/-- Chunk 35 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk35 : List ShiftMaskRow :=
  [⟨31,
      (packedWordAppend 17780
        (packedWordAppend 8888
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000020200000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000002000000000000000000000000000000200000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000020000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8888
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000020000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000002000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000200000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 36 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk36 : List ShiftMaskRow :=
  [⟨32,
      (packedWordAppend 16560
        (packedWordAppend 8280
          (packedWordAppend 4140
            (packedWordAppend 2072
              freelyPackedNat%[
                  0x200000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2068 0x0 0x0))
          (packedWordAppend 4140 (packedWordAppend 2068 0x0 0x0)
            (packedWordAppend 2068 0x0 0x0)))
        (packedWordAppend 8280
          (packedWordAppend 4140 (packedWordAppend 2068 0x0 0x0)
            (packedWordAppend 2068 0x0 0x0))
          (packedWordAppend 4140 (packedWordAppend 2068 0x0 0x0)
            (packedWordAppend 2068 0x0
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩,
    ⟨34,
      (packedWordAppend 13528
        (packedWordAppend 6764
          (packedWordAppend 3384
            freelyPackedNat%[
                0x20000000000000,
                13 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 3380 0x0 0x0))
        (packedWordAppend 6764 (packedWordAppend 3380 0x0 0x0)
          (packedWordAppend 3380 0x0 0x0)))⟩]

/-- Chunk 37 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk37 : List ShiftMaskRow :=
  [⟨35,
      (packedWordAppend 17456
        (packedWordAppend 8728
          (packedWordAppend 4364
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000
                ])
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4364
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000002,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000020000000000
                ])
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x2000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8728
          (packedWordAppend 4364
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x20000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000
                ])
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000002000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000
                ]))
          (packedWordAppend 4364
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x2000000000000000000002000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002
                ]
              freelyPackedNat%[
                  0x20000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000200,
                  0x0000000000020000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000020000002000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 38 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk38 : List ShiftMaskRow :=
  [⟨42,
      (packedWordAppend 17664
        (packedWordAppend 8832
          (packedWordAppend 4416
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x20000000000000200000020000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000200000000,
                  0x0000000000000000000000000020000002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000200000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x20000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000
                ]))
          (packedWordAppend 4416
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x2000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8832
          (packedWordAppend 4416
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x2000000200000020000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000002000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4416
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000020000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x20000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000020000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000002000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000020000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 39 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk39 : List ShiftMaskRow :=
  [⟨49,
      (packedWordAppend 17720
        (packedWordAppend 8860
          (packedWordAppend 4432
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000200000000000000000000000000020000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4428
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x20000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000000000000000000200000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000020000002000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8860
          (packedWordAppend 4428
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000,
                  0x0000020000002000000000000000000002000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000200
                ]))
          (packedWordAppend 4428
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 40 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk40 : List ShiftMaskRow :=
  [⟨56,
      (packedWordAppend 17300
        (packedWordAppend 8652
          (packedWordAppend 4324
            (packedWordAppend 2164
              freelyPackedNat%[
                  0x20000000000000000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2160
              freelyPackedNat%[
                  0x2000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4324
            (packedWordAppend 2164
              freelyPackedNat%[
                  0x200000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000002000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2160
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)))
        (packedWordAppend 8648
          (packedWordAppend 4324
            (packedWordAppend 2164
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2160
              freelyPackedNat%[
                  0x20000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4324
            (packedWordAppend 2160
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2160
              freelyPackedNat%[
                  0x2000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 41 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk41 : List ShiftMaskRow :=
  [⟨62,
      (packedWordAppend 17592
        (packedWordAppend 8796
          (packedWordAppend 4400
            (packedWordAppend 2200
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000002000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000002,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2200
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000002000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4396
            (packedWordAppend 2200
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000000000000000000002000000000000000000000000000000200000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2196
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000200000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8796
          (packedWordAppend 4396
            (packedWordAppend 2200
              freelyPackedNat%[
                  0x20000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2196
              freelyPackedNat%[
                  0x2000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000200000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4396
            (packedWordAppend 2200
              freelyPackedNat%[
                  0x2000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2196
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000020
                ]
              freelyPackedNat%[
                  0x200000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000
                ]))))⟩]

/-- Chunk 42 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk42 : List ShiftMaskRow :=
  [⟨63,
      (packedWordAppend 17428
        (packedWordAppend 8712
          (packedWordAppend 4356
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x200000000000000000000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2176
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0))
          (packedWordAppend 4356
            (packedWordAppend 2176
              freelyPackedNat%[
                  0x20000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2176
              freelyPackedNat%[
                  0x20000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)))
        (packedWordAppend 8712
          (packedWordAppend 4356
            (packedWordAppend 2180 0x0
              freelyPackedNat%[
                  0x2000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2176
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000002000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4356
            (packedWordAppend 2176
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000
                ])
            (packedWordAppend 2176
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000200000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩,
    ⟨70,
      (packedWordAppend 13044
        (packedWordAppend 6524
          (packedWordAppend 3260
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000200000000000000000000,
                11 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x20,
                12 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3260 0x0
            freelyPackedNat%[
                0x2000000000000000000000000000000000000,
                11 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000020000000000000
              ]))
        (packedWordAppend 6520
          (packedWordAppend 3260
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000000000000000000000,
                3 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3260 0x2000000000000000000000000000000
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000200000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000200000000000000000000000000000000000,
                5 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])))⟩,
    ⟨77,
      (packedWordAppend 17608
        (packedWordAppend 8804
          (packedWordAppend 4404
            (packedWordAppend 2200
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000
                ])
            (packedWordAppend 2200 0x0
              freelyPackedNat%[
                  0x20000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4400
            (packedWordAppend 2200
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2200
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x200000000000000000000)))
        (packedWordAppend 8804
          (packedWordAppend 4400
            (packedWordAppend 2200
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2200 0x0 0x0))
          (packedWordAppend 4400
            (packedWordAppend 2200
              freelyPackedNat%[
                  0x2000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2200 0x0 0x0))))⟩]

/-- Chunk 43 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk43 : List ShiftMaskRow :=
  [⟨84,
      (packedWordAppend 13900
        (packedWordAppend 6948
          (packedWordAppend 3476
            freelyPackedNat%[
                0x2000000200000000000000000000000000000,
                5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000020000000000000000000000000000,
                7 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x200000000000000000000000000000000000000,
                5 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3472
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000000000000000000,
                7 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0))
        (packedWordAppend 6948
          (packedWordAppend 3476 0x0 0x20000000000000000000000000000000000000000000000)
          (packedWordAppend 3472 0x0 0x0)))⟩,
    ⟨91,
      (packedWordAppend 9404
        (packedWordAppend 4704
          (packedWordAppend 2352
            freelyPackedNat%[
                0x200000000000,
                4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000020000000000000000000000000000000000000,
                3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000020000000000000
              ]
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000000,
                4 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 2352 0x0 0x0))
        (packedWordAppend 4700 (packedWordAppend 2352 0x0 0x0)
          (packedWordAppend 2348 0x0 0x0)))⟩,
    ⟨93,
      (packedWordAppend 17656
        (packedWordAppend 8828
          (packedWordAppend 4412
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2204
              freelyPackedNat%[
                  0x2000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4412
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2204
              freelyPackedNat%[
                  0x20000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000
                ])))
        (packedWordAppend 8828
          (packedWordAppend 4412
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x20000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000
                ])
            (packedWordAppend 2204
              freelyPackedNat%[
                  0x200000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4412
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2204
              freelyPackedNat%[
                  0x2000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 44 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk44 : List ShiftMaskRow :=
  [⟨98,
      (packedWordAppend 17344
        (packedWordAppend 8672
          (packedWordAppend 4336
            (packedWordAppend 2168
              freelyPackedNat%[
                  0x200000000000000000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2168 0x0 0x0))
          (packedWordAppend 4336 (packedWordAppend 2168 0x0 0x0)
            (packedWordAppend 2168 0x0
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8672
          (packedWordAppend 4336 (packedWordAppend 2168 0x0 0x0)
            (packedWordAppend 2168 0x0 0x0))
          (packedWordAppend 4336
            (packedWordAppend 2168 0x0
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2168 0x0 0x0))))⟩,
    ⟨105,
      freelyPackedNat%[
          0x2000000000000000000000,
          19 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨124,
      (packedWordAppend 16912
        (packedWordAppend 8456
          (packedWordAppend 4228
            (packedWordAppend 2112
              freelyPackedNat%[
                  0x20000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x20000000000000000000000000000000000000000000000000000000000000000)
            (packedWordAppend 2112 0x0
              freelyPackedNat%[
                  0x20000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4228
            (packedWordAppend 2112
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2112
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000002000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000002000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8456
          (packedWordAppend 4228
            (packedWordAppend 2112 0x0
              freelyPackedNat%[
                  0x2,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2112 0x0
              freelyPackedNat%[
                  0x2000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4228
            (packedWordAppend 2112
              freelyPackedNat%[
                  0x2000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2112
              freelyPackedNat%[
                  0x2000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0))))⟩,
    ⟨155,
      (packedWordAppend 16972
        (packedWordAppend 8488
          (packedWordAppend 4244
            (packedWordAppend 2120
              freelyPackedNat%[
                  0x2000000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2120
              freelyPackedNat%[
                  0x200000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4244
            (packedWordAppend 2120 0x0
              freelyPackedNat%[
                  0x2000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000
                ])
            (packedWordAppend 2120
              freelyPackedNat%[
                  0x20000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8484
          (packedWordAppend 4244
            (packedWordAppend 2120
              freelyPackedNat%[
                  0x2000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2120
              freelyPackedNat%[
                  0x20,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x20000000000))
          (packedWordAppend 4240
            (packedWordAppend 2120 0x0
              0x2000000000000000000000000000000000000000000000000)
            (packedWordAppend 2120 0x0 0x0))))⟩]

/-- Chunk 45 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk45 : List ShiftMaskRow :=
  [⟨186,
      (packedWordAppend 17284
        (packedWordAppend 8640
          (packedWordAppend 4320
            (packedWordAppend 2160
              freelyPackedNat%[
                  0x20000000000000000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2160
              freelyPackedNat%[
                  0x200000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4320
            (packedWordAppend 2160
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2160 0x0
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8640
          (packedWordAppend 4320
            (packedWordAppend 2160
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2160
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0))
          (packedWordAppend 4320
            (packedWordAppend 2160 0x0
              freelyPackedNat%[
                  0x200000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2160
              freelyPackedNat%[
                  0x20000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0))))⟩,
    ⟨217,
      (packedWordAppend 17468
        (packedWordAppend 8736
          (packedWordAppend 4368
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2184 0x0
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4368
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x200000000000000000000)
            (packedWordAppend 2184 0x0
              freelyPackedNat%[
                  0x20000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8732
          (packedWordAppend 4368
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4364
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x200000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩,
    ⟨248,
      (packedWordAppend 8232
        (packedWordAppend 4116
          (packedWordAppend 2056
            freelyPackedNat%[
                0x200,
                8 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 2056 0x0 0x0))
        (packedWordAppend 4116 (packedWordAppend 2056 0x0 0x0)
          (packedWordAppend 2056 0x0
            freelyPackedNat%[
                0x2000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000020000000000000000000000000000000000000000000000,
                4 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])))⟩]

/-- Chunk 46 of the table `candidate27AlternateSparse815Via17794Masks`. -/
private def candidate27AlternateSparse815Via17794MasksChunk46 : List ShiftMaskRow :=
  [⟨279,
      freelyPackedNat%[
          0x2000000000000000000000000000000000000000000000000000000,
          19 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x2000000000000000000000000000000000000000000000000000000000000000,
          26 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000020000000000000000000000000000000000000000000000000000000,
          15 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨310,
      (packedWordAppend 10712
        (packedWordAppend 5356
          (packedWordAppend 2676
            freelyPackedNat%[
                0x200000000000000000000000000000,
                10 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 2676 0x0 0x0))
        (packedWordAppend 5356 (packedWordAppend 2676 0x0 0x0)
          (packedWordAppend 2676 0x0 0x0)))⟩,
    ⟨434,
      (packedWordAppend 15300
        (packedWordAppend 7648
          (packedWordAppend 3824
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000000000000000000,
                14 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x20000000000000000000000000000000000,
                9 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3824
            freelyPackedNat%[
                0x20000000000000000000,
                9 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000200000000,
                4 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0))
        (packedWordAppend 7648
          (packedWordAppend 3824
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000002000000000000000000,
                3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000002000000000000000000000000000000000000000000000000000000000,
                6 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 3824
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000,
                6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000020000000000000000000000000000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000,
                6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000002000000000000000000000000000000000000000000000000000000
              ])))⟩,
    ⟨651,
      (packedWordAppend 14864
        (packedWordAppend 7432
          (packedWordAppend 3716
            freelyPackedNat%[
                0x2000000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000200000000,
                11 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 3716 0x0 0x0))
        (packedWordAppend 7432
          (packedWordAppend 3716 0x0
            freelyPackedNat%[
                0x2000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3716 0x0 0x0)))⟩,
    ⟨868,
      (packedWordAppend 13128
        (packedWordAppend 6564
          (packedWordAppend 3284
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000000000000,
                12 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 3280
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000000000000000000000,
                7 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0))
        (packedWordAppend 6564 (packedWordAppend 3280 0x0 0x0)
          (packedWordAppend 3280
            freelyPackedNat%[
                0x200000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)))⟩,
    ⟨1085,
      (packedWordAppend 11828
        (packedWordAppend 5912
          (packedWordAppend 2956
            freelyPackedNat%[
                0x200000000000000000000000000000000000,
                11 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 2956 0x0 0x0))
        (packedWordAppend 5912 (packedWordAppend 2956 0x0 0x0)
          (packedWordAppend 2956 0x0 0x0)))⟩,
    ⟨1302,
      (packedWordAppend 10524
        (packedWordAppend 5264
          (packedWordAppend 2632
            freelyPackedNat%[
                0x200000000000000000,
                10 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000000000000000000000,
                6 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 2632 0x0 0x0))
        (packedWordAppend 5260 (packedWordAppend 2632 0x0 0x0)
          (packedWordAppend 2628 0x0 0x0)))⟩]

private def candidate27AlternateSparse815Via17794Masks : List ShiftMaskRow :=
  candidate27AlternateSparse815Via17794MasksChunk26 ++
    candidate27AlternateSparse815Via17794MasksChunk27 ++
    candidate27AlternateSparse815Via17794MasksChunk28 ++
    candidate27AlternateSparse815Via17794MasksChunk29 ++
    candidate27AlternateSparse815Via17794MasksChunk30 ++
    candidate27AlternateSparse815Via17794MasksChunk31 ++
    candidate27AlternateSparse815Via17794MasksChunk32 ++
    candidate27AlternateSparse815Via17794MasksChunk33 ++
    candidate27AlternateSparse815Via17794MasksChunk34 ++
    candidate27AlternateSparse815Via17794MasksChunk35 ++
    candidate27AlternateSparse815Via17794MasksChunk36 ++
    candidate27AlternateSparse815Via17794MasksChunk37 ++
    candidate27AlternateSparse815Via17794MasksChunk38 ++
    candidate27AlternateSparse815Via17794MasksChunk39 ++
    candidate27AlternateSparse815Via17794MasksChunk40 ++
    candidate27AlternateSparse815Via17794MasksChunk41 ++
    candidate27AlternateSparse815Via17794MasksChunk42 ++
    candidate27AlternateSparse815Via17794MasksChunk43 ++
    candidate27AlternateSparse815Via17794MasksChunk44 ++
    candidate27AlternateSparse815Via17794MasksChunk45 ++
    candidate27AlternateSparse815Via17794MasksChunk46
private def candidate27AlternateSparse815Via17794Rows (r : Fin 35588) : Fin 1 × ℕ :=
  (0, ShiftMaskRow.select candidate27AlternateSparse815Via17794Masks r.val)
private def candidate27AlternateSparse815Via17794Tail :=
  periodicSquarefreeChoiceTail (P := 35588) (by decide)
    (fun _ : Fin 1 ↦ candidate27AlternateSparse815Via17794Option0)
    candidate27AlternateSparse815Via17794Rows
    (by
      intro r hs
      have h2 : r.val % 4 ≠ 0 :=
        prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      have hr : candidate27RadicalWord35588D17794D4Required.testBit r.val = true :=
        by
        rw [candidate27RadicalWord35588D17794D4Guard r]
        simp only [decide_eq_true h2]
      have hg :=
        detSeventyFourRadicalShiftMasks (by decide)
          candidate27RadicalWord35588D17794D4Criterion 923 29817 (by decide)
          candidate27RadicalWord35588D17794D4Values
          candidate27AlternateSparse815Via17794Masks (by decide +kernel)
          (by decide +kernel) (by decide +kernel) r hr
      simpa only [candidate27AlternateSparse815Via17794Rows,
        candidate27AlternateSparse815Via17794Option0, candidate27OrdinaryOption,
        DetSeventyFourLocalCriterion.radical, Bool.true_and, Nat.cast_one, mul_one,
        one_mul] using hg)
private def candidate27AlternateSparse815Via17794B (v : Fin 3) : BitPlane.InitialBatch :=
  (#[candidate27AlternateSparse815Via17794B0, candidate27AlternateSparse815Via17794B1,
          candidate27AlternateSparse815Via17794B2] :
        Array BitPlane.InitialBatch).getD
    v.val candidate27AlternateSparse815Via17794B0
private theorem candidate27AlternateSparse815Via17794Checked (v : Fin 3) :
    (candidate27AlternateSparse815Via17794B v).check
        candidate27AlternateSparse815Via17794C candidate27AlternateSparse815Via17794Step =
      true :=
  by
  fin_cases v
  · exact candidate27AlternateSparse815Via17794Check0
  · exact candidate27AlternateSparse815Via17794Check1
  · exact candidate27AlternateSparse815Via17794Check2

/-- Chunk 0 of the table `candidate27AlternateSparse815Via17794HeadPacked`. -/
private def candidate27AlternateSparse815Via17794HeadPackedChunk0 : List ℕ :=
  [freelyPackedNat%[0x4c00000000,
      0x48000441003c000380d0300002c0a0240002007018000140400c000080100000],
    freelyPackedNat%[0x6400000000,
      0x60000000005c0000000058000000000000000000540000000000000000005000],
    freelyPackedNat%[0x8000000000,
      0x7c0000000000000000007800000000740000000070000000006c000000006800],
    freelyPackedNat%[0x9c00000000,
      0x9800000000940000000090000000008c00000000880000000084000000000000],
    freelyPackedNat%[0xac00000000,
      0x0000000000a80000000000000000000000000000a400000000a0000000000000],
    freelyPackedNat%[0xc000000000,
      0x0000000000bc000000000000000000b8000000000000000000b400000000b000],
    97699575294072751630176042521314635688650821458016646251556445274257164911616,
    106745832265746306920429131755329153342405973100969687965931099679206638935040,
    freelyPackedNat%[0x10800000001,
      0x04000000010000000000fc00000000f800000000f4000000000000000000f000],
    freelyPackedNat%[0x11400000001,
      0x1000000000000000000000000000010c00000000000000000000000000000000],
    135693854575101683849239126554346003494714948779354005328213153808116571248640,
    freelyPackedNat%[0x13c00000000,
      0x0000000000000000000138000000000000000001340000000130000000000000],
    freelyPackedNat%[0x14c00000001,
      0x4800000000000000000144000000000000000000000000000000000000014000],
    159214122701452927603897049312613355734185852630097329909304421738886572625920,
    168260379673126482894150274735196446429437404697422655000406853402781479429120,
    freelyPackedNat%[0x18000000000,
      0x000000000000000000017c000000017800000000000000000000000000000000],
    133390687833007877677642846113253138990080,
    167841464846763016299806856620849751633271002262561143817054030848,
    freelyPackedNat%[0x1ac00000000,
      0x000000000000000000000000000001a800000001a400000001a0000000019c00],
    freelyPackedNat%[0x1c000000000,
      0x000000000000000000000000000001bc00000001b800000001b400000001b000],
    freelyPackedNat%[0x1d400000001,
      0xd000000001cc0000000000000000000000000001c8000000000000000001c400],
    freelyPackedNat%[0x1e000000000,
      0x0000000001dc000000000000000000000000000000000000000000000001d800],
    226156424291837236751770093723375011306439403853360164852976001999952632872960,
    191561942608408970737189215133228042394781116786540544,
    197548253314743485647755833638739689732036089643926528,
    220497610681041609648765870462684967667686605995049446376323678208,
    freelyPackedNat%[0x22800000000,
      0x0000000002240000000000000000000000000000000000000220000000021c00],
    freelyPackedNat%[0x23800000002,
      0x3400000000000000000000000000000000000000000000000230000000022c00],
    235307151696932464028160593105701122212531228785601920458851090432,
    215507185434265620706642550693012228946385189057069056,
    freelyPackedNat%[0x25400000002,
      0x5000000000000000000000000000024c00000000000000000248000000024400],
    273196960544292898577487792754873032591308870070681396786488044309904908877824,
    278624714727292095237967682677155278271930900601697607219944983781726715273216,
    freelyPackedNat%[0x27c00000000,
      0x0000000002780000000274000000000000000002700000000000000000026c00],
    289480223093290488558927462521719769633174961664101410098643960019782824099840,
    freelyPackedNat%[0x28c00000002,
      0x8800000002840000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0x29800000000,
      0x0000000000000000000294000000029000000000000000000000000000000000],
    freelyPackedNat%[0x2a400000002,
      0xa000000000000000000000000000029c00000000000000000000000000000000],
    311191239825287275200847022210848752355663083789120703602760248451258449395712,
    238197656844656924424362421108821538812928,
    266390826439819256622602066260994407780787828367212544,
    freelyPackedNat%[0x2d800000002,
      0xd400000002d000000000000000000000000000000000000002cc000000000000],
    301127333989780705714359360407995142411840663410945114992795451392,
    207165582859042816,
    306063847661744323840824519764618715421251833905055354091317755904,
    312645865891312001190326618313074064527237120406734339560488042496,
    287342913912614136670517664576768990128591456322977792,
    freelyPackedNat%[0x30800000000,
      0x0000000000000000000000000000000000000000000000000000000000030400],
    0, 324164397792277590304529195745173715497354320815507459585953958912,
    296322379972115228471633507202891814801279634953469952,
    272225893536750770770699909999496030846976, 248825947896361435254723969024,
    305301846031876296001077198116928632833673270201942016,
    freelyPackedNat%[0x33800000000,
      0x0000000000000000000000000000000000000000000000000334000000000000],
    freelyPackedNat%[0x34000000000,
      0x000000000000000000000000000000000000000000000000033c000000000000],
    freelyPackedNat%[0x34400000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    315777889768264208118760959696010974595378389402517504,
    289920576616639570870795404222646766796800,
    392607552570275225108045694305860588963424601721029734073075888056297416818688,
    396226055358941356215031964326603934685408228777738805072519165723257432178688,
    freelyPackedNat%[0x37400000000,
      0x0000000000000000000000000000000000000000000000000000000000037000],
    freelyPackedNat%[0x38000000003,
      0x7c00000000000000000000000000000000000000000000000000000000037800],
    408890815119643053614882312171414042672935037214164357334102148997196676071424,
    freelyPackedNat%[0x38c00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0x39800000003,
      0x9400000000000000000000000000039000000000000000000000000000000000],
    285964149074922843501697695744, 287202089114208223776596819968,
    421555574879604273963938117297254414528311037923347678456150266778808737595392,
    freelyPackedNat%[0x3b000000003,
      0xac000000000000000000000000000000000000000000000003a8000000000000],
    432411083245994297369540344179851788555003748405937372470870474125305484148736,
    436029586034268798391884849601982793452670963744137237314797375421779640582144,
    399857607429053068243657840754767352179237447895579900745340682240, 0,
    401503111986374274285812480543993523215787551214593486657060601856,
    freelyPackedNat%[0x3d800000000,
      0x000000000000000000000000000000000000000000000000000000000003d400],
    448694345794600257266337936563351769762034486000954554916929733566369607188480,
    409730634772980304496587326456780275740701230542761385973803646976,
    375640996833337991648383890444069926844046405926119424, 0,
    344365755324301685914835018550224009297920, 285978576338026496,
    freelyPackedNat%[0x40000000000,
      0x000000000000000000000000000000000000000000000000000000000003fc00],
    466786859737930912801270533316273128883304898878088264224412481971757525237760,
    321864410214490479549644537856,
    393599928953216742627803913178197229472026873785483264,
    360699308936521587441548424270247672938496,
    483070122286928502782710203083119865575360717277298520152562019436135754760192,
    301741175033823232,
    freelyPackedNat%[0x43800000000,
      0x0000000000000000000000000000043400000000000000000000000000000000],
    492116379258593830550176686286923608376397434828972397167694732033630801247232,
    freelyPackedNat%[0x44400000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0x45400000000,
      0x000000000450000000044c000000000000000000000000000000000000044800],
    378393992016083571371272563464126251139072, 314126074009092096,
    freelyPackedNat%[0x46800000000,
      0x0000000000000000000000000000046400000000000000000460000000000000],
    freelyPackedNat%[0x46c00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    515636647385391006039868765132785350906939188007595733724049490466429160390656, 0,
    519255150173589813852576563919550352057059824288936752985952871800513706852352, 0,
    477196321623149752224941062941631646802758072387537318990114193408,
    freelyPackedNat%[0x49400000004,
      0x9000000000000000000000000000000000000000000000000000000000048c00],
    freelyPackedNat%[0x4a400000000,
      0x0000000004a000000000000000000000000000049c0000000498000000000000],
    539156915511253534941002398946703070941788366099388876308724375536845509885952]

/-- Chunk 1 of the table `candidate27AlternateSparse815Via17794HeadPacked`. -/
private def candidate27AlternateSparse815Via17794HeadPackedChunk1 : List ℕ :=
  [freelyPackedNat%[0x4b000000000,
      0x0000000004ac0000000000000000000000000000000000000000000000000000],
    450469880664680221060412553879143617450430152126234624,
    453463036018344971336134194080410321600463077973688320,
    415144487643921259197259776670326551740416, 344525371493842944,
    freelyPackedNat%[0x4cc00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    559058680848917256029428661995071305523297020760392035239883664144144015556608,
    freelyPackedNat%[0x4e000000004,
      0xdc00000004d80000000000000000000000000000000000000000000000000000],
    469925390461255234230925021328518922016594499939074048,
    freelyPackedNat%[0x4f000000000,
      0x000000000000000000000000000004ec00000000000000000000000000000000],
    392426992453465547143022379008, 358036170375954432,
    freelyPackedNat%[0x50400000000,
      0x000000000000000000000000000000000000000500000000000000000004fc00],
    584388200369580173778334814965721784946971953859404721636637856829706579476480,
    534788981129391963700364984331138914119389156331278247158114942976,
    490877477934050114278840619644293504731441497525714944, 336896,
    598862211524244698206281188091807773428630701943018312354533867781642428350464,
    413471973121691936485286424576, 343040, 0,
    freelyPackedNat%[0x54400000000,
      0x0000000005400000000000000000000000000000000000000000000000000000],
    611526971284576157080734264577133013350082106515414228833385365541791215910912, 0,
    419661673317743913190803111936,
    615145474073242288187720857858654510470496793536215496459618415042038501212160,
    freelyPackedNat%[0x55800000000,
      0x0000000000000000000000000000000000000000000000000000000000055400],
    620573228256241484848200747780936756151118824067417397898967989292409429164032,
    624191731045473669522905835940959562670333239661932726662978990265648635969536,
    629619485228477802697058207297244386146730473483000547019864461431133316317184,
    476395313689313848848724843343542984114176, 434516953789168476489592602624,
    396316767208603648, 528291919849276139648922363851620255681069248174620672,
    640474993593905205936627010829304990313399602681824369843249761543769498320896,
    584154117849028144965014059807859429268871232299920851488756203520,
    532781652879156673413644083657724677117452272946642944,
    485923219963100125825698939412565005959168, 443182534064166138413886472192,
    445658414143141097030241222656, 369664,
    656758256142902795918066680596151727355265694275878208455519791954395765145600,
    660376758932167890683918192877017633258131256880045057642622156865388461162496,
    498173385172253910510380425280108661571584,
    499534514639937664364233923709835734417408, 456799874496719652603494924288,
    416582965531770880,
    freelyPackedNat%[0x5d400000000,
      0x0000000000000000000000000000000000000005d0000000000000000005cc00],
    0, 617064208995452265808113443459006439368525949612592448755728766976, 0, 0,
    freelyPackedNat%[0x5e000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    424464264879669248,
    freelyPackedNat%[0x5ec00000000,
      0x000000000000000000000000000000000000000000000000000000000005e800],
    0, 689324781241523267612728078425864089728369670654534922426336690145180321316864,
    391168, 521312586122877726025889898585468899950592, 0,
    633519254568664326229663135284579944418353308269360592953442041856,
    freelyPackedNat%[0x60800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 638455768240627944356128569589355989546042957169721291356451635200,
    583665293884469389413823574793574787167768284124676096, 0, 0, 440226863575465984,
    freelyPackedNat%[0x62800000000,
      0x0000000000000000000000000000062400000000000000000000000000062000],
    0, 0, 0, 488986315517725208585154068480, 490224255557010588860053192704,
    446982263016521728,
    freelyPackedNat%[0x63c00000000,
      0x0000000000000000000000000000000000000000000000000000000000063800],
    450359962737049600,
    659847327485803622904142642205497552498077082119065525202792218624,
    601624226003991524472710454017992472475325319450984448, 0,
    500127775871293631059246599168, 455989462271262720,
    freelyPackedNat%[0x65c00000000,
      0x0000000000000000000000000000000000000000000000000000000000065800],
    freelyPackedNat%[0x66000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 612100269740379436590394466898902789160219043919036416, 0,
    741793071676556876932251622711906909685010839264259863377775147550693486755840, 0,
    420864, 0, 677947877616336889367847303213628408052887176641034903699626917888, 0, 0,
    511269236224862053533338304512,
    619583158123513659531597333242410158220857418539073536,
    freelyPackedNat%[0x67c00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    752648580042555270253211402556471401046254900326663666256474296051435342659584, 0,
    625569468830588628872583751674272962314564307611811840,
    570313246959492864764615842055643522400256, 0, 472877960873902080,
    freelyPackedNat%[0x69c00000000,
      0x0000000000000000000000000000000000000006980000000000000000069400],
    0, 0, 767122591197219794681157775682557389527913648409868736761406494052424483864576,
    579841153233279141741590809571193440436224, 528600396774857377381926043648,
    705921455090797392084481779317103366637593686357287646536681914368, 440320, 441344,
    710857968762761010210946686864775418152541893953706500966599098368,
    648018133979423706708168225347738160651283242095214592,
    freelyPackedNat%[0x6cc00000000,
      0x000000000000000000000000000006c800000000000000000000000000000000],
    0, 490892359383384064,
    freelyPackedNat%[0x6d400000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    792452110717882712430063928653207869370816457555477610145037840554155480973312, 0,
    449536, 598896965780851695695539309079912052162560,
    725667509778651864590341409507791572697386516744408719736736579584,
    497647758824439808,
    freelyPackedNat%[0x6f000000000,
      0x000000000000000000000000000000000000000000000000000000000006ec00],
    805116870478214171304517005138533109292267862128282046836853513805020979527680,
    735540537123246574487046797289490971405123789258419141932935544832,
    670466799128826375531776824378260267833198365955325952, 0, 0,
    612508260457689234234074798906240952958976, 0, 0,
    742122555351863925011891101333365077747213875400744518370222669824,
    677949687511960598472980250270665393885720994979512320,
    freelyPackedNat%[0x71c00000000,
      0x0000000000000000000000000000071800000000000000000000000000000000],
    564500657914133405354000646144, 0, 514536257427079168,
    828637138604544023499929861468422840574963327763490286407368335556628333985792, 0, 0,
    470016, 0, 0,
    freelyPackedNat%[0x73000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 758577600925075985433440793158938582797041234057080317003708760064,
    691418886601602199767144850140080901202985814891429888,
    839492646970542416820889641312987332566410332363472123620237257021004917506048,
    575642118267701827828092764160, 0,
    freelyPackedNat%[0x74c00000000,
      0x0000000000000000000000000000000000000000000000000000000000074800],
    770096132826324427728525577436840036331920385116515376047149023232,
    771741637383645633770680546619397386836903120982148955910497632256, 0, 0,
    704888085691243801061310009558394165512134889207977984, 531424756029718528, 0,
    855775909519540006802329311079834068978073480419499793604116206808482973745152,
    781614664727572870023611006890109171966126262734206125723118206976,
    712370974074378024002512875901901534572773263827533824,
    649258756085150588288118750979813747458048, 0, 591735338778411771401781379072,
    freelyPackedNat%[0x77c00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 719853862457512246943715742245408904173843593732030464, 0,
    596687098935553292501377875968, 543809655004987392, 495616,
    877486926251536793444248870768963051700561602544307399361514503809966685552640,
    799715214858106136487315022722872345421609630697919813587423985664,
    freelyPackedNat%[0x79c00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0,
    freelyPackedNat%[0x7a400000007,
      0xa000000000000000000000000000000000000000000000000000000000000000],
    886533183223202121211715353972766794501598320096310568427097127560584898805760, 0, 0,
    807942737644712166698089868635659097946523310026087712904167030784,
    609066499328407095250369118208, 555068654073413632,
    freelyPackedNat%[0x7b800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    897388691589200514532675874623281216150913560242482378535333279260414138384384,
    817815764988639402951019683731003200976419725219889192084258684928,
    745295682960168604943805487813333958439582112155697152,
    freelyPackedNat%[0x7d000000000,
      0x000000000000000000000000000007cc00000000000000000000000000000000],
    681925863309560680780602713293263495757824, 565201753234997248, 515072, 0,
    830979801447209051288259437191462005640203391944789489540206166016, 0, 0,
    626397659878402419098956857344, 570831252769210368,
    freelyPackedNat%[0x7f000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000]]

/-- Chunk 2 of the table `candidate27AlternateSparse815Via17794HeadPacked`. -/
private def candidate27AlternateSparse815Via17794HeadPackedChunk2 : List ℕ :=
  [920908959715530366728087990147221017145537846793922610876311097812934109167616, 0,
    764751192756317584590932940306453117997241886168315904,
    696898287454081973172991196020261297061888, 0,
    freelyPackedNat%[0x80800000000,
      0x0000000000000000000000000000000000000000000000000804000000000000],
    freelyPackedNat%[0x81000000000,
      0x0000000000000000000000000000000000000000000000000000000000080c00],
    0, 0, 937192222264527956709528433644726570266056058763908233856320690571982604861440,
    0, 0, 0,
    freelyPackedNat%[0x82000000000,
      0x00000000081c0000000000000000000000000000000000000000000000000000],
    942619976447527153370007549836349999868025968918730216633709394814417820975104,
    858953378921669554004893913294936963600988121860728688667973910528,
    948047730630526350030488222468757121388367649269751648943862711838774004809728,
    787199857906434846385075510110248311854763723271962624, 0, 593349250906062848, 540672,
    958903238996524743351447219603196737629929548917041709640258786891152140271616, 0,
    794682746288854476355744405680482594239795384647942144, 0,
    658584100899822306246334087168, 0,
    freelyPackedNat%[0x85400000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 880344938166845232552908512668182520165763688114566457441759789056,
    802165634671988699296947272023989963300433759267979264, 0,
    664773801096249207620829708288, 667249681174819968170628507648, 552960, 0,
    freelyPackedNat%[0x87800000000,
      0x0000000008740000000000000000000000000000000000000000000000000000],
    812641678408376611414631284904900279985327483736031232, 0,
    673439381371246869545123577856,
    986042009911520726653846669214607965313002213168345428148505988817385244590080,
    freelyPackedNat%[0x88c00000000,
      0x0000000000000000000000000000000000000000000000000000000000088800],
    0, 0, 903382001970162241709869592058341261386770397881881310836742422528,
    748621207226064619619424136349890065203200, 682104961646244531469417447424, 0,
    826110877498018212708796444323213544294476558052098048, 0, 0,
    827607455174645057297037017591915018106604232976105472,
    754065725096799635034838130068798356586496, 0, 0,
    freelyPackedNat%[0x8ac00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    688294661842671432843913068544,
    916546038427911765480317834684444231275383877157903983885175226368, 0, 0,
    628252148018184192, 0,
    freelyPackedNat%[0x8bc00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0,
    freelyPackedNat%[0x8,
      0xc40000000000000000000000000000000000000000000000000000000008c000],
    0, 764954760838269665865666117506614939353088,
    freelyPackedNat%[0x8cc00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    635007547459239936, 578560, 0,
    freelyPackedNat%[0x8,
      0xdc00000008d80000000000000000000000000000000000000000000000000000],
    0, 773121537644372188988787108084977376428032, 0,
    936292093115766237986177464875132437335176707545506942245358534656,
    freelyPackedNat%[0x8e800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0x8,
      0xec00000000000000000000000000000000000000000000000000000000000000],
    0, 856042431030555104473607909697243020537030056532246528, 0,
    709339642510522897517198180352, 0, 781288314450474712111908098663339813502976, 0, 0,
    860532164060435638238329629503347441973413081304268800,
    713053462628379038341895553024, 714291402667664418616794677248, 0,
    freelyPackedNat%[0x90800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0x9,
      0x100000000000000000000000000000000000000000000000090c000000000000],
    0, 869511630120196705767773069115556284846179130848313344, 0,
    721719042903376700266190018560, 0, 0,
    freelyPackedNat%[0x92000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    962620166032905534660656971796050045414900481395644220058936279040,
    876994518503330928708975935459063653906817505468350464, 0,
    freelyPackedNat%[0x9,
      0x30000000000000000000000000000000000000092c0000000000000000000000],
    663155045130305536,
    freelyPackedNat%[0x93800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0x9,
      0x3c00000000000000000000000000000000000000000000000000000000000000],
    974138697934153976955741756073951498949779632455079279102376542208, 0, 0, 0,
    887470562239718840826659948339973970591711229936402432, 0,
    freelyPackedNat%[0x9,
      0x4800000000000000000000000000000000000000000000000000000000000000],
    979075211606117595082206663621623550464727840051980018692422369280,
    811233162739517296896685064117335416111104, 0, 0, 672162244385046528,
    741526083531942784664576022528, 0, 0, 0, 818038810077936066165953231805914885914624,
    0, 677791743919259648, 0,
    freelyPackedNat%[0x9,
      0x7000000000000000000000000000000000000000000000000000000000096c00],
    995530257179329655503756355447197055514555198708315817325908459520, 0,
    freelyPackedNat%[0x97c00000000,
      0x0000000000000000000000000000097800000000000000000000000000000000],
    752667543885511207138667528192, 685673043267158016, 0,
    freelyPackedNat%[0x9,
      0x8800000000000000000000000000000000000000000000000000000000000000],
    0, 0, 831650104754773604704487540563241508798464,
    1007048789080578097798841139725098509049434349767750876369348722688,
    690176642894528512, 0, 0, 918898693448882577179711986982704920646392403340558336,
    920395271125509421767952560251406394458520078264565760, 0, 0,
    838455752093192373973755032711876873027584, 0, 0,
    1015276311867184128009615985637885261574348029095918775686091767808,
    926381581832016800120915618373156568072040665619365888, 0, 0, 0, 699183842149904384,
    freelyPackedNat%[0x9,
      0xb800000000000000000000000000000000000000000000000000000000000000],
    0, 0, 637952, 0, 0,
    freelyPackedNat%[0x9c000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 935361047891777867650358292938421132579796827504640000,
    freelyPackedNat%[0x9,
      0xc800000000000000000000000000000000000000000000000000000000000000],
    776188404631933432361750888448, 0, 0,
    1033376861997717394473320646646016117129158123617888154182926467072, 0, 0,
    856150435173081174073850512298328820023296,
    944340513951538935179802512452854725242136063496945664, 0, 647168,
    1041604384784323424684095492558802869654071802946056053499669512192,
    1044895393898965836768406293880000082163980617795327660190550982656, 0,
    865678341446867451050825001306418329944064, 0, 789805745064789813626300006400,
    freelyPackedNat%[0xa0000000000,
      0x000000000000000000000000000000000000000000000000000000000009fc00],
    freelyPackedNat%[0xa,
      0x0400000000000000000000000000000000000000000000000000000000000000],
    0, 962299446071061070238688611775047661920922716329738240,
    876567377188337481881652988744234912710656, 0, 0,
    freelyPackedNat%[0xa1800000000,
      0x00000000000000000000000000000000000000000000000000000000000a1400],
    0, 1064641448586820309274265061114605776723830105064926171586550038528,
    freelyPackedNat%[0xa2000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0,
    freelyPackedNat%[0xa280000000a,
      0x2400000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0xa,
      0x2c00000000000000000000000000000000000000000000000000000000000000],
    0, 975768645160702671532853771193360925507244050452840448,
    1076159980488068751569350734210049627749975822458835842408558624768, 0,
    737464438981918720, 0,
    freelyPackedNat%[0xa,
      0x4400000000000000000a40000000000000000000000000000000000000000000],
    0, 0, 895623189735910035835601966760413932552192,
    896984319203593789689455465190141005398016, 0,
    freelyPackedNat%[0xa5400000000,
      0x00000000000000000000000000000000000000000000000000000000000a5000],
    freelyPackedNat%[0xa,
      0x5800000000000000000000000000000000000000000000000000000000000000],
    1092615026061280811990899537218080736129290860826904151521595752448,
    995224154956851651179981223686480085064903824464936960, 0, 0, 749849337957187584, 0,
    0, 1097551539733244430117364444765752786823484822377597768853522219008, 684032,
    910595613880431328227990449487411733856256, 829419826321204784182413230080,
    freelyPackedNat%[0xa7c00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000]]

/-- Chunk 3 of the table `candidate27AlternateSparse815Via17794HeadPacked`. -/
private def candidate27AlternateSparse815Via17794HeadPackedChunk3 : List ℕ :=
  [freelyPackedNat%[0xa8000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0xa,
      0x8400000000000000000000000000000000000000000000000000000000000000],
    0,
    freelyPackedNat%[0xa,
      0x8800000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0,
    freelyPackedNat%[0xa9000000000,
      0x000000000a8c0000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0xa,
      0x9400000000000000000000000000000000000000000000000000000000000000],
    1115652089863777696581069105773883642378294916899567147350356918272, 0,
    1017672820107178526912147091583768717680603630787362816,
    843037166753343967206303596544, 767863736466669568, 699392,
    931012555895687636035792925933317826543616, 0, 0, 0, 847988926910485488305900093440,
    0, 702464,
    freelyPackedNat%[0xa,
      0xbc00000000000000000000000000000000000000000000000000000000000000],
    774619135907725312, 0, 0, 0, 705536, 0,
    freelyPackedNat%[0xa,
      0xc800000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0xad000000000,
      0x000000000acc0000000000000000000000000000000000000000000000000000],
    1037128329902403299650717275210121351804478722337144832, 0,
    859130387264053910779992211456,
    freelyPackedNat%[0xa,
      0xe000000000000000000000000000000000000000000000000adc000000000000],
    713728,
    freelyPackedNat%[0xa,
      0xe800000000000000000000000000000000000000000000000000000000000000],
    1150207685567523023466323458607588002982932370077872324480677707776,
    1153498694683213039924272188184471105280988873477628856654180122624, 0,
    869033907578336952979185205248, 0,
    freelyPackedNat%[0xb0000000000,
      0x0000000000000000000afc000000000000000000000000000000000000000000],
    freelyPackedNat%[0xb,
      0x0400000000000000000000000000000000000000000000000000000000000000],
    0, 1056583839698552279297844727703240511362138496349241344,
    962318533652413974674423389817040501997568, 0, 797137134044577792,
    freelyPackedNat%[0xb1800000000,
      0x00000000000000000000000000000000000000000000000000000000000b1400],
    880175367931905375453277323264, 0, 0, 0, 801640733671948288, 802766633578790912, 0,
    freelyPackedNat%[0xb,
      0x2800000000000000000000000000000000000000000000000000000000000000],
    1178181263041983526182957934711062961567638879793643182157604793344, 0, 0,
    freelyPackedNat%[0xb3400000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    808396133113004032, 736256, 0,
    freelyPackedNat%[0xb,
      0x4000000000000000000000000000000000000000000000000000000000000000],
    0, 981374346199986528628372367833219521839104, 0,
    1189699794943231968478042718988964415102518030853891140933784698880, 741376, 0,
    1192990804057874380562352657354079116112483502584345400927741542400,
    1086515393231089171062656193077269987604691994829389824, 0, 0, 818529232274587648,
    990902252473772805605346856841309031759872, 0,
    1199572822287159204730972534084308518132414446046879720381135978496,
    1092501703937596549415618486152075882853202694525419520,
    904934168717612980951259807744, 0, 0, 749568,
    freelyPackedNat%[0xb,
      0x7800000000000000000000000000000000000000000000000b74000000000000],
    0, 0, 0, 911123868914039882325756181504, 0, 0,
    freelyPackedNat%[0xb880000000b,
      0x8400000000000000000000000000000000000000000000000000000000000000],
    0, 1105970903027238150709783645570389147162351768841486336, 0,
    freelyPackedNat%[0xb,
      0x9000000000000000000000000000000000000000000000000000000000000000],
    0, 0,
    freelyPackedNat%[0xb,
      0x9400000000000000000000000000000000000000000000000000000000000000],
    1220964381532334883278987133457554074697190012300116258604667895808, 0, 0, 0,
    1111957213733745529062745938645195042410862468537516032,
    freelyPackedNat%[0xba400000000,
      0x00000000000000000000000000000000000000000000000000000000000ba000],
    0, 0, 1015402582892080374974709828576396342984704,
    1016763712359764128828563327006123415830528, 0, 0, 925979149385464445624544919552, 0,
    0, 0, 1020847100762815390390124665594334859493376, 929692969503320586449242292224, 0,
    freelyPackedNat%[0xbc000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    771072, 0, 0,
    freelyPackedNat%[0xbc800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0,
    freelyPackedNat%[0xb,
      0xcc00000000000000000000000000000000000000000000000000000000000000],
    0, 0, 1029013877568917913513244812873667071442944,
    1245646949892152973911311671195914332271931050284619956554897031168, 0, 0, 0,
    1134405878883148197886354537675717149592777592397627392, 0, 0, 0,
    1034458395439652928928659661150604656377856,
    freelyPackedNat%[0xbe400000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0xb,
      0xe800000000000000000000000000000000000000000000000000000000000000],
    0, 1143385344942909265415798921836175967210693389973454848, 0, 0, 0,
    861313428734607360,
    freelyPackedNat%[0xb,
      0xf800000000000000000000000000000000000000000000000000000000000000],
    0, 1147875077972789799180519697094030413901926666713694208, 786432, 0,
    865817028361977856,
    freelyPackedNat%[0xc0800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0xc,
      0x0c00000000000000000000000000000000000000000000000000000000000000],
    0, 1155357966355924022121722563437537782962565041333731328,
    freelyPackedNat%[0xc,
      0x1400000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0,
    freelyPackedNat%[0xc,
      0x1c0000000c180000000000000000000000000000000000000000000000000000],
    0, 0, 0, 1162840854739058245062926390422515637478296737674166272, 875950127523561472,
    0, 0, 1283493554710540712880877022714588719530786127069469050801661935616, 0, 0, 0,
    968069110722046702798359232512,
    freelyPackedNat%[0xc4000000000,
      0x00000000000000000000000000000000000000000000000000000000000c3c00],
    freelyPackedNat%[0xc,
      0x4400000000000000000000000000000000000000000000000000000000000000],
    1293366582054467949133805777490077496916430390387993772592006692864,
    886083226685145088, 0, 0, 887209126591987712, 807936, 0, 0,
    freelyPackedNat%[0xc5800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0,
    freelyPackedNat%[0xc,
      0x5c00000000000000000000000000000000000000000000000000000000000000],
    0, 1303239609398395185386735592585421599946326805581795251772098347008, 0,
    1304885113955716391428890561767978950451309541447428831635446956032,
    982924391192591938269904633856, 0, 0,
    freelyPackedNat%[0xc,
      0x7000000000000000000c6c000000000000000000000000000000000000000000],
    0, 0, 0, 1086181315212622213586402195001298732974080, 899594025567256576, 0, 0,
    990352031428304219919299379200, 0, 0, 991589971467589600194198503424,
    902971725287784448, 0,
    freelyPackedNat%[0xc,
      0x8c00000000000000000000000000000000000000000000000000000000000000],
    0, 1204745029684609893533661481304686418762778313826799616, 0, 0,
    freelyPackedNat%[0xc9800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    826368, 0, 0,
    freelyPackedNat%[0xc,
      0xa000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0,
    freelyPackedNat%[0xca400000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 1212227918067744116474864347648193787823416688446013440,
    1213724495744370961063104920916895261635544363370020864, 0, 914230724356210688, 0,
    freelyPackedNat%[0xc,
      0xb8000000000000000000000000000cb400000000000000000000000000000000],
    0, 0, 0, 1008921132017584924042786242560, 0,
    freelyPackedNat%[0xcc400000000,
      0x00000000000000000000000000000000000000000000000000000000000cc000],
    0, 1346022727888746542482764791331912713075877938088268328219162181632, 0, 0, 0,
    838656, 0]

/-- Chunk 4 of the table `candidate27AlternateSparse815Via17794HeadPacked`. -/
private def candidate27AlternateSparse815Via17794HeadPackedChunk4 : List ℕ :=
  [freelyPackedNat%[0xc,
      0xd000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0xcd400000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    1230186850187266251533751226872611473568948787534102528,
    1120209551903729421721429207665380952113152, 0, 0, 843776, 0, 0, 0, 0,
    1021300532410438726791777484800, 0, 0,
    freelyPackedNat%[0xc,
      0xe800000000000000000000000000000000000000000000000000000000000000],
    0, 1237669738570400474474954093216118842629587162154139648,
    1127015199242148190990696699814016316342272, 0, 0, 0, 1026252292567580247891373981696,
    0, 0, 0, 934496922679377920, 935622822586220544,
    freelyPackedNat%[0xd0000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 1372350800805885839157244298252830321155601711938405606032740779008, 0, 0,
    freelyPackedNat%[0xd0c00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    941252322120433664, 0, 0,
    freelyPackedNat%[0xd,
      0x180000000d140000000000000000000000000000000000000000000000000000],
    0, 0, 1038631692960434050640365223936, 0, 860160, 0,
    1383869332707134281452329082530731774690480862997840665076180189184,
    1260118403719803143298562692246640949811502286014251008, 0, 0, 949133621468332032, 0,
    0, 0, 0, 1044821393156860952014860845056, 1046059333196146332289759969280, 0, 866304,
    953637221095702528, 0, 0, 0, 1051011093353287853389357334528, 0, 870400,
    freelyPackedNat%[0xd500000000d,
      0x4c00000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0,
    freelyPackedNat%[0xd,
      0x5400000000000000000000000000000000000000000000000000000000000000],
    0, 1279573913515952122945690144739760109369162060027222016, 0,
    1408551901066952372084653620269092032265221900982344363026409324544, 0, 0,
    1060914613667570895588549459968,
    1285560224222459501298652437814566005583694879793348608, 0, 0, 0,
    1170571342208028314314008649565282647408640,
    1171932471675712068167862147995009720254464, 0, 0,
    freelyPackedNat%[0xd7c00000000,
      0x000000000000000000000000000000000000000d780000000000000000000000],
    0, 0, 0, 1176015860078763329729422643284190938791936, 0, 973903419418869760,
    freelyPackedNat%[0xd8800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0xd,
      0x8c00000000000000000000000000000000000000000000000000000000000000],
    1428297955754806844590513250459780238325014731369947321386592632832, 0,
    freelyPackedNat%[0xd9400000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0,
    freelyPackedNat%[0xd9800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0xd,
      0x9c00000000000000000000000000000000000000000000000000000000000000],
    1434879973984091668759133127190009640344945674832481640839987068928, 0, 0,
    1436525478541412874801288096372566990849928410698115220703335677952, 0, 0, 0,
    1308008889371862170122261036845088111799587883582488576, 0, 0, 0,
    1190988284223284622121811126011188740096000, 897024, 0, 0,
    1313995200078369548475224415593308460326599669810462720, 0, 0, 0, 989666018114666496,
    freelyPackedNat%[0xd,
      0xc000000000000000000000000000000000000000000000000000000000000000],
    1449689514999982523138527849833025794889790297623183859610124550144, 0, 903168, 0, 0,
    freelyPackedNat%[0xdd000000000,
      0x00000000000000000000000000000000000000000000000000000000000dcc00],
    freelyPackedNat%[0xd,
      0xd400000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 0, 1457917037786588553349302695745812547414703976951351758926867595264,
    0, 1327464399168011149769388489338207271357247657594585088,
    1208682967303173422221906605597640687091712,
    1330457554521264838945869635875610218981503007442599936, 0, 0, 0,
    1466144560573194583560078753063825538480547585893122115338443423744, 0, 0, 0,
    1104242515042559205210018807808,
    freelyPackedNat%[0xdf400000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 0, 915456, 0,
    1472726578802479407728697418388828701959548599742053977697005076480,
    freelyPackedNat%[0xe0000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 1110432215238986106584514428928, 0,
    freelyPackedNat%[0xe0c0000000e,
      0x0800000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0xe,
      0x1000000000000000000000000000000000000000000000000000000000000000],
    1482599606146406643981627233484172804989445014935855456877096730624,
    1349913064317413818592997088368729378539162781454696448,
    1487536119818370262108093370131754174934123252241838240013922336768,
    1120335735553269148783707422720, 0, 0,
    freelyPackedNat%[0xe,
      0x2800000000000000000000000000000000000000000000000000000000000000],
    1492472633490333880234557048579516908019341430129656936057188384768, 0,
    1235905556656848499298976574192182144008192, 0, 0, 0, 0, 0, 0, 0, 0,
    1023443015319945216, 0,
    freelyPackedNat%[0xe,
      0x3800000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0,
    freelyPackedNat%[0xe3c00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0xe4000000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0,
    freelyPackedNat%[0xe,
      0x4400000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0,
    freelyPackedNat%[0xe4c00000000,
      0x000000000e480000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0xe,
      0x5000000000000000000000000000000000000000000000000000000000000000],
    1508927679063545940656106740405090413069168788785992734690674475008, 0, 0, 0, 0, 0, 0,
    0, 1373858307143443332004846260667952959533205580238815232,
    1250877980801369791691365056919179945312256, 1138904836142549852907194286080, 0, 0, 0,
    1036953814202056704, 0, 0, 0, 944128, 0,
    freelyPackedNat%[0xe,
      0x6c00000000000000000000000000000000000000000000000000000000000000],
    freelyPackedNat%[0xe7400000000,
      0x000000000e700000000000000000000000000000000000000000000000000000],
    0, 0, 0,
    freelyPackedNat%[0xe,
      0x7c00000000000000000000000000000000000000000000000e78000000000000],
    950272, 0, 0, 1528673733751400413161966370595778619128961619173595693050857783296,
    1265850404945891084083753539646177746616320, 0, 0, 0, 0,
    1531964742866042825246276308960893320138927090904862852777555001344, 0,
    1268572663881258591791460536505631892307968, 0, 0, 0, 0, 0, 0, 0, 1050464613084168192,
    1051590512991010816,
    freelyPackedNat%[0xe9c00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 958464, 0, 0, 0, 1054968212711538688, 0, 0,
    freelyPackedNat%[0xe,
      0xa800000000000000000000000000000000000000000000000000000000000000],
    1405286438352607068357898299310683909587886753642971136, 0, 0, 0, 0, 0, 0,
    1406783016029233912946138872579385383400014428566978560, 0, 0, 0, 0, 0, 0,
    1408279593705860757534379445848086857212142103490985984,
    1166139517006828218954975019008, 1167377457046113599229874143232, 0, 0,
    1062849512059437056, 0, 0, 0, 1171091277163969740054572483584, 0, 0,
    freelyPackedNat%[0xecc00000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0,
    freelyPackedNat%[0xe,
      0xd000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 1561583824897824534005065754246925629228616336486267290317829963776,
    1421748792795502358828544605266400121521291177807052800,
    1294434123767249915014677006670446276378624, 0, 0, 0, 0, 0,
    1295795253234933668868530505100173349224448, 0, 0, 1072982611221020672,
    1180994797478252782253764509696, 0, 0, 0, 1301239771105668684283945574053492675313664,
    1184708617596108923078461882368, 0,
    freelyPackedNat%[0xef800000000,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 1079738010662076416, 0,
    freelyPackedNat%[0xf,
      0x0000000000000000000000000000000000000000000000000000000000000000],
    0, 0, 0, 0, 0, 0, 0, 1438211147238397649299190911222116333454695601971134464,
    1439707724915024493887431484490817807266823276895141888,
    1310767677379454961260918987827171150528512, 1193374197871106585002755751936,
    1313489936314822468968625984686625296220160, 989184, 0, 0,
    1447190613298158716828634350834325176327461651515179008, 0, 0, 0, 0, 0]

private def candidate27AlternateSparse815Via17794HeadPacked : Array ℕ :=
  
    (candidate27AlternateSparse815Via17794HeadPackedChunk0 ++
      candidate27AlternateSparse815Via17794HeadPackedChunk1 ++
      candidate27AlternateSparse815Via17794HeadPackedChunk2 ++
      candidate27AlternateSparse815Via17794HeadPackedChunk3 ++
      candidate27AlternateSparse815Via17794HeadPackedChunk4).toArray
private def candidate27AlternateSparse815Via17794Head (r : Fin 35588) : ℕ :=
  ((candidate27AlternateSparse815Via17794HeadPacked.getD (r.val / 32) 0) >>>
      (10 * (r.val % 32))) %
    1024

private def candidate27AlternateSparse815Via17794AddrPacked : Array ℕ :=
  #[freelyPackedNat%[0x7c01e007401c006c01a0064018005c0160054014004c01,
      0x20044010003c00e003400c002c00a0024008001c0060014004000c0020004000],
    freelyPackedNat%[0x31c0c603140c4030c0c203040c002fc03a00e403800dc03,
      0x600d403400cc03200c403000bc02e00b402a00a4028009c0260094024008c020],
    freelyPackedNat%[0x3a40e8039c0e6038c0e203840e0037c0de03740dc036c0d,
      0xa03640d8035c0d603540d4034c0d203440d0033c0ce03340cc032c0ca03240c8],
    freelyPackedNat%[0x448111044010f043410c042c10a0424108041c106041410,
      0x4040c102040410003fc0fe03f40f603d40f403cc0f203c40f003bc0ee03b40ec],
    freelyPackedNat%[0x4d013304c813104c012f04b812d04b012b04a812904a012,
      0x7049812504901230484120047c11e047411c0468119046011704581150450113],
    freelyPackedNat%[0x6ac1aa069c1a606941a4068019f067819d0670195065019,
      0x30648190063c18e063418c062c18a062415d057015b056815905601570558155],
    freelyPackedNat%[0x9fc27e09f01f807dc1f607d41f407cc1f207c41f007bc1c,
      0x307081c107001bf06f81bd06f01bb06e81b906e01b506cc1b006bc1ae06b41ac],
    freelyPackedNat%[0xae02b60ad42b40acc2b20ac42af0ab02a90aa02a70a842a,
      0x00a7c29d0a7029b0a682990a582950a482910a4028f0a3828a0a0c2820a04280],
    freelyPackedNat%[0xc7c31e0c7031b0c603120c443100c3c30e0c3430c0c2c2f,
      0x20bc42ef0bb82ed0bb02cb0b282c90b202c70b0c2c20b042be0af42bc0aec2ba],
    freelyPackedNat%[0x15905630d483510d4034f0d3834d0d3034b0d243480d1c34,
      0x60d143440ce43380cdc3360cc83310cbc32c0cac32a0ca43280c9c3260c8c322],
    freelyPackedNat%[0x17105c217045c016fc5be16f45bb16e85b716d05b316c85b,
      0x115e857915e057715d457215c457015bc56d15b056b15a856915a05671598565],
    freelyPackedNat%[0x1a4068f1a246881a1c6861a0c68219e867719d467419cc67,
      0x219c466b19a866919a06661994664198c662198466017705db17685d917205c5],
    freelyPackedNat%[0x1e387881e1c7031c086e91ba06e71b986e51b906e21b846d,
      0xf1b786db1b506d21b446ce1b206c71af06bb1ae86991a606971a586951a50693],
    freelyPackedNat%[0x1fd07ee1fb47ec1fac7e91fa07e61f947c41efc7be1ef47b,
      0x91ed47b41ea47a81e9c7a61e8c7a11e8079f1e707991e607961e507931e4078f],
    freelyPackedNat%[0x2594964258c9622584950253c94e252c94a2524946251494,
      0x4250893c24ec93a24e080f203880d201c805201080320048001ffc7fc1fe47f5],
    freelyPackedNat%[0x281ca062814a04278c9e227849e0277c9de274c9d227449d,
      0x0273c9cd27309cb27249c826f49bc26ec99a263c98d263096b25a4968259c966],
    freelyPackedNat%[0x2a54a5e2974a5c296ca58295ca532948a4c292ca2a28a4a2,
      0x8289ca24288ca222884a20287ca1e286ca192858a10283ca0e2834a0a2824a08],
    freelyPackedNat%[0x2d38b4d2d30b2b2ca8b292c98b252c90b222c84b1f2bf8af,
      0xc2becaf82bd8af32bc8aec2bacaca2b24ab82adcab62a78a9d2a6ca9a2a64a96],
    freelyPackedNat%[0x3048c113040c0f3038c0d3030c0b3000bff2ff4bfa2fe4bf,
      0x82fc8b6e2db4b6c2dacb682d90b632d88b612d78b5b2d68b592d58b552d48b4f],
    freelyPackedNat%[0x3620d873618d85360cd823604d7f35f0d7b35d4d6f35b8d6,
      0xd35acce73398ce53390ce23384cd0333ccc43308cb732d8c9e326cc173050c13],
    freelyPackedNat%[0x3a70e9a3a64e933a3ce6e39b4e6c3950e533948e4c3884e2,
      0x03878e06380cdf237c4df037b8ded36d8db536d0db23644d8f3638d8b3628d89],
    freelyPackedNat%[0x538d4e253294c953214c753194c552f94bd52f14b952e14b,
      0x752d14ae52a94a44000ebd3af0ebb3ae8eb43acceb23ac4eaf3ab8ea33a84e9f],
    freelyPackedNat%[0x5df977d5dc97715d997655d917635d7973d5cf173a5cdd73,
      0x65cd57345ccd7325cc57305ca97245c897175c3170b5c2570753dd4f653d54f4],
    freelyPackedNat%[0x7541d4f7525d4874ddd3574cdcf073b5cdc736dcda60d982,
      0x56069819605d8166055812604180d603180b60297865e117835e097815e0177f],
    freelyPackedNat%[0x7901e3a78e1e3778d1e3378c1e2f78b1e2b769dda57691da,
      0x17681d9f7671d9b7669d987655d947639d89761dd7c75edd7a75e5d58755dd54],
    freelyPackedNat%[0x912a448910a3be8ef63bc8eea3b98ede3b68ec23ac8e863a,
      0x08e7639b8dea3798d863608d563538d4634e8d323468d1633a8ce60007915e42],
    freelyPackedNat%[0x9c4270e9c367079bf26fb9bea6d99b626d69b526ce9b366c,
      0xc9b2e6b39a8a6a19a8267f99f646d91a2467919245e917645b9166456914244d],
    freelyPackedNat%[0xa7968bca2ee8a3a28a8a0a27a89da26e899a26276f9dba76,
      0xc9dae76a9d927639d4a7519d3e74d9d1e7459c927209c7a7199c527139c4a711],
    freelyPackedNat%[0xac02afeabe2af7abdaae6ab3aaadaab2aabaaaaaa8aa9ea9,
      0x7aa56a91aa2ea8aa81aa05a80ea01a7fe9fda7ee9faa7e69f8a7de9f1a7c29e6],
    freelyPackedNat%[0xaf3abc8af1abc5aeb6babaeaaba8ae9eba6ae16b75adaeb6,
      0xaada2b62ad86b5fad7ab3dacf2b36acd6b33accab2eacb2b0bac2ab09ac0eb02],
    3569921961637526111906455470500816]
private def candidate27AlternateSparse815Via17794Addr (r : ℕ) : ℕ :=
  ((candidate27AlternateSparse815Via17794AddrPacked.getD (r / 32) 0) >>>
      (14 * (r % 32))) %
    16384

private def candidate27AlternateSparse815Via17794Which (r : Fin 35588) (j : ℕ) : Fin 3 :=
  ⟨((candidate27AlternateSparse815Via17794Addr
          (candidate27AlternateSparse815Via17794Head r + j)) /
        4096) %
      3,
    Nat.mod_lt _ (by decide)⟩
private def candidate27AlternateSparse815Via17794Start (r : Fin 35588) (j : ℕ) :=
  (candidate27AlternateSparse815Via17794Addr
      (candidate27AlternateSparse815Via17794Head r + j)) %
    4096
private def candidate27AlternateSparse815Via17794I (r : Fin 35588) : Bool :=
  (List.range
        (((candidate27AlternateSparse815Via17794Tail.cost r - r.val) / 35588) / 4096 +
          1)).all
    fun j ↦
    BitPlane.rangeCheck 1 35588
      (BitPlane.chunkBound 35588 4096 (candidate27AlternateSparse815Via17794Tail.cost r)
        r.val j)
      (BitPlane.chunkBase 35588 4096 r.val j)
      (candidate27AlternateSparse815Via17794Start r j)
      (candidate27AlternateSparse815Via17794B
          (candidate27AlternateSparse815Via17794Which r j)).edges
      (candidate27AlternateSparse815Via17794B
          (candidate27AlternateSparse815Via17794Which r j)).target
private def candidate27AlternateSparse815Via17794ActivePart0 : List ℕ :=
  [1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 21, 22, 23, 25, 29, 33, 41, 49,
    53, 57, 61, 65, 69, 73, 77, 81, 89, 93, 101, 105, 109, 113, 117, 121, 125, 133, 137,
    149, 157, 161, 165, 173, 181, 189, 193, 197, 201, 205, 213, 217, 225, 233, 237, 245,
    249, 257, 265, 269, 273]
private def candidate27AlternateSparse815Via17794ActivePart1 : List ℕ :=
  [277, 281, 285, 301, 313, 317, 321, 325, 329, 337, 341, 345, 357, 361, 369, 381, 385,
    401, 409, 413, 417, 425, 429, 437, 441, 449, 461, 465, 469, 473, 493, 497, 509, 513,
    525, 545, 549, 553, 565, 577, 581, 585, 589, 605, 609, 613, 617, 621, 637, 641, 649,
    661, 665, 669, 673, 693, 701, 709, 713, 721, 725, 729, 741, 749]
private def candidate27AlternateSparse815Via17794ActivePart2 : List ℕ :=
  [753, 769, 773, 777, 785, 805, 821, 833, 837, 853, 861, 865, 869, 889, 893, 917, 945,
    961, 965, 973, 985, 989, 1001, 1017, 1025, 1029, 1049, 1057, 1065, 1073, 1077, 1085,
    1113, 1141, 1145, 1149, 1165, 1169, 1181, 1197, 1209, 1213, 1221, 1225, 1241, 1249,
    1253, 1261, 1281, 1293, 1297, 1317, 1333, 1337, 1341, 1365, 1381, 1421, 1429, 1445,
    1449, 1457, 1461, 1485]
private def candidate27AlternateSparse815Via17794ActivePart3 : List ℕ :=
  [1489, 1505, 1533, 1569, 1581, 1589, 1617, 1637, 1645, 1673, 1701, 1705, 1713, 1733,
    1757, 1765, 1789, 1821, 1829, 1841, 1861, 1869, 1893, 1897, 1905, 1913, 1925, 1945,
    1953, 1981, 1985, 2009, 2013, 2037, 2041, 2077, 2093, 2105, 2109, 2121, 2153, 2201,
    2213, 2233, 2237, 2245, 2261, 2265, 2289, 2297, 2317, 2325, 2389, 2401, 2429, 2449,
    2457, 2485, 2497, 2513, 2569, 2573, 2597, 2625]
private def candidate27AlternateSparse815Via17794ActivePart4 : List ℕ :=
  [2653, 2669, 2681, 2693, 2697, 2725, 2733, 2737, 2761, 2765, 2793, 2809, 2821, 2861,
    2877, 2881, 2905, 2941, 2945, 2961, 2965, 2973, 2989, 3013, 3045, 3053, 3069, 3101,
    3125, 3129, 3185, 3193, 3237, 3241, 3253, 3265, 3289, 3293, 3301, 3305, 3317, 3325,
    3353, 3381, 3389, 3409, 3437, 3441, 3465, 3469, 3493, 3549, 3565, 3577, 3605, 3609,
    3613, 3629, 3633, 3661, 3677, 3689, 3717, 3745]
private def candidate27AlternateSparse815Via17794ActivePart5 : List ℕ :=
  [3753, 3773, 3781, 3801, 3813, 3829, 3845, 3853, 3857, 3873, 3913, 3929, 3937, 3941,
    3945, 3969, 4053, 4061, 4089, 4137, 4185, 4193, 4221, 4249, 4277, 4281, 4305, 4309,
    4313, 4325, 4333, 4361, 4389, 4433, 4473, 4501, 4529, 4557, 4585, 4613, 4617, 4641,
    4681, 4697, 4725, 4729, 4749, 4781, 4805, 4809, 4837, 4865, 4873, 4893, 4929, 4949,
    5053, 5061, 5089, 5117, 5173, 5177, 5185, 5229]
private def candidate27AlternateSparse815Via17794ActivePart6 : List ℕ :=
  [5285, 5301, 5341, 5389, 5397, 5413, 5425, 5509, 5537, 5549, 5565, 5673, 5705, 5733,
    5761, 5789, 5797, 5845, 5873, 5921, 5929, 5957, 5985, 6013, 6045, 6097, 6169, 6209,
    6293, 6377, 6417, 6461, 6489, 6541, 6545, 6573, 6629, 6657, 6665, 6685, 6777, 6789,
    6797, 6825, 6853, 6869, 6881, 6913, 6965, 6993, 7021, 7037, 7077, 7133, 7161, 7201,
    7245, 7285, 7301, 7329, 7357, 7385, 7409, 7413]
private def candidate27AlternateSparse815Via17794ActivePart7 : List ℕ :=
  [7441, 7525, 7533, 7637, 7657, 7665, 7693, 7709, 7721, 7781, 7833, 7905, 8029, 8085,
    8113, 8141, 8153, 8169, 8225, 8253, 8277, 8309, 8385, 8401, 8421, 8505, 8525, 8533,
    8561, 8589, 8649, 8701, 8773, 8785, 8841, 8869, 8897, 8953, 8981, 9021, 9145, 9149,
    9177, 9269, 9289, 9317, 9373, 9393, 9401, 9429, 9457, 9485, 9501, 9517, 9541, 9569,
    9641, 9653, 9737, 9765, 9821, 9849, 9889, 9905]
private def candidate27AlternateSparse815Via17794ActivePart8 : List ℕ :=
  [9933, 9989, 10013, 10017, 10045, 10129, 10137, 10261, 10269, 10297, 10325, 10353,
    10361, 10381, 10385, 10437, 10465, 10509, 10521, 10577, 10633, 10717, 10757, 10773,
    10801, 10857, 10881, 10889, 10913, 10997, 11005, 11025, 11081, 11129, 11137, 11165,
    11249, 11253, 11277, 11305, 11377, 11473, 11501, 11613, 11625, 11669, 11749, 11837,
    11873, 11897, 11949, 11997, 12005, 12033, 12117, 12121, 12173, 12245, 12285, 12313,
    12369, 12425, 12493, 12593]
private def candidate27AlternateSparse815Via17794ActivePart9 : List ℕ :=
  [12617, 12649, 12733, 12741, 12761, 12817, 12865, 12873, 12989, 13013, 13041, 13097,
    13113, 13125, 13181, 13209, 13237, 13361, 13433, 13461, 13485, 13573, 13601, 13609,
    13733, 13741, 13797, 13857, 13881, 13909, 13965, 13981, 13993, 14021, 14105, 14189,
    14229, 14245, 14353, 14385, 14477, 14581, 14601, 14609, 14721, 14725, 14777, 14849,
    14973, 15057, 15097, 15113, 15221, 15309, 15337, 15345, 15393, 15445, 15469, 15477,
    15533, 15589, 15593, 15617]
private def candidate27AlternateSparse815Via17794ActivePart10 : List ℕ :=
  [15645, 15673, 15717, 15729, 15757, 15841, 15869, 15925, 15965, 16089, 16093, 16121,
    16177, 16205, 16213, 16261, 16337, 16345, 16429, 16461, 16513, 16541, 16569, 16585,
    16597, 16625, 16709, 16821, 16833, 16877, 16905, 16957, 16989, 17017, 17081, 17205,
    17213, 17241, 17269, 17325, 17329, 17353, 17381, 17409, 17453, 17577, 17633, 17689,
    17701, 17825, 17913, 17941, 17949, 17969, 18025, 18053, 18073, 18081, 18137, 18165,
    18193, 18197, 18249, 18321]
private def candidate27AlternateSparse815Via17794ActivePart11 : List ℕ :=
  [18333, 18361, 18417, 18445, 18501, 18529, 18557, 18569, 18693, 18725, 18809, 18817,
    18837, 18941, 18949, 18977, 19065, 19117, 19173, 19189, 19201, 19285, 19313, 19397,
    19437, 19509, 19537, 19561, 19649, 19685, 19705, 19809, 19817, 19929, 19933, 19985,
    20057, 20153, 20181, 20305, 20321, 20349, 20429, 20461, 20553, 20677, 20685, 20713,
    20797, 20801, 20925, 21049, 21133, 21173, 21297, 21413, 21421, 21469, 21497, 21545,
    21553, 21669, 21721, 21777]
private def candidate27AlternateSparse815Via17794ActivePart12 : List ℕ :=
  [21793, 21861, 21917, 21945, 22001, 22041, 22165, 22169, 22281, 22289, 22309, 22413,
    22421, 22533, 22537, 22561, 22589, 22617, 22645, 22661, 22757, 22785, 22909, 23033,
    23093, 23157, 23177, 23281, 23289, 23401, 23405, 23429, 23529, 23625, 23653, 23737,
    23777, 23793, 23901, 23905, 24025, 24157, 24241, 24273, 24325, 24397, 24409, 24521,
    24577, 24605, 24661, 24769, 24857, 24893, 24913, 24941, 25025, 25193, 25305, 25361,
    25389, 25513, 25637, 25669]
private def candidate27AlternateSparse815Via17794ActivePart13 : List ℕ :=
  [25725, 25761, 25781, 25885, 25893, 26005, 26009, 26089, 26145, 26229, 26257, 26341,
    26505, 26537, 26593, 26629, 26753, 26761, 26817, 26873, 26877, 27001, 27041, 27057,
    27125, 27209, 27237, 27249, 27373, 27405, 27497, 27517, 27629, 27685, 27741, 27769,
    27797, 27869, 27965, 27993, 28021, 28117, 28241, 28365, 28385, 28489, 28497, 28613,
    28665, 28693, 28737, 28833, 28861, 28889, 29109, 29169, 29197, 29233, 29357, 29365,
    29481, 29533, 29729, 29813]
private def candidate27AlternateSparse815Via17794ActivePart14 : List ℕ :=
  [29853, 29897, 29977, 29981, 30009, 30037, 30065, 30093, 30101, 30121, 30233, 30261,
    30317, 30597, 30681, 30845, 30877, 30969, 31093, 31101, 31129, 31157, 31409, 31437,
    31465, 31589, 31713, 31801, 31829, 31837, 31941, 31961, 31969, 32085, 32109, 32277,
    32333, 32581, 32613, 32669, 32705, 32837, 32953, 32977, 33201, 33425, 33449, 33481,
    33573, 33697, 33705, 33821, 33945, 34069, 34097, 34125, 34317, 34405, 34441, 34565,
    34573, 34601, 34685, 34853]
private def candidate27AlternateSparse815Via17794ActivePart15 : List ℕ :=
  [34937, 35185, 35217, 35245, 35273, 35309, 35329, 35441]
private def candidate27AlternateSparse815Via17794Active : List ℕ :=
  candidate27AlternateSparse815Via17794ActivePart0 ++
  candidate27AlternateSparse815Via17794ActivePart1 ++
  candidate27AlternateSparse815Via17794ActivePart2 ++
  candidate27AlternateSparse815Via17794ActivePart3 ++
  candidate27AlternateSparse815Via17794ActivePart4 ++
  candidate27AlternateSparse815Via17794ActivePart5 ++
  candidate27AlternateSparse815Via17794ActivePart6 ++
  candidate27AlternateSparse815Via17794ActivePart7 ++
  candidate27AlternateSparse815Via17794ActivePart8 ++
  candidate27AlternateSparse815Via17794ActivePart9 ++
  candidate27AlternateSparse815Via17794ActivePart10 ++
  candidate27AlternateSparse815Via17794ActivePart11 ++
  candidate27AlternateSparse815Via17794ActivePart12 ++
  candidate27AlternateSparse815Via17794ActivePart13 ++
  candidate27AlternateSparse815Via17794ActivePart14 ++
  candidate27AlternateSparse815Via17794ActivePart15
private theorem candidate27AlternateSparse815Via17794ActivePart0Word :
    normResidueBits candidate27AlternateSparse815Via17794ActivePart0 =
      ((0x111010110110101101111101010111010011011111110110111111111010111777777 : ℕ) <<<
        1) :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart1Word :
    normResidueBits candidate27AlternateSparse815Via17794ActivePart1 =
      ((freelyPackedNat%[
          0x1010011101101010000111100101100011111000111100100111000,
          0x0100110011000011110010110110111010001100101100111011111001000111
        ] :
          ℕ) <<<
        277) :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart2Word :
    normResidueBits candidate27AlternateSparse815Via17794ActivePart2 =
      ((freelyPackedNat%[
          0x10000011011000101000000000100010000011100010000110010000,
          0x1011010001101100100010011000111000000100000010110101010000110100,
          0x0100110010110001000000100000110000111010001100100010000101110001
        ] :
          ℕ) <<<
        753) :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart3Word :
    normResidueBits candidate27AlternateSparse815Via17794ActivePart3 =
      ((freelyPackedNat%[
          0x10000001000001100000000000001,
          0x0001001000000101000010000001001000000000000000101000010100000110,
          0x0010110000100100000000000100000001001100100010000000011000001100,
          0x0001100000010100001001010110000010100001001010000000100000101000,
          0x0010000101100000010000001010000100000010100100000000100000010001
        ] :
          ℕ) <<<
        1489) :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart4Word :
    normResidueBits candidate27AlternateSparse815Via17794ActivePart4 =
      ((freelyPackedNat%[
          0x100000010000001001,
          0x0001000000110001110000001001000100000000000001000001100000110000,
          0x0010000101000000100000010100110110000010010011000000000010100000,
          0x0000000011000001000000010001010000000100000100010110001100000000,
          0x1000001100010000000001001000100000011000001101000000110010010001
        ] :
          ℕ) <<<
        2653) :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart5Word :
    normResidueBits candidate27AlternateSparse815Via17794ActivePart5 =
      ((freelyPackedNat%[
          0x10000000000101100000000000001000000100000010100000,
          0x0000000000000000000010000100000000100001010000001000000110000010,
          0x0000001000011000000100010000000001000001100000010000001000000100,
          0x0000100000010000000001000000000010000001000000101001110000011000,
          0x0001000000100000010100000000000100000000000100000010100000000000,
          0x0000000001000001110100010000000001000110100010001001000010100001
        ] :
          ℕ) <<<
        3753) :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart6Word :
    normResidueBits candidate27AlternateSparse815Via17794ActivePart6 =
      ((freelyPackedNat%[
          0x110000010000001000000,
          0x1000000100010000000001000000000010000000001000000100000000000001,
          0x0000000001000100000010000001000000000000100000001001000100000010,
          0x0000010100100000000000000000000001000010100000010000000000000100,
          0x0000110000000000001000000100000000001000000000100000000000000000,
          0x0001000000000000000000001000000000100000000000000000100000000000,
          0x0100000001000000100000010000001010000000000010000001000000000001,
          0x0100000010000001000000100000001000000000000000000000000001000100,
          0x1000000100000000000000000000100100010100000000000100000000010001
        ] :
          ℕ) <<<
        5285) :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart7Word :
    normResidueBits candidate27AlternateSparse815Via17794ActivePart7 =
      ((freelyPackedNat%[
          0x10001000000000100000010000000000000100000,
          0x0100000000000000000000100100000000000000000100000010000010001000,
          0x1000000100000010000001010000100000000000001000000100001000000000,
          0x0000000000000100000011000000000000000000000000000000100000000010,
          0x0000010000000000000100000010000001000000000000010010000000000000,
          0x0000100000000000010000000000000010000001000000101000010000000000,
          0x0000000000100001000100000000000000000010000000100000100000010000,
          0x0000000001000100100000010000001000000000000010000000000000000000,
          0x0000000000010000000000000000010000000000001000000000000001001000,
          0x1000000101000010000000000000000000000000101000000000000000000001
        ] :
          ℕ) <<<
        7441) :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart8Word :
    normResidueBits candidate27AlternateSparse815Via17794ActivePart8 =
      ((freelyPackedNat%[
          0x10000000000000000000000001,
          0x0000000000000000100000000000001000000000000010000001000000000100,
          0x0000000000000001000000000000110000000000000000000010000001010000,
          0x0000000100000000000010000010000000010000000000000000000001000000,
          0x0000000000000100000000001001000000000000000000000000000100000010,
          0x0000000000000000000000100000000000000000100000010000011000000000,
          0x0000000000010000001010000000000010000000000000100001010000000000,
          0x0000000000100000101000001000000000000010000001000100000000010000,
          0x0000000000000000100000000000001000000000000010010000000000100000,
          0x0100000000000011000010100000010000001000000101000000000000000000,
          0x0000000000001010000000000000000000010000001100000100000000000001
        ] :
          ℕ) <<<
        9933) :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart9Word :
    normResidueBits candidate27AlternateSparse815Via17794ActivePart9 =
      ((freelyPackedNat%[
          0x10000011000000000000010000000000000101000001000,
          0x0000000001000000000001010000001000000000000000000000100000000000,
          0x0000000000000001000100000000010000000000000000000010000000000000,
          0x0000000000000000010000000000000000010000000000001100000000000000,
          0x0000000000000101000010000000000000000000000000100000000000000000,
          0x0000010000000100000000000000000000000000100010000000001000000000,
          0x0000000000010000000000000000000010000001001000100000000000001000,
          0x0001000001000000000000001000000000000010100000000000000000000000,
          0x0000000101000000100000000000000000000010000010000001000000000000,
          0x0000010000000000000000000000000000001000000100000010000000000000,
          0x1001000100000000000001000000100000100000000000000000000000000001,
          0x0100000000000100000000000001000010100000000000000000000100000001
        ] :
          ℕ) <<<
        12617) :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart10Word :
    normResidueBits candidate27AlternateSparse815Via17794ActivePart10 =
      ((freelyPackedNat%[
          0x100000000000000000100000000000,
          0x0110000001000000100000000000001010000100000010000000000000100001,
          0x0100000010000000000000000000001000000000000000000000000000000100,
          0x1000000000000010000000000000100000000000000000000000000000010000,
          0x0000001000000100000010000011000000000000010000001000000101000000,
          0x0000000000000000000000001000000000000000100000010000000100000000,
          0x0000100000010000000000100100000000000000000000000000010000000000,
          0x0000000000100000010010001000000100000010000000000001000000010000,
          0x0000000000000000101000000000000000000100000000000101000000100000,
          0x0000000010000001100000000000000000000000000000010000000001000000,
          0x0000000100000010000000000000000000010000001001000000000010000001
        ] :
          ℕ) <<<
        15645) :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart11Word :
    normResidueBits candidate27AlternateSparse815Via17794ActivePart11 =
      ((freelyPackedNat%[
          0x100000000000001000000000000100,
          0x0000000000000000000000000010100000000000100000010000000000010100,
          0x0000000000000000000000000010000000000000000000000000000001000000,
          0x0001000000000000000000001000000000000000000000000000000100000000,
          0x0000000000000000000000110000000000000000000010000001010000000000,
          0x0000000000000000000010000000000000000000000100000001000000000000,
          0x0000000100000010001000000000000000000000000000000100000010000000,
          0x0000000000000000100000000000000000100000000000011000000000000000,
          0x0000000000001010000000000000000000000000100001000000001000000000,
          0x0000000000001000001000000100000000000000000100000000010000000000,
          0x0000000000100000010000000000000000000010010001000000000000010000,
          0x0000000010000000000000000000001000000101000000000000000000000000,
          0x0100001010000000000000000000010000000100000000000000000000000000,
          0x0000100100000010000001000000000000010000001000000000000010000001
        ] :
          ℕ) <<<
        18333) :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart12Word :
    normResidueBits candidate27AlternateSparse815Via17794ActivePart12 =
      ((freelyPackedNat%[
          0x1000000010,
          0x0000000000000000000000000000010000000000000000000000000000001000,
          0x0001000000000000010000000000000000000000000001000000000000000000,
          0x0000000000000000000000010000000000000000000010000001000010000000,
          0x0100000000000000000000010000000000000000000000000010000000000000,
          0x1000000100000000000001000000000000000000000000000100100000000000,
          0x0000001000000000000100000001000000000000000000001000000000000000,
          0x0000000000000000010000000000000000000000000000011000000000000000,
          0x0000000000010001000000000100000000000000000000100000010000000000,
          0x0000000000000100000000000000000000000010000011000000000000000000,
          0x0000000001010000000000000000000000000100001000000000000000100000,
          0x0000000001000000000000000000000000000000100000000000000000000000,
          0x0000000100000010000000000000000000000010001000000100000010000001,
          0x0000011000000000000000000000000000101000000000000000000000000010,
          0x0001010000000000000000000000000001100000000000000000000000000000,
          0x0100000000010000000000000100000010000000000000100000000000000001
        ] :
          ℕ) <<<
        21793) :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart13Word :
    normResidueBits candidate27AlternateSparse815Via17794ActivePart13 =
      ((freelyPackedNat%[
          0x100000000000000000000100000000000000000000000000000000000000000,
          0x0000000100000000000010000000000000000000000000000101000000000000,
          0x0000000000000000001000000001000000100000000000000100000000000000,
          0x0000000000000000000000000000000000000000100000010000001000000000,
          0x0000000000000010000000000100000010000000000001000000000000000000,
          0x0000000000101000000000000000000000000010000100000000000000000000,
          0x0000000000100000000000000000000000000000010000000000000000000000,
          0x0100000010000001000000000000000000000001000000000000000001000000,
          0x1000000100000000000001000000000000010000000000000000000000000001,
          0x0000100000000000000000000001000000010000000000000000000000000000,
          0x0010010000001000000000000000000001000000000000000010001000000000,
          0x1000000000000000000000000000000110000000000000100000000000001010,
          0x0000000000000000000000000000010000000010000000000000100000001000,
          0x0000000000000000000000000000000000000100000000000000000000100000,
          0x0100000000000000000000100000000000001000000000000000000011000000,
          0x0000000000000000000001010000000000000000000000000100001000000001
        ] :
          ℕ) <<<
        25725) :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart14Word :
    normResidueBits candidate27AlternateSparse815Via17794ActivePart14 =
      ((freelyPackedNat%[
          0x10000000000000000000000000000000000,
          0x0000000100000000000000000000100000010100000000000000000000000000,
          0x0000100000000100000000000000000000010000000000000000000000000000,
          0x0000000000000000000100000010000001000000000000000000000000000000,
          0x1000000000000000000000000000000100000000000000000000000000001010,
          0x0000000000000000000000000000010000000000000000000000100000001000,
          0x0010000000000000000000000000000000000000000000000000000000100000,
          0x0000000000000000000000000000000000000000000000000010000010000000,
          0x0000000000000000000001000000000000000000000000000000001000000001,
          0x0000000000000100000001000000000000000000000000000000000000000000,
          0x0000000000000000000100000000000001000000000000000000000000000000,
          0x0000000000010000010000000000000000000000000000101000010000000000,
          0x0000000000000001010000001000000000000000000000100000000000000000,
          0x0000000000000100000000000000000000000000000010000001000000100000,
          0x0000000000000000000000000000000000000000000000000000000001000000,
          0x1000000101000000000000000000000000000000100000000000000000000001,
          0x0000000100000000000000000000000000000000000000001000000000000000,
          0x0000010000000000000000000000000000000000000000000000000000000000,
          0x0000000000010000000000000100000010000000000000000000000000001000,
          0x0101000000100000010000001000000110000000000000000000100000000001
        ] :
          ℕ) <<<
        29853) :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart15Word :
    normResidueBits candidate27AlternateSparse815Via17794ActivePart15 =
      ((freelyPackedNat%[
          0x100000000000000000000000000010000100000000100000010000001000000,
          0x0100000000000000000000000000000000000000000000000000000000000001
        ] :
          ℕ) <<<
        34937) :=
  by decide +kernel
/-- Chunk 0 of the table `candidate27AlternateSparse815Via17794ActiveWord`. -/
private def candidate27AlternateSparse815Via17794ActiveWordChunk0 : ℕ :=
  packedWordAppend 8860
          (packedWordAppend 4432
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000000000000000000020000200000000,
                  0x2000000200000020000000200000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000020000000000000000000000,
                  0x0000000000000000000200000000000000000000200000020200000000000000,
                  0x0000000000000000200000000200000000000000000000020000000000000000,
                  0x0000000000000000000000000000000200000020000002000000000000000000,
                  0x0000000000002000000000000000000000000000000200000000000000000000,
                  0x0000000020200000000000000000000000000000020000000000000000000000,
                  0x2000000020000020000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000,
                  0x0000000000000000000020000020000000000000000000000000000200000000,
                  0x0000000000000000000000002000000002000000000000020000000200000000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0002000000000000000000000000000000000000000002000002000000000000,
                  0x0000000000000000202000020000000000000000000000000202000000200000,
                  0x0000000000000000200000000000000000000000000000020000000000000000,
                  0x0000000000000020000002000000200000000000000000000000000000000000,
                  0x0000000000000000000000000002000000200000020200000000000000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x20000000000000000000000200000002,
                  0x0000000000000000000000000000000000000000200000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000020000002000000000000000000000000000200002020000,
                  0x0020000002000000200000022000000000000000000020000000000200000000,
                  0x0200000000000000000000200000000000000000000000000000000000000000,
                  0x0000000200000000000020000000000000000000000000000202000000000000,
                  0x0000000000000000002000000002000000200000000000000200000000000000,
                  0x0000000000000000000000000000000000000000200000020000002000000000
                ]
              freelyPackedNat%[
                  0x2000000000020000002000000000,
                  0x0002000000000000000000000000000020200000000000000000000000002000,
                  0x0200000000000000000000000000000020000000000000000000000000000002,
                  0x0000000000000000000000020000002000000200000000000000000000000200,
                  0x0000000000000002000000200000020000000000000200000000000002000000,
                  0x0000000000000000000002000020000000000000000000000200000002000000,
                  0x0000000000000000000000002002000000200000000000000000000200000000,
                  0x0000000020002000000000200000000000000000000000000000022000000000,
                  0x0000200000000000002020000000000000000000000000000002000000002000
                ]))
          (packedWordAppend 4428
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x20000000200000000000000000000000,
                  0x0000000000000000020000000000000000000020000002000000000000000000,
                  0x0020000000000000200000000000000000002200000000000000000000000000,
                  0x0202000000000000000000000000020000200000000200000000000002000000,
                  0x0200000000000000000000000000000020000000000000000000000000000002,
                  0x0000002000000000000020000000000000000000000000002000000000000000,
                  0x0000000000000000000000000020000000000000000000020000002000020000,
                  0x0000200000000000000000000020000000000000000000000000020000000000,
                  0x0002000000200000000000002000000000000000000000000000200200000000
                ]
              freelyPackedNat%[
                  0x200000000000020000000200000000000,
                  0x0000000002000000000000000000000000000000002000000000000000000000,
                  0x0000000022000000000000000000000000002000200000000020000000000000,
                  0x0000000200000020000000000000000000000020000000000000000000000002,
                  0x0000022000000000000000000000000000202000000000000000000000000020,
                  0x0002000000000000000200000000000000200000000000000000000000000000,
                  0x0200000000000000000000000000000020000002000000000000000000000002,
                  0x0002000000200000020000002000002200000000000000000000000000020200,
                  0x0000000000000000000000020000202000000000000000000000000000220000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x2000000000200000,
                  0x0000000020000002000000000000020000000000000000200020000000000000,
                  0x2000000000000200000000000000000000000000002020000000000020000002,
                  0x0000000000020200000000000000000000000000002000000000000000000000,
                  0x0000000002000000000200000000000000000000200000000000000000000000,
                  0x0000000200000000000000000000000000000022000000000000000000002000,
                  0x0002020000000000000000000000000000002000000000000000000000020000,
                  0x0002000000000000000000020000002000200000000000000000000000000000,
                  0x0200000020000000000000000000000020000000000000000020000000000002
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000002020000000000,
                  0x0000000000000002000020000000020000000000000000000002000002000000,
                  0x2000000000000000002000000000200000000000000000000200000020000000,
                  0x0000000000000200200020000000000000200000000000020000000000000000,
                  0x0000020000002020000000000000000000000000200002020000000000000000,
                  0x0000200000002000000000000000000000000000000200200000020000002000,
                  0x0000000000200000020000000000000200000020020000000000000000020000,
                  0x0000000022000000200000020000000000000202000020000002000000000000,
                  0x0200002020000002000000000000000000000200000000000000000000000000
                ]))

/-- Chunk 1 of the table `candidate27AlternateSparse815Via17794ActiveWord`. -/
private def candidate27AlternateSparse815Via17794ActiveWordChunk1 : ℕ :=
  packedWordAppend 8860
          (packedWordAppend 4428
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x20020000000000000200000000000002000000,
                  0x0000000000000000000000002000000000020000002000000200000220000000,
                  0x0000002000000200000020200000000000000000000000000000020000000000,
                  0x0000020000002000000020000000000002000000200000000002002000000000,
                  0x0000000000000000002000000000000000000002000000200200020000002000,
                  0x0002000000000000200000002000000000000000000002020000000000000000,
                  0x0020000000000020200000020000000000000200000022000000000000000000,
                  0x0000000000002000000000200000000000002000000200000000000000000000,
                  0x2000000200200000000002000000200000020000022000000000000020000000
                ]
              freelyPackedNat%[
                  0x202000002000000000000200000000000202,
                  0x0000002000000000000000000000200000000000000000000000000200020000,
                  0x0000020000000000000000000020000000000000000000000000000002000000,
                  0x0000000000020000000000002200000000000000000000000000020200002000,
                  0x0000000000000000000000200000000000000000000002000000020000000000,
                  0x0000000000000000200020000000002000000000000000000002000000000000,
                  0x0000000020000002002000200000000000002000000200000200000000000000,
                  0x2000000000000020200000000000000000000000000000020200000020000000,
                  0x0000000000000020000020000002000000000000000002000000000000000000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x200000020000002000000000000020,
                  0x0200020000000000000200000020000020000000000000000000000000000202,
                  0x0000000000020000000000000200002020000000000000000000020000000200,
                  0x0002000000000000000000000000200000000000000002000000000000020000,
                  0x0000000002000000200000000020000000000000000020000000000002200000,
                  0x0000000000000002000000202000000000002000000000000200000200000000,
                  0x2000000000000000000000200000000000000000002000000000020020000000,
                  0x0000000000000000000020000002000000000000000000000002000000000000,
                  0x0000020000002000002200000000000000000000200000020200000000000200
                ]
              freelyPackedNat%[
                  0x200002020000000000000000000020,
                  0x0000202000002000000000000020000002000200000000020000000000000000,
                  0x0000200000000000002000000000000020020000000000200000020000000000,
                  0x0022000020200000020000002000000202000000000000000000000000000000,
                  0x2020000000000000000000020000002200000200000000000002000000200020,
                  0x0000000020000002000000000000020000002000000000000000000002002000,
                  0x0000000000000020000002000002000200020000002000000200000020200002,
                  0x0000000000000200000020000200000000000000000000002000000220000000,
                  0x0000000000000000000000020000000002000000200000000000002000000200
                ]))
          (packedWordAppend 4428
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x20000000000000200200000000000000000200,
                  0x0000000000200000000000000200000020000002020000200000000000000000,
                  0x0002000020002000000000000000000200000002000002000000200000000000,
                  0x0020002002000000200000020000000000000200000000000000000000000000,
                  0x0000200000000000000000200000000000020000000000000020020002000000,
                  0x2020000200000000000000000000000002020000000000000000000020000002,
                  0x2000002000000200000020000002000200000000020000000000200000000020,
                  0x0000020000000000000200000000020002000000200000020000000000002000,
                  0x0000200200020000002000000202002000000000000000000000020000202000
                ]
              freelyPackedNat%[
                  0x200000000000002000000220000000000002000,
                  0x0002000000000020000000002000000000000000000002000000000000000000,
                  0x0020000000002000000000000000002000000000000200000002000000200000,
                  0x0200000020200000000000200000020000000000020200000020000002000000,
                  0x2000000020000000000000000000000000020002002000000200000000000000,
                  0x0000002002000202000000000002000000000200020000000000000200000000,
                  0x0020220000000000000200000020000002020000000000000000000000000200,
                  0x0020000000020000202000000200000022000002000000020000220000002000,
                  0x2000000000200000220000002000000200000020000002000000200000000020
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x200000020000002020022200000220000,
                  0x0020000002000000202000000000002000000000002000000202000000000000,
                  0x0000000020000022202000200000000020002202000200020020000202000020,
                  0x2000000200000020020002000000220002220000002002000200000000000002,
                  0x0000022000002200000020000202000000200000020200220220000020020022,
                  0x0000000000202000000000000022000002000000020002020000000200000200,
                  0x0202200022000000002000002200020000000002002000200000022000002202,
                  0x0000002200200200020000002000000200000220000000000000200020020000,
                  0x0020200002000000200200000000000000020200002020000022000202200002
                ]
              freelyPackedNat%[
                  0x200000000000200000002002200200020000000,
                  0x0220000022000002200000020200002002020220000020200002002020000000,
                  0x2000002020000020000202200000020000002020000200000020200200000000,
                  0x2000000200022000002202200020200000000020002000002220002000022002,
                  0x0000202202000220220020002002200022200000020000002022020202000022,
                  0x0200020022002022000200000020000022000022202000220020002000020222,
                  0x0002202002220220202000022220020220002222200022220020022200002002,
                  0x2002200002222002022022022202000220020220022202222200200022222202,
                  0x0220220202202222202020222020022022222220220222222222020222eeeeee
                ]))

private theorem candidate27AlternateSparse815Via17794ActiveWord :
    (packedWordAppend 17720 candidate27AlternateSparse815Via17794ActiveWordChunk0
      candidate27AlternateSparse815Via17794ActiveWordChunk1) =
      normResidueBits candidate27AlternateSparse815Via17794Active :=
  by
  simp only [candidate27AlternateSparse815Via17794Active, normResidueBits_append,
      candidate27AlternateSparse815Via17794ActivePart0Word,
      candidate27AlternateSparse815Via17794ActivePart1Word,
      candidate27AlternateSparse815Via17794ActivePart2Word,
      candidate27AlternateSparse815Via17794ActivePart3Word,
      candidate27AlternateSparse815Via17794ActivePart4Word,
      candidate27AlternateSparse815Via17794ActivePart5Word,
      candidate27AlternateSparse815Via17794ActivePart6Word,
      candidate27AlternateSparse815Via17794ActivePart7Word,
      candidate27AlternateSparse815Via17794ActivePart8Word,
      candidate27AlternateSparse815Via17794ActivePart9Word,
      candidate27AlternateSparse815Via17794ActivePart10Word,
      candidate27AlternateSparse815Via17794ActivePart11Word,
      candidate27AlternateSparse815Via17794ActivePart12Word,
      candidate27AlternateSparse815Via17794ActivePart13Word,
      candidate27AlternateSparse815Via17794ActivePart14Word,
      candidate27AlternateSparse815Via17794ActivePart15Word]
  decide +kernel
private def candidate27AlternateSparse815Via17794ActiveTest (i : ℕ) : Bool :=
  if h : i < 35588 then candidate27AlternateSparse815Via17794I ⟨i, h⟩ else true
private theorem candidate27AlternateSparse815Via17794ActivePart0Valid :
    candidate27AlternateSparse815Via17794ActivePart0.all
        candidate27AlternateSparse815Via17794ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart1Valid :
    candidate27AlternateSparse815Via17794ActivePart1.all
        candidate27AlternateSparse815Via17794ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart2Valid :
    candidate27AlternateSparse815Via17794ActivePart2.all
        candidate27AlternateSparse815Via17794ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart3Valid :
    candidate27AlternateSparse815Via17794ActivePart3.all
        candidate27AlternateSparse815Via17794ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart4Valid :
    candidate27AlternateSparse815Via17794ActivePart4.all
        candidate27AlternateSparse815Via17794ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart5Valid :
    candidate27AlternateSparse815Via17794ActivePart5.all
        candidate27AlternateSparse815Via17794ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart6Valid :
    candidate27AlternateSparse815Via17794ActivePart6.all
        candidate27AlternateSparse815Via17794ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart7Valid :
    candidate27AlternateSparse815Via17794ActivePart7.all
        candidate27AlternateSparse815Via17794ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart8Valid :
    candidate27AlternateSparse815Via17794ActivePart8.all
        candidate27AlternateSparse815Via17794ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart9Valid :
    candidate27AlternateSparse815Via17794ActivePart9.all
        candidate27AlternateSparse815Via17794ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart10Valid :
    candidate27AlternateSparse815Via17794ActivePart10.all
        candidate27AlternateSparse815Via17794ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart11Valid :
    candidate27AlternateSparse815Via17794ActivePart11.all
        candidate27AlternateSparse815Via17794ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart12Valid :
    candidate27AlternateSparse815Via17794ActivePart12.all
        candidate27AlternateSparse815Via17794ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart13Valid :
    candidate27AlternateSparse815Via17794ActivePart13.all
        candidate27AlternateSparse815Via17794ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart14Valid :
    candidate27AlternateSparse815Via17794ActivePart14.all
        candidate27AlternateSparse815Via17794ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActivePart15Valid :
    candidate27AlternateSparse815Via17794ActivePart15.all
        candidate27AlternateSparse815Via17794ActiveTest =
      true :=
  by decide +kernel
private theorem candidate27AlternateSparse815Via17794ActiveValid :
    candidate27AlternateSparse815Via17794Active.all
        candidate27AlternateSparse815Via17794ActiveTest =
      true :=
  by
  simp only [candidate27AlternateSparse815Via17794Active, List.all_append,
    candidate27AlternateSparse815Via17794ActivePart0Valid,
    candidate27AlternateSparse815Via17794ActivePart1Valid,
    candidate27AlternateSparse815Via17794ActivePart2Valid,
    candidate27AlternateSparse815Via17794ActivePart3Valid,
    candidate27AlternateSparse815Via17794ActivePart4Valid,
    candidate27AlternateSparse815Via17794ActivePart5Valid,
    candidate27AlternateSparse815Via17794ActivePart6Valid,
    candidate27AlternateSparse815Via17794ActivePart7Valid,
    candidate27AlternateSparse815Via17794ActivePart8Valid,
    candidate27AlternateSparse815Via17794ActivePart9Valid,
    candidate27AlternateSparse815Via17794ActivePart10Valid,
    candidate27AlternateSparse815Via17794ActivePart11Valid,
    candidate27AlternateSparse815Via17794ActivePart12Valid,
    candidate27AlternateSparse815Via17794ActivePart13Valid,
    candidate27AlternateSparse815Via17794ActivePart14Valid,
    candidate27AlternateSparse815Via17794ActivePart15Valid, Bool.true_and]
private def candidate27AlternateSparse815Via17794InitialCostWord : ℕ :=
  packedWordAppend 17720
    (packedWordAppend 8860
      (packedWordAppend 4432
        (packedWordAppend 2216
          freelyPackedNat%[
              0x200000000000000000000000000020000200000000,
              0x2000000200000020000000200000000000000000000000000000000000000000,
              0x0000000000000000000020000000000000000000020000000000000000000000,
              0x0000000000000000000200000000000000000000200000020200000000000000,
              0x0000000000000000200000000200000000000000000000020000000000000000,
              0x0000000000000000000000000000000200000020000002000000000000000000,
              0x0000000000002000000000000000000000000000000200000000000000000000,
              0x0000000020200000000000000000000000000000020000000000000000000000,
              0x2000000020000020000000000000000000000000000000000000000000000000
            ]
          freelyPackedNat%[
              0x200000000000000000000000000000000000,
              0x0000000000000000000020000020000000000000000000000000000200000000,
              0x0000000000000000000000002000000002000000000000020000000200000000,
              0x0000000000000000000000000000000000000000000000000000020000000000,
              0x0002000000000000000000000000000000000000000002000002000000000000,
              0x0000000000000000202000020000000000000000000000000202000000200000,
              0x0000000000000000200000000000000000000000000000020000000000000000,
              0x0000000000000020000002000000200000000000000000000000000000000000,
              0x0000000000000000000000000002000000200000020200000000000000000000
            ])
        (packedWordAppend 2216
          freelyPackedNat%[
              0x20000000000000000000000200000002,
              0x0000000000000000000000000000000000000000200000000000000000000200,
              0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0002000000000000020000002000000000000000000000000000200002020000,
              0x0020000002000000200000022000000000000000000020000000000200000000,
              0x0200000000000000000000200000000000000000000000000000000000000000,
              0x0000000200000000000020000000000000000000000000000202000000000000,
              0x0000000000000000002000000002000000200000000000000200000000000000,
              0x0000000000000000000000000000000000000000200000020000002000000000
            ]
          freelyPackedNat%[
              0x2000000000020000002000000000,
              0x0002000000000000000000000000000020200000000000000000000000002000,
              0x0200000000000000000000000000000020000000000000000000000000000002,
              0x0000000000000000000000020000002000000200000000000000000000000200,
              0x0000000000000002000000200000020000000000000200000000000002000000,
              0x0000000000000000000002000020000000000000000000000200000002000000,
              0x0000000000000000000000002002000000200000000000000000000200000000,
              0x0000000020002000000000200000000000000000000000000000022000000000,
              0x0000200000000000002020000000000000000000000000000002000000002000
            ]))
      (packedWordAppend 4428
        (packedWordAppend 2216
          freelyPackedNat%[
              0x20000000200000000000000000000000,
              0x0000000000000000020000000000000000000020000002000000000000000000,
              0x0020000000000000200000000000000000002200000000000000000000000000,
              0x0202000000000000000000000000020000200000000200000000000002000000,
              0x0200000000000000000000000000000020000000000000000000000000000002,
              0x0000002000000000000020000000000000000000000000002000000000000000,
              0x0000000000000000000000000020000000000000000000020000002000020000,
              0x0000200000000000000000000020000000000000000000000000020000000000,
              0x0002000000200000000000002000000000000000000000000000200200000000
            ]
          freelyPackedNat%[
              0x200000000000020000000200000000000,
              0x0000000002000000000000000000000000000000002000000000000000000000,
              0x0000000022000000000000000000000000002000200000000020000000000000,
              0x0000000200000020000000000000000000000020000000000000000000000002,
              0x0000022000000000000000000000000000202000000000000000000000000020,
              0x0002000000000000000200000000000000200000000000000000000000000000,
              0x0200000000000000000000000000000020000002000000000000000000000002,
              0x0002000000200000020000002000002200000000000000000000000000020200,
              0x0000000000000000000000020000202000000000000000000000000000220000
            ])
        (packedWordAppend 2212
          freelyPackedNat%[
              0x2000000000200000,
              0x0000000020000002000000000000020000000000000000200020000000000000,
              0x2000000000000200000000000000000000000000002020000000000020000002,
              0x0000000000020200000000000000000000000000002000000000000000000000,
              0x0000000002000000000200000000000000000000200000000000000000000000,
              0x0000000200000000000000000000000000000022000000000000000000002000,
              0x0002020000000000000000000000000000002000000000000000000000020000,
              0x0002000000000000000000020000002000200000000000000000000000000000,
              0x0200000020000000000000000000000020000000000000000020000000000002
            ]
          freelyPackedNat%[
              0x20000000000000000000000000002020000000000,
              0x0000000000000002000020000000020000000000000000000002000002000000,
              0x2000000000000000002000000000200000000000000000000200000020000000,
              0x0000000000000200200020000000000000200000000000020000000000000000,
              0x0000020000002020000000000000000000000000200002020000000000000000,
              0x0000200000002000000000000000000000000000000200200000020000002000,
              0x0000000000200000020000000000000200000020020000000000000000020000,
              0x0000000022000000200000020000000000000202000020000002000000000000,
              0x0200002020000002000000000000000000000200000000000000000000000000
            ])))
    (packedWordAppend 8860
      (packedWordAppend 4428
        (packedWordAppend 2216
          freelyPackedNat%[
              0x20020000000000000200000000000002000000,
              0x0000000000000000000000002000000000020000002000000200000220000000,
              0x0000002000000200000020200000000000000000000000000000020000000000,
              0x0000020000002000000020000000000002000000200000000002002000000000,
              0x0000000000000000002000000000000000000002000000200200020000002000,
              0x0002000000000000200000002000000000000000000002020000000000000000,
              0x0020000000000020200000020000000000000200000022000000000000000000,
              0x0000000000002000000000200000000000002000000200000000000000000000,
              0x2000000200200000000002000000200000020000022000000000000020000000
            ]
          freelyPackedNat%[
              0x202000002000000000000200000000000202,
              0x0000002000000000000000000000200000000000000000000000000200020000,
              0x0000020000000000000000000020000000000000000000000000000002000000,
              0x0000000000020000000000002200000000000000000000000000020200002000,
              0x0000000000000000000000200000000000000000000002000000020000000000,
              0x0000000000000000200020000000002000000000000000000002000000000000,
              0x0000000020000002002000200000000000002000000200000200000000000000,
              0x2000000000000020200000000000000000000000000000020200000020000000,
              0x0000000000000020000020000002000000000000000002000000000000000000
            ])
        (packedWordAppend 2212
          freelyPackedNat%[
              0x200000020000002000000000000020,
              0x0200020000000000000200000020000020000000000000000000000000000202,
              0x0000000000020000000000000200002020000000000000000000020000000200,
              0x0002000000000000000000000000200000000000000002000000000000020000,
              0x0000000002000000200000000020000000000000000020000000000002200000,
              0x0000000000000002000000202000000000002000000000000200000200000000,
              0x2000000000000000000000200000000000000000002000000000020020000000,
              0x0000000000000000000020000002000000000000000000000002000000000000,
              0x0000020000002000002200000000000000000000200000020200000000000200
            ]
          freelyPackedNat%[
              0x200002020000000000000000000020,
              0x0000202000002000000000000020000002000200000000020000000000000000,
              0x0000200000000000002000000000000020020000000000200000020000000000,
              0x0022000020200000020000002000000202000000000000000000000000000000,
              0x2020000000000000000000020000002200000200000000000002000000200020,
              0x0000000020000002000000000000020000002000000000000000000002002000,
              0x0000000000000020000002000002000200020000002000000200000020200002,
              0x0000000000000200000020000200000000000000000000002000000220000000,
              0x0000000000000000000000020000000002000000200000000000002000000200
            ]))
      (packedWordAppend 4428
        (packedWordAppend 2216
          freelyPackedNat%[
              0x20000000000000200200000000000000000200,
              0x0000000000200000000000000200000020000002020000200000000000000000,
              0x0002000020002000000000000000000200000002000002000000200000000000,
              0x0020002002000000200000020000000000000200000000000000000000000000,
              0x0000200000000000000000200000000000020000000000000020020002000000,
              0x2020000200000000000000000000000002020000000000000000000020000002,
              0x2000002000000200000020000002000200000000020000000000200000000020,
              0x0000020000000000000200000000020002000000200000020000000000002000,
              0x0000200200020000002000000202002000000000000000000000020000202000
            ]
          freelyPackedNat%[
              0x200000000000002000000220000000000002000,
              0x0002000000000020000000002000000000000000000002000000000000000000,
              0x0020000000002000000000000000002000000000000200000002000000200000,
              0x0200000020200000000000200000020000000000020200000020000002000000,
              0x2000000020000000000000000000000000020002002000000200000000000000,
              0x0000002002000202000000000002000000000200020000000000000200000000,
              0x0020220000000000000200000020000002020000000000000000000000000200,
              0x0020000000020000202000000200000022000002000000020000220000002000,
              0x2000000000200000220000002000000200000020000002000000200000000020
            ])
        (packedWordAppend 2212
          freelyPackedNat%[
              0x200000020000002020022200000220000,
              0x0020000002000000202000000000002000000000002000000202000000000000,
              0x0000000020000022202000200000000020002202000200020020000202000020,
              0x2000000200000020020002000000220002220000002002000200000000000002,
              0x0000022000002200000020000202000000200000020200220220000020020022,
              0x0000000000202000000000000022000002000000020002020000000200000200,
              0x0202200022000000002000002200020000000002002000200000022000002202,
              0x0000002200200200020000002000000200000220000000000000200020020000,
              0x0020200002000000200200000000000000020200002020000022000202200002
            ]
          freelyPackedNat%[
              0x200000000000200000002002200200020000000,
              0x0220000022000002200000020200002002020220000020200002002020000000,
              0x2000002020000020000202200000020000002020000200000020200200000000,
              0x2000000200022000002202200020200000000020002000002220002000022002,
              0x0000202202000220220020002002200022200000020000002022020202000022,
              0x0200020022002022000200000020000022000022202000220020002000020222,
              0x0002202002220220202000022220020220002222200022220020022200002002,
              0x2002200002222002022022022202000220020220022202222200200022222202,
              0x0220220202202222202020222020022022222220220222222222020222eeeeee
            ])))

private theorem candidate27AlternateSparse815Via17794InitialValid (r : Fin 35588) :
    candidate27AlternateSparse815Via17794I r = true :=
  by
  apply
    ShiftMaskRow.initial_sparse_all (fun w ↦ (923 * w ^ 2 + 36) / 37) (by decide)
      candidate27AlternateSparse815Via17794Masks
      candidate27AlternateSparse815Via17794Active
      candidate27AlternateSparse815Via17794InitialCostWord
     candidate27AlternateSparse815Via17794ActiveWord (by decide +kernel)
      candidate27AlternateSparse815Via17794I _
      candidate27AlternateSparse815Via17794ActiveValid r
  intro v hv
  change
    candidate27AlternateSparse815Via17794Tail.cost v = 0 ∨
      candidate27AlternateSparse815Via17794Tail.cost v < v.val at hv
  unfold candidate27AlternateSparse815Via17794I
  apply List.all_eq_true.mpr
  intro j _
  exact BitPlane.chunkRangeCheck_empty hv

theorem candidate27AlternateSparse815Via17794_universal_of_comp {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 815).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    matrixQuadraticEqCheck_sound (A := oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 815)
      (B :=
      oneTwoFiveNeighborTwentySevenUpgradeMatrix
        candidate27AlternateSparse815Via17794Code)
      (by decide +kernel)
  apply
    candidate27AlternateSparse815Via17794Tail.universal_of_bitplane_chunks_comp (width :=
      4096) (by decide) candidate27AlternateSparse815Via17794C (by decide +kernel)
      candidate27AlternateSparse815Via17794B candidate27AlternateSparse815Via17794Step
      (by decide) candidate27AlternateSparse815Via17794Checked
      candidate27AlternateSparse815Via17794Which
      candidate27AlternateSparse815Via17794Start _ _ hc f (hf.trans he)
  · intro r j hj
    exact
      List.all_eq_true.mp (candidate27AlternateSparse815Via17794InitialValid r) j
        (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  · intro b e he
    have h : (candidate27AlternateSparse815Via17794B b).exceptions = [] := by
      fin_cases b <;> rfl
    rw [h] at he
    contradiction

end Freely290
