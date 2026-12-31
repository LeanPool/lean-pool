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
public import LeanPool.Freely290.SharedBinaryWindowBasisR512
public import LeanPool.Freely290.SplitPrimeBinaryWindow
public import LeanPool.Freely290.ShiftMaskWindowBound

/-! # Candidate 27 alternative mask 862 via 17794

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

private def candidate27AlternativeMask862Via17794Code :
    OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (7, 14, 28)
private def candidate27AlternativeMask862Via17794Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix
        candidate27AlternativeMask862Via17794Code)
      35588 :=
  candidate27OrdinaryOption candidate27RadicalWord35588D17794D4Criterion (by decide) 975
    (by
      intro t w y hy
      exact
        candidate27_represents_of_even_adjugate_coset
          candidate27AlternativeMask862Via17794Code (d := 975) (by decide +kernel)
          (by decide +kernel) w y hy)

/-- Chunk 0 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk0 : ℕ :=
  packedWordAppend 8896
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xeeccccceccccccccccccccececccccceccccecccccccc,
                  0xccccccceccececcccceeccccececcccceccccceccccccccccecccecccccceccc,
                  0xccccececccecccccccccccceccccccecccccceccceccceececcecccecccccccc,
                  0xcceeccccccccccceccccccecccccccccceccccccccceeccccccccccccccecccc,
                  0xeeececccccccccccececcccecccccccceccccecccceeccecceeecccccecccccc,
                  0xecccccccececceeccecccccccccccccccccccccccecccccccecccccecccccccc,
                  0xecccccccccccccccecccccccccceeccccccccecceccccccccccccccccccccccc,
                  0xcccceecccccceeccccccccccccccceccccccecccccccccccccccccccccccccec,
                  0xcccccccccceecccccccccccccccccccccececcceccccccccceccccececcccccc
                ]
              freelyPackedNat%[
                  0xccceccecceeccecceccccccccccccccecccccccececc,
                  0xeccccccccecccceccccccececccceccccccccccccccccccccceecccccccccccc,
                  0xccccccceccccccccccccceececcccccccccccccccececcccecccccceecccccce,
                  0xcccccecccccccccceccceccecccccccccccccecccecccccccccecccccccccecc,
                  0xccccccccecccceccccecececcccccccccceccccecccecccccccccccccccccccc,
                  0xecccecccccceccccccecccccccecccceeccecccccccccceccccccceccccccccc,
                  0xcccceccccecececcceeccccccccccccecccccccccccceeccccccecceccccccec,
                  0xcccccccceccccccecccccceccccccecececccccceccccccecccccccccccccccc,
                  0xeccceccececcccccccccccccccccceccccccccccccccecccccceccccceeccccc
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xccceccccececcccccccccccceccecccccceeecccccec,
                  0xcccccecccccccccccccccceccecccccccecccccccececccccccccceccccceccc,
                  0xecccccccccecccccccecceccccccccceccccccceeccccecccecccccccccecccc,
                  0xcccccccccceccccceeeccccccccccccccccccceececccccccccccccecccceccc,
                  0xccccceccccccccceeccccccccccccccccccceecccccccecccccccceccccccecc,
                  0xcccceccceccccceeccecceecccccccccccccccccccccececcecccecceccccccc,
                  0xeccccceccceccececcccccccccccccceccceccccceccccccceccccccccccccee,
                  0xeccccccccecccecceccccccccccccccccecccccceeccecceeecccccccccccccc,
                  0xccccccececcccccccccccceccccecccccccccccccccccceeccccccccccccccec
                ]
              freelyPackedNat%[
                  0xcccceececccceccccccccccccceccccccccecccceccc,
                  0xcecccccccccccccceccccccecccccccecccccccccccececccccccccccccececc,
                  0xccecccccccccccececcccceecccceccccccceccccccecccccccecccccecceccc,
                  0xecceccccccccccccccccecccccceeccecceccccccecccecccccceccccececccc,
                  0xccccccccccccecccccccceccccccccccccccccccccccccccceccccceecccccce,
                  0xccccccececcccccecccccceccccecccccccceccececccccecccccceccccccccc,
                  0xccceecccccccecccceeccccccccceccccecccccecccccecccecccecccccecccc,
                  0xccccccecccecccccececccccccccccceccccccccccccececccceccccccccccec,
                  0xcceccccceccccccccccccccceccccccccccccccceccceecccccceccccccccccc
                ]))
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xeccccccccccecccceccccceccccccecccccccececcec,
                  0xccecccccceccccececcceccccceecccccceccccccccccccccececccecceccece,
                  0xcccceccccccccecccceccccccccecccceccccccccccccccccccccceccccccecc,
                  0xccccceccccceececcccccecccccccccccecccccccccccecccccceeececcecccc,
                  0xcccccccccceccccccccccccecccecccecccccccececcccccccceecccccccccec,
                  0xccccccccecececcceeccccccececcecccccccccccccccccecceccccccecccccc,
                  0xccccccccecccccccecccccecccccccecccceeccccccccceccccecccccceccccc,
                  0xcccecccceccccecccccccecccccceccccceecccccccececceecceccccccccccc,
                  0xeccccccccccceeccecceecceccecccccccccceccceececccccccccecccccccee
                ]
              freelyPackedNat%[
                  0xccccccccecccccccccecccccccccceccccccccceeecc,
                  0xccceecccccceccccecececccccceccceececcccccccccccccccccccccccecccc,
                  0xcccecccccecccccecccccccccccccecccecccccccccccecccccccccccceccccc,
                  0xeccccccccccccccccccccceeccccccececceccccccccccccceccccccecccccce,
                  0xcccccccccceccccccccccccccccceecccccccccccecccecccccccccccececccc,
                  0xcccccccccccccccccccccecccceeeccccceccccccccccccccececcccccecccec,
                  0xcecccccceccceccccccecccccceccccccccccccecccecccceccccecccccceccc,
                  0xcccccecccccccccccececcccccccccccccccccceccccccecccccceeccccccecc,
                  0xcceecceccccccccccceccccccccccccccceccececccceccceccccccccccecccc
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xccccccccccccecceeccccccccceccccccccccecccccc,
                  0xcccecccccccccecccccccceccccccececcecececccccccccceecccceccceccec,
                  0xeccccccccccccccccccccccccceecccccccecccccccccccecececcccccccccee,
                  0xcccccceccccccccccceccccccceccecccecccccceccccccecccccccccecccccc,
                  0xcccccccccccccccccceccccceecceccecccecccccccccccececcccccccceccce,
                  0xcceccccccccecccccccccccecccccccccccccccccccccecccccceecccccceccc,
                  0xccceccccccccecccccceccceccecccceccccccccccccccccccccececceeccccc,
                  0xccccccceecccccccececcecccccccecccccccececccecccccecccccccecceccc,
                  0xccccccececcccceececceccceccccccccccceccccecccccceccccccecccccccc
                ]
              freelyPackedNat%[
                  0xccecccccccccceecccccccccccccccccceeecccccccc,
                  0xecccccccccccccccccccceccccecccceeececcceecccccccccccecccccccccce,
                  0xcccecceccceccecccceccccceccccccecccccccccecceccccccececccccecccc,
                  0xcecececceccccccceeccccecccecccceccccecccccccccceccceccccceeecccc,
                  0xceeccccccccccccccccccccccccccccccccccccccccccceccecccccccccceccc,
                  0xeeccccccccccceccccccccecccccccceccccccccccccccccccccccccccccccee,
                  0xccecccccccccccececcccececccccceccccccccccecccccecccccccccccccccc,
                  0xccccccccecccecccccececcccceccccccceccccececccccccccccccececcccec,
                  0xcccccccccccccccccceccccceeeccccceccccceecccccccccccceccccccccccc
                ]))

/-- Chunk 1 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk1 : ℕ :=
  packedWordAppend 8896
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xcccccceccceccccceccceccccccecccccccccccccccc,
                  0xcccceccececccccccccccccccccceccccccccccccccccccccccccecccecccccc,
                  0xceccccccecccccccccccceececccccceccceecccccccccccccccccccceccccee,
                  0xcceccececcccceccccceccccccccecccccecccccccccecccceccccccccccccec,
                  0xceccceccccceccccccccececccecceccccccccceccccccccccccceccceccecec,
                  0xcccecccccccccceccceccccccccccccccccccccceccccccececccccccccceccc,
                  0xccccccccccccccccececcccceecccccceccccccccccccccccccccececceeccec,
                  0xccecccccccccccccecccccccccecceecceccecccccceccccccccececcececccc,
                  0xcccccccccecccccccccccecccccccccccccccccccccecccccceecccccecccccc
                ]
              freelyPackedNat%[
                  0xccccccececcccccccccccecceccccecccccccceccccc,
                  0xccccceececccccccccccccccceecccccccececcccccccccecccccccccecccccc,
                  0xccceecceccceccccccccccccecececccccceccccececceccccccceeccccccccc,
                  0xcccccccccccccccccccceccccccccceecccccccecccccceccccceeccccccccec,
                  0xcceeccccccccccccccceccccccccceeeccccceeccccceccccccccccccccecccc,
                  0xecccccccecceccccececccccccccccccecccecceccccccccceccceccceeccccc,
                  0xcececccccccccceccccccccceccccecccceccccccccccccccccccccececccccc,
                  0xcccccccecccceeccecccccccccceccccccccccccccccecceccccccececccceec,
                  0xcccccccccccecccccccceccccecccecccecccccccccccccecccccceccccceecc
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xccccccccccecccecccccccccececcccecccccccecccc,
                  0xcecccecceccccccccccccccccceccccccccceccccccceecccccceccccccccccc,
                  0xcccccccccccecccceccccccccecccceccccccececcececcccccccccccecccccc,
                  0xcccecceecccccceccccccccccccccccccceecceccecccccceccccccecececccc,
                  0xeccccccecccceccccccceeccccecccccccccccccccccccccccccccceccccceec,
                  0xccccccccccccceccccecccccccccceccceececcccccccccccceccccecccccccc,
                  0xccceccccccceccccccccccccccccccceeccccccccceccccecccccecccccceccc,
                  0xcccccceccecccccccccceccceececceccceccecccccccecccccccccccccceccc,
                  0xceccccccccccccccecccccececcccccecccccceccccecececccccccccccccccc
                ]
              freelyPackedNat%[
                  0xccccccccccccccececcccceececceeccccccccccccec,
                  0xcccccccccccceecceccceccecccccceccccccccccecceccccccccceccccccece,
                  0xccccccececcccccccceccccccccccccccccccccececccccccccccccccecccccc,
                  0xccccccccccceeccccccccccceeeccccccccccccecccccccecccccccceccececc,
                  0xcceecccccececcccccccccccecccccccececcceccccccccccccccccecccecccc,
                  0xceecccccceccecceccccccccccccccceccccecccccceccccccceeccccecccecc,
                  0xcccccccccccccccccccccccccccceeecccccceccccccccccceeccccccccceccc,
                  0xcecccccceccccccccccccceccccecececccccccccceccccceeccccccceccccce,
                  0xccccccecccccccececccecccccecccccceeccccceccccccececcccceeccccece
                ]))
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xceccccccccccccccccccccecccccccccecccccccccce,
                  0xcccecccccccccccccceccccccccccceeccecccccceccccccecccccccccccccec,
                  0xccccccccecccecceeecccccccccccccccccccccccccccccecccccccccccececc,
                  0xceccccccccceccecccecccccccccccececccecceccececcccccccccccecccccc,
                  0xccceccecccccceccccccccccccccccccccececcccceecccccceccccceecccccc,
                  0xccccccecceccccccccccccccccccecccceeccecccccccccccccccceccccccccc,
                  0xcecceecceccccccecccccceccceccccccccccccecccecceccccccccececccccc,
                  0xcccecccccccccccccccecccceccceccccecccccccccccccccecccccccccceecc,
                  0xccceccccccceccccceccccccccccccccececccccccccccccccceccccccececec
                ]
              freelyPackedNat%[
                  0xcececccccecccccecccccccceccccecccccccecceccc,
                  0xcccccccecccccceccecceeccecccccccccececcccccccccceccceccecccccccc,
                  0xcccccccccecccceccccccccccccccceccceccccccceccccccccccccccccccccc,
                  0xcecccccccccceececcccecccccccceccececccccccceccceeccccceccccceecc,
                  0xcccccccccccecccccccccecccccceccccccccceecccccecccecceccccccccecc,
                  0xccccececcccecccceccccccceccccccccccccececccccccccccccccecccccccc,
                  0xcececccccccccccccccccceeececcccccecccccceccccecccccccccccecccccc,
                  0xeeecccccceccccccccccceecccccccccecccccccccceccecccceccccccccccce,
                  0xcccecccccceccccccccceccceccceeccccccccccccccccccccecccceccceccec
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xecccceccccccccccecccccccccceecccccceccccccec,
                  0xccceccccccccccecccecccccccecccccccceccecccccccccccccececcccccccc,
                  0xcceecccccccececcecccecccccceccccececccccccccecccecceeccccccccccc,
                  0xcccccccccecccccccccecccccccccceecccccccccccccecccceccccccccccecc,
                  0xceccccceecccccceecccccccccccceccccccccceccceccecccceccccccccccce,
                  0xceccccececcccceeccccccccccccecccccccccccccecceccceccccccceccccce,
                  0xccccceecceccccccccceccccccecccccccecceccecececcecccccccccccccccc,
                  0xcecccccccccecccccccccccccccccccccccccccceccccccccccccccecccccccc,
                  0xeccceecccccceccccccccecccccccccceececceecccccceccccccecccccccccc
                ]
              freelyPackedNat%[
                  0xcccccceccceccecccceccccceccccceccceccecccccc,
                  0xcccccccecececcceeccccecccccccccccccceccccceccccccccecccceccccccc,
                  0xccccccccccccceccccccceccccccceccccecccecccccceccceececcccccccccc,
                  0xcceccececcccccececccccccccceccccccccccccccecccceecceccceccccccce,
                  0xceccccccccccccceccceccecceccccccececcccceccccccccccccccccccccecc,
                  0xccceccccccecccccceccccccccccccccecccccececcccceeccccccccccccecce,
                  0xcccccccccceecccccceccccccccecccccccccececccceccccccceccccceecccc,
                  0xcccccecccccceccceccecccccccccccccccceecccccccccecccccccccecccccc,
                  0xcccceccccecccceccccccceecccccccceccececcccccccccccccceccceccccce
                ]))

/-- Chunk 2 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk2 : ℕ :=
  packedWordAppend 8880
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20020000000002020000002020020002000000000002,
                  0x0000000000020000000000000000020000000000220000000000000000000220,
                  0x0000000200000000000000000000200002000022202000220000000000020000,
                  0x0000002000200200020020000200000200000020000000002000000000202000,
                  0x0000000020202002000000002000000002000020000000000000002000000000,
                  0x0220000022000000000000000000000000000000000000000000020020000000,
                  0x0002000220000000000020000000020000000020000000000000000000000000,
                  0x0000022002000000000002020000202000000200000000000000002000000000,
                  0x0000000000000002000000000002000002000000020000202000000000000020
                ]
              freelyPackedNat%[
                  0x2000020000000000000000000000000222000000000,
                  0x0022000000000000200000000000000000200000000020002000000200000000,
                  0x0000000000002002020000000000000000002000000000000000000000000200,
                  0x0200000002000000200000000000022020000002000220000000000000000000,
                  0x0200002000200202000000000002000000002000002000000000200002000000,
                  0x0000002002000000000000000000202000200200000000020000000000000200,
                  0x0200002000020000000000200020000000000000000000002000000202000000,
                  0x0000200000000000000000002020000022000000200000000000000000000202,
                  0x0022002000200000000000002000000000200200020000000002000000002020
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x202000000000000020000000000000000000000000,
                  0x0000000020000002200000200000000000020200000000000020020000200000,
                  0x0002000000000022020000000000000000220000000202000000000020000000,
                  0x0020000000002200200020000000000002020200000020000202002000000022,
                  0x0000000000000000000000000000020000000002200000002000000200000220,
                  0x0000000200022000000000000000200000000022200000220000020000000000,
                  0x0000200002000000020020000202000000000000020002002000000000200020,
                  0x0022000000202000000000020000000002000020000200000000000000000000,
                  0x2020000000000000200002200200000000002000000000000000020000000002
                ]
              freelyPackedNat%[
                  0x200002200000000000020000000020000200020002,
                  0x0000000000000200000000000022000000000000200020000000002020000200,
                  0x0000000000000002002000000000000000002000000000000000002200000020,
                  0x0000000000000000000002000020000000020000200000020200202000000000,
                  0x0002000000000200220000002000000000000000000000002002000000200000,
                  0x0202020000200000020000200000000200000000000000000000000000000000,
                  0x0000000020000000000000020000000000000002000220200000000000002000,
                  0x0200000000000200000002000000000000000000022000000000200002000002,
                  0x0000002000000000200200000000002000020200200020020000000200000000
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000000000000020200000020,
                  0x0000020000002020000000000000000000000000000000020000002020022000,
                  0x0000000002000000000000022002000200200000020000000000200200000000,
                  0x0000000020200000020200000000020000000000000000000020200000000000,
                  0x0000200000000000000000220000000000022200000000000020000000200000,
                  0x0002000020000200000020200000000000020000000202000200000000000000,
                  0x0020000000000200000000020000000000000000002000020000002000000002,
                  0x0000200020000000000000000000000000000000220000002000000000002200,
                  0x0000000200002000000200000000000002000020202000000000000000022000
                ]
              freelyPackedNat%[
                  0x200000200000020000000202000000000000000,
                  0x0200000020000002020000002000020202000000000000000000002000000000,
                  0x0000000000020002000000000000002000000000002200200000020000002000,
                  0x0000000000200000000020002002220000000000000000000000000000020000,
                  0x0000000202000200000000020020002000000000002020000002002020000000,
                  0x0000020000000002000000000000000000000000000000202000002200000020,
                  0x0000220000000000002002000000000000000000200002200200000000000000,
                  0x0020000000000200220020000002000000200020000000000002000200000000,
                  0x0002020000000002000000000000000200002000200002000000000000000200
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x22000002000000020000020000000000000,
                  0x0202000000000000000020000002020200202000000000002000000002000020,
                  0x0000002002000000000020000000002002200200000000020200000000000200,
                  0x0200200000000000000000200002000000000000000200020000000200000000,
                  0x0000000000000020000000000220200002000000002002020000000020002200,
                  0x0000000002200000000000002000000000200000020000000002000000200020,
                  0x0200000000200000020200002000020000000200000000000000200000000000,
                  0x0000200000000020200000000000000000002202000000200000020000200000,
                  0x0000000000000222000000200000000000220000000002000000000020020000
                ]
              freelyPackedNat%[
                  0x2000000000002000200000020000000002000200022,
                  0x0000000000000000000020000000020000200002000000000020000000000220,
                  0x0000020000002000000000000000200020000000200000000200000000000000,
                  0x0020200000000000220000000202002000200000020000202000000000000020,
                  0x0220000000000000000000020000000002000000000022000000000000020000,
                  0x2000000000020000000002200000022000000000000200000000020002002000,
                  0x0200000000000202000020200000220000000000002000000000000020020002,
                  0x0000000200000000000020020000000002000000200000000002002020200200,
                  0x0000000000000002000000000000000000000000000000000000002000000000
                ]))

/-- Chunk 3 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk3 : ℕ :=
  packedWordAppend 8880
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000200022000000200000000200000000,
                  0x0002020022000000200000020000000000000000200020020000200000000000,
                  0x2000200200000000000002020200002000020000000000000000000000000000,
                  0x0200000000000000000000000000000000020000000200002000200000020002,
                  0x2020000000000000200002000000202000000000020000000000000020000220,
                  0x0200020000000202000000000000020000002002000000202000002000000000,
                  0x0000000000000000000000002000000200000000000000000000002000002200,
                  0x0000000000200200000000002200000020000000020000000002020000200000,
                  0x0000000022000000000200000020002002000000000000000002000000000200
                ]
              freelyPackedNat%[
                  0x200000000002000020000200000002200000,
                  0x0002002020000000000000002000000000222000002000000000000002020000,
                  0x0020000200000000000000020020200000020000202000000000002000000000,
                  0x0200020000002000000020200020000000000002000000000000020002000020,
                  0x2002000200000000002200000000000000000000000000000200000000022000,
                  0x0000000000020000222020000000000020200002000000002000020000200020,
                  0x0222000002000000200000002020022002000000000000000000000002000000,
                  0x0000000000000000200000000000000020000000000220000000020000000000,
                  0x0000000000000000000022000000220000000000000002000000200000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000022000000000000000,
                  0x0000002020002000000000200002020000000000000200200020020000000000,
                  0x0000200000002020020000000020000200000020200002000000000000000000,
                  0x0002200000000000000000002000000000000022020000000000000000202000,
                  0x0200000022000000000000200000000002000200200000000000002000200000,
                  0x0000200000000020000000000200002000020202000000000002000020002000,
                  0x0000000000000000020002000000200000020000000200000200200000000002,
                  0x0000000200000000000002000020202000220000000000002000000000000220,
                  0x0000020020000002000000000200000020000002000000202020000002000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000002000020000000000000000,
                  0x0002000000000000002000000200000220000000020000202000000000000020,
                  0x0200000022200000200000020000000000000000200200000002000000020200,
                  0x0000000000000020002000000000200000002002000000000200000000200000,
                  0x0002000000000200000000000000000000022000000000000000000022020000,
                  0x0000000002000020000000020000000002200000000000000000002200000002,
                  0x0000000020000002000000200000000020002002200000000000000000000020,
                  0x2002000200200000000000002000200202000000000000000200000000000000,
                  0x0002000000000000022000000002000200200000000000000000000000200020
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x222000000000000000000002020000000000000200,
                  0x0020000000000000000002200000000000000200000220200002000000000000,
                  0x0200000000200002000020000000000000020000002000000020000000000000,
                  0x2000000000000020200002000000000000020000002000020000000200000020,
                  0x0000002000002002000200200000000000000000000000200020000000002000,
                  0x2000000200002020000000000000000000000000200000000000000000000000,
                  0x0000200000220000002000000202000000200000020000200000000200202000,
                  0x0020000002000000000000220000000200002200000000020000200000000000,
                  0x0000200000000000000000000200000000020200000000000020000000000002
                ]
              freelyPackedNat%[
                  0x200000000000000020000000002000000000000000,
                  0x2000000000000000200022000000200000000000200000000002000020000020,
                  0x0000020000000202002000200000020000202000000000220000002000000000,
                  0x0000020200000020020200002000000002000020000000020000000000000000,
                  0x0000000000200000020000000200000220200000020000000000020000000000,
                  0x0200000020202002000000000000002000000000000200020002000000020200,
                  0x0000000220000000002000000000202020002200000020200200000000000000,
                  0x0002002000000200000000000000200000002000002000000020000220000000,
                  0x0020000200000020000000020000200002000000020000000000002200000002
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200220020000000000020000000000020002002000,
                  0x2002000000000020002202000000000200000002200000000200000000020000,
                  0x0000002000000000222000002200000020000202020000002000220200000000,
                  0x0000000000000000200000002000000000002000000000000020002000000000,
                  0x0020000000000000000002000000000000000000000220000002020020000000,
                  0x0000002000000000000020000000000200000000000000000220000000000000,
                  0x0020000000000020200000000000000000000000002000022200000200000000,
                  0x0000002020000002000200200000020002000000200000020000000000002000,
                  0x2000020000200000020000000020000000000000200000000000000000002000
                ]
              freelyPackedNat%[
                  0x2000000220000002000002002000000000002000,
                  0x0000000000002000020000200020000000000200000000000000002002200000,
                  0x0000200000000002000000000200000000020000000020000002020020202000,
                  0x0000000020000200020020200000000000000000000000000200000002000000,
                  0x0000020202000000000022000000200000000000000000002002000200000020,
                  0x0000020000000002000000000000000000000000000000000020020002000000,
                  0x0000020200000000020002002000000002000000000002000000000000000000,
                  0x0002000000220000002000000200000000200000020002002000020000000000,
                  0x0000000000202002200000000000022000000020200200000002000000020200
                ]))

/-- Chunk 4 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk4 : ℕ :=
  packedWordAppend 8892
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x22000020000000000000200000000000000200000022,
                  0x0000000000000000000200000000000000002000020000000000000000002200,
                  0x0000000000000000002000000000000000020000000000000000020000022000,
                  0x0022000000000000000000000200000000200200000002000002000000000000,
                  0x0000000000000000200000000000002000000000000020000000002000200200,
                  0x0000000000000020000002200200222000000000000000000000020000000000,
                  0x0002000020000000000000000002200000000000000200000220200002000000,
                  0x0000000200000000000002000020000000000000020000002000000020000000,
                  0x0000200000000000000020200002000000000002020000022000020000000200
                ]
              freelyPackedNat%[
                  0x2000000000000020020002002000000000000000,
                  0x0200000022000002000000200020000002000020200000000000000000000000,
                  0x0020000000000000000000000000002000002000000000000000020000002000,
                  0x0002000020000000020020200000200000020000000000000200000000000022,
                  0x0000000000000000000020000020000000200000200000000000000200000002,
                  0x0000000000002000000000000200000020000000000000020000020000000000,
                  0x0000000000000000000002000220000002000000000002000000000020000200,
                  0x0002000000200000000020020000000000200002000002000002200000020000,
                  0x0000000000200000200000202000020000000020000000000000200002000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000002000000000000022020000,
                  0x0020000000000020000000000020000002220000200000000000000200000000,
                  0x0000200020002000000020000000000022000000000000000000000002000220,
                  0x0000020200000000000000000000000200000020000000000000020000000200,
                  0x0002000000000000220000000002000000000002000000000000020000200000,
                  0x0020000002000000200000002020022002000000000000000000000002200000,
                  0x2200200200000000002000220000000000000000000220000000000000000002,
                  0x0000000000000000000002200000200000000000000000000000200022020000,
                  0x0000000000000000000020000000200000200000200000000000002000000000
                ]
              freelyPackedNat%[
                  0x2000000000000200000200000000000000000,
                  0x0000220000002020020000000000000200000020000002000000000000000000,
                  0x0000000000200000000000000002000000000002020000000000000000000000,
                  0x0002000022200000200000000000000002000000200020020000000000200000,
                  0x0200000020000000000000000000002000020000002000000002000000000002,
                  0x0200000000000000000002000000200000020000000200002200200000000000,
                  0x0000000000000000000202000020000000000000020000000000000000200220,
                  0x0000000020000000000200000000000000000002000000000000000202000020,
                  0x2000000000022000020000000020000000000000000000000000020000000000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20200000000000022000000200000000000,
                  0x2000000020000002000000200000020000000002000000000000000000000000,
                  0x2000002200000200020000000000000000000000000002000000000002000000,
                  0x0000020000000000000000000002000000220000000000000000000000200000,
                  0x0200020020000200000000000000000000200002200000000000022000000020,
                  0x2002000000020000000200000200000200000002000000000000000000002202,
                  0x0020002000000000002000020000000000000200000000000000000000022000,
                  0x0000000000000000220000000020000000000000000000000000200002220000,
                  0x0220000000000000000000000200020020002000000020000020000002000000
                ]
              freelyPackedNat%[
                  0x20000002000000020000020202000000000022,
                  0x0000200000000000002000000000000002000000220000022000000000000000,
                  0x0000000000000000000000000000200200000000000000220000000000000000,
                  0x0000200000000200000000000000000000000000000022002000000000000020,
                  0x0002020000002000000000020000000000000000000000000000000000200000,
                  0x2020000020000000200000000000000000000202000020000000000000000000,
                  0x2000002220000020000022000000000000200000000000000000000020000020,
                  0x0000000002000000000000000000002000020000000000000000002000000000,
                  0x0000000000000000000200000002000000000000000000022020000002000220
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000022002002020000020000,
                  0x0200000000000000200000000000000000000000000020000002000002000000,
                  0x0020200020000000000002000000000000000000000000000200000000000000,
                  0x2000000000000000000000200000020200000000002000000000000000000020,
                  0x2000002200000020000000000000000000020200220000002000000000000020,
                  0x0000000000022000002000000200000000202000020000000000000200000000,
                  0x0000000000000000000000000200000022000002000000000000200000000000,
                  0x0002002000020000000020000000000220000000000000000000200000002020,
                  0x0000000002000000000000000000022000000200000000000000002000000000
                ]
              freelyPackedNat%[
                  0x20200200000002200000000000000000000000000,
                  0x0000000000000220000000200000000000022000000002000200000000000000,
                  0x0000000000002220000022000002000000000000000000020000000200200000,
                  0x0000000000000000000200000000000000002000220000002020000000000200,
                  0x0000000000002000020000000000000000000000200000000000002000022000,
                  0x0000000000200000000000000000002000000202000022000000000000000000,
                  0x0002000020000000200000000000002000000200000220000000000002000000,
                  0x0000000202000020000000200000000000020000000000000000000000000000,
                  0x0000000220000002000000000000000000000020000200000000200002000000
                ]))

/-- Chunk 5 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk5 : ℕ :=
  packedWordAppend 8892
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20200202000000000000200000000020022000000200,
                  0x0000000000000000022000002000000200000020202000020000002000020000,
                  0x0002200000000000000000000000000000000020000022000000000000000000,
                  0x0200000000002000200200000000000002000020000000000020000000200000,
                  0x0000000000000022000000000200002000002000000200000000020020000000,
                  0x0000000220000200020000000000200000000000000200002000000000000002,
                  0x0000020200000000000002000020200000000000000000000000000000000202,
                  0x0000022020022000000000000200000000000002200200020000000000000000,
                  0x0000200000000000020000000020000002000000000002000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000220000,
                  0x0000000022000000000000200000002000000000002020000220000020200000,
                  0x0000000200000002020002000000000000000000002000002200000020020020,
                  0x0000000000000020000200000000000000220000200000000000000000000000,
                  0x0000000000002200000020000000000022000000000200002000000200000000,
                  0x0000020000202000000000000200000220000000200000200000020000000200,
                  0x0002000002000000220000020000000000000022000020202000000000000000,
                  0x0000000000000002000000000020002000000000000000000000000000200200,
                  0x0000200000020000000000000000000000020002002220000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000002000000000200200,
                  0x0200000000000200000200200002000000000000200000000000000000002000,
                  0x0000000000000000000200000220000002000002000000000000020020000000,
                  0x0000000000020000220020000000000000000200000000002002200000000000,
                  0x0000000002000000000000200020020000000020000000000020000000000000,
                  0x0020000000000000000000000000000000000000000220000020000000200000,
                  0x2000000000000002020000000000000000200000020200002020000020000020,
                  0x0000000000002000000020000000000000200000020020022000000000000200,
                  0x0000000000000002000000000000000000000000000000000000000002000200
                ]
              freelyPackedNat%[
                  0x20000000000000000000000200000000002002,
                  0x0000200000000200202000000002000220000020000002000000000000020000,
                  0x0000000000000000000000220000020002002000000002000000200000020000,
                  0x0000000020000000000000000000000000000000000000000202000000000000,
                  0x0000000200000000020000002000020000000000020000002220000002000000,
                  0x0000022000000000200000000002000000000000000000020000000000000000,
                  0x0000200020002200000000000000000000200000000000200000020000000000,
                  0x0000000000022000000200000000000000000000002000200000002000000002,
                  0x0020000000000000202000000000000200000000020020000000000000000000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200020022000000000000000000002000000,
                  0x0002000000000022000000000000000000200000000000000200000220000002,
                  0x2000000000000200000000020002002000020000000000020200002020000022,
                  0x0000000000002000000000000020000002000000000000020000022000000000,
                  0x0002000000200000002000000020200200000000000000000000000000020000,
                  0x0000000000000000000000002000000000000002000000002000200000002000,
                  0x0000020000000000220200220000002000000200000000000000000000200200,
                  0x0000000020000020000002000000000000020200000220000000000000000000,
                  0x2000000000000002000020000000000000000000020000000200000000000020
                ]
              freelyPackedNat%[
                  0x20002002000000000000020020200000020,
                  0x2000000000020000000000000020000220000002000000000200000000000000,
                  0x0002000002000000002000002000000000000000000002000002000000200000,
                  0x0200000000000000200000202000002000000000000020000000000000200000,
                  0x0020000000000000000002020000200000002000000200000000020000000000,
                  0x2000000000000000000022000000000000000000020000000000000002000000,
                  0x0000002200000000200000000000000000000000020000002200000200000000,
                  0x0000002000000002000000000000000000002002020000022000020200000200,
                  0x0000000000000020002000000200000002020002000000000000200000020000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2202002000200000000002200000000000,
                  0x0000000200000000000000000000220000000000000020000020000000000000,
                  0x0002000020000000000000200002200000222000002000000200000002020022,
                  0x0020000000000000000000000020000000200000200000000000000000000000,
                  0x0200000000002200000000200200000000000000000000000000002000000200,
                  0x0000000000000000000002000000000000000000000000020000000000022000,
                  0x0000000000000000000020002000000000200000000000000000200000220020,
                  0x0200000000000000200000002020000000000020000200000020200002000000,
                  0x0000000000000002200000000000000000002000000000000022020000000000
                ]
              freelyPackedNat%[
                  0x2020000200000022000000200000200000000,
                  0x0020002000000000000000020002000000000000000000020000000000000002,
                  0x0000002020000000000020000000000000000000000000000000002000000200,
                  0x0000200000002000002002000000000020000000200000000000002000020200,
                  0x0002200000000000020000000000002200000020020000000000000000200000,
                  0x0200000020000000000200000020000002000000000000000000002000020000,
                  0x0000000000000002000000000000002000000000000200000000020000002000,
                  0x0000000000000200000022200000200000020000000000000000200200000002,
                  0x0000000200000000000020000020000000000000000000002000000000000000
                ]))

/-- Chunk 6 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk6 : ℕ :=
  packedWordAppend 8876
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2200000000200000000000000000000000020000022,
                  0x2000000000000000000020000000000000000000002000000000000000000220,
                  0x0000000000000000002200000002000000000000000000000000000000002200,
                  0x2000200000000000000000000000000200000000000000200000200020020200,
                  0x0000000000000200000000020000000000000000000020200000000000020000,
                  0x0000000000000000000000220020022200000000000000000000200000000000,
                  0x0000000002000000000000000000220000000000000000000020020000000000,
                  0x0000000000000000020000200000000000000000002000000200000000000000,
                  0x0000020000000000000002020000000000000000002000000200002000000020
                ]
              freelyPackedNat%[
                  0x200000200000020000000000000000,
                  0x0000000000020000020000002000000000000000202000000000000000020000,
                  0x0000200000000000000000000000000000000020000000200000000000000000,
                  0x0000000000000000000200202000002000000000000000000000000000020000,
                  0x2200000000020000200000000000000020002000002000000000020002000002,
                  0x0200000000000020000000000000020000000000000002000200000200000000,
                  0x0000000200000000000000000002000000020000000000020000000000200000,
                  0x0000020000002000000020000200000000002000020200000000022000000200,
                  0x0000000000000020002000002000000000000000000000000000002000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000020000022020,
                  0x0000000000000000020000000000000000002220200200000000000000200000,
                  0x0000000200000002000000020000000000022000000000000000000020000000,
                  0x2000000020000000000000000000000200000000000000000000000000000000,
                  0x0000000000000020000220000000000000020000000000000002000020000200,
                  0x0000000000002000000000000002000022000000000000002000000000000200,
                  0x0002200000200000000002000200200000000000000000200000000020000000,
                  0x0020000000000200000000022000000200000002000020000000000000022020,
                  0x0000000000000000000000000000000000000200000000000000000002000000
                ]
              freelyPackedNat%[
                  0x2000000000000200000200000000000000,
                  0x0000000220000002000000000000000000000000000000002000000000020000,
                  0x0000000000000200000000000020000000000000002020000000000000000000,
                  0x0000000000022000000200000000000000200000000000000020000002000000,
                  0x0000200000020000000000000000200002000020000000000000000000000000,
                  0x0000200000000000000000000000000200000002000000200002200200000000,
                  0x0000000000000000000000202000020002000000000020000000000000000000,
                  0x2200000000020000000000200000000000000000002000000000000000000002,
                  0x0000000000000020000020002000020000000000000000000000000220000000
                ]))
          (packedWordAppend 4436
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000200000000002000000020000000,
                  0x0000200000000002000000000020000002000000000200000000000000000000,
                  0x0000200000220000020000000000000002000000000002000000000000000200,
                  0x0000000002000000000000000000000200000020000000000000020000000000,
                  0x0000020002002000020000000000000000000000200000000000000000200000,
                  0x0020000200000000000000020200000000020000000200000000000000200000,
                  0x2200002000000000000000000000000000200000020000000000200000000002,
                  0x0000000000000000000220000000000000000000000000000000000000000220,
                  0x0200020000000000002000000000000002002000000200002000002000000200
                ]
              freelyPackedNat%[
                  0x200000000000000200000200000000000,
                  0x0002000000000200002000020000000000200000000022200000220000000000,
                  0x0000000000000000000000000000000000002000000000020002000000000000,
                  0x2000000002000000000000000000000000000000000000000220000000000000,
                  0x0200000020000000000000000000200000200000000000000000000000020000,
                  0x0000020000000200000002000020000000000000002020000200000000000000,
                  0x0000000000000200000200000020000000000002000000000000000000000200,
                  0x0002000000000000000000000000000000000020200000000000000000020000,
                  0x0000000000000000000020002000000000000000000000000000000200000020
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x20000000000000000000000000020002000020000,
                  0x0200000200000000200000200000000020000200000000000020000002000002,
                  0x0000000020200020000000000000000000000000000002002020000200000000,
                  0x0020002000000000000000000000200000020200000000002000000000000000,
                  0x0000200000002000000000000000000000000000020200220020000000000000,
                  0x0000000000000020002000002000000000000000200002000000000000000200,
                  0x0000000002000000000000000000000000000022000002000000000000200000,
                  0x0000000002000000020000000000000000000200200000000000000002200000,
                  0x0020000000000002000000000000000000022002000200000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000200000000000000000000,
                  0x0000000000200000000022000000000000002000000000000000200022000000,
                  0x0000000000000000000202000002200000200000000000000200002000000020,
                  0x0200002000000000000000000020000000000000000000020000000200000000,
                  0x0000200000000020000200002000000000000000000002000000000000000200,
                  0x0020002000000000020000000000000000200000000020200000200000000000,
                  0x0000000000200002000200000000000000000000000020000002000000000000,
                  0x0000200000000020200000000000020000020002002000000000000000002000,
                  0x0000002000000020000000200000000000000000000000000000000000000000
                ]))

/-- Chunk 7 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk7 : ℕ :=
  packedWordAppend 8876
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000020000000000000000000000200220,
                  0x0000020000000000000000000020020000000000000000000020000200000000,
                  0x0000000000022000020000000000000000000000000000200000220000000000,
                  0x0000200002000000000000002200000000000000000000200000000000000000,
                  0x0020000000000000000000220000000002000020000020000002000000000000,
                  0x0000000000000002202002000200000000002000000000000002000020000000,
                  0x0000000200000200000000000000020000202020000000000000000000000000,
                  0x0000000200000220200020000000000000000000000000022000000200200000,
                  0x0000000000002002000000000000000000200000020000000000020000000000
                ]
              freelyPackedNat%[
                  0x202000000000000000200000000000000,
                  0x0000000000000000200000000000000200000000000000002000000000020000,
                  0x0002000000000000000000002020002000000000000000000000000000200000,
                  0x0200000200000000000000000000200000000000000220000200020000000000,
                  0x0000000000000000000022000000020000000000022000000000000000000000,
                  0x0000000000000020000002020000000000200000200000000200000200000000,
                  0x0000002000000000000000000020000000000000000000020000020202000000,
                  0x0000000000000020000000002000000000020002000000000000000000000000,
                  0x0022000000000000000000000000000000000000000000002000200000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000200000,
                  0x0000200000000000000000000200020020020200000000000020000000002002,
                  0x0000002000000000000000000002000000000000000200000020000000000002,
                  0x0000000000000000000002000022002000000000000000000000000000000220,
                  0x0000000000000000000200000000000000000000000000002020000000002000,
                  0x0000000000000000020002000020000000000000002000000000020000000000,
                  0x0000200000200000000000000000000000000000000000000000020200002000,
                  0x0020000000000000020000200000000000000000000000000002000000200000,
                  0x0000000002000000000002000000200000000000000000200002000000000000
                ]
              freelyPackedNat%[
                  0x2000200000002000000000000000000000000000,
                  0x0000002000000000000000000020000000000200002000002000002000000000,
                  0x0000020000000000000000000000000002000000000200200000000000000020,
                  0x2000020000200000002000000000000202000000000000000200000000020000,
                  0x0000000000000000222000000000000000000002000000000002000000020000,
                  0x0002000000000002200000000000000000000200200002000000000002000200,
                  0x0000000000000000002000200000000000000000000000000000020020200000,
                  0x0000000000200000000002000000020000002000020000000000000020000000,
                  0x2000000000000000000000000000000000000000020000000200002000000000
                ]))
          (packedWordAppend 4436
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000002000200020000000000000000,
                  0x0000200000000000000000000200000000000000200000000000000020000000,
                  0x0022000000000000000000000000000000000020000000000000000000200000,
                  0x0202000000000000000000000000000000000200000000000000200000200000,
                  0x0200200000000000000000000000020000020200002000000000000000002000,
                  0x0000000000000000000000000000000000020000000000000000000000020002,
                  0x0000000200000000000000000000202000000000020000002000000000000000,
                  0x0000000000000200000200000200000000000000000000002020002200002000,
                  0x0000000000020000000000000020000200000000000000000000200000002000
                ]
              freelyPackedNat%[
                  0x200002000000000000002000000000000000000,
                  0x0202000000202000000000020000000000000020000220000002000000020000,
                  0x0000000000000002002000000000002000002000000000000000000002000000,
                  0x0000000000000000000000000000000000202000000200000000000000020000,
                  0x0000002200000020000000020000000000000000000000002000002200000000,
                  0x0000000000002002000000000000000022000000000200000000020000000000,
                  0x0000000000200000002000000000200002000000000000000200000000022000,
                  0x0002000000000000000020000000000020000000000000000000000000000000,
                  0x0002000002000002000000000000002000000000000002000002000000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x220000200000000000000,
                  0x2000000000000000000000000000000200000000022000000000000002000022,
                  0x0000000000000000000000000000000000000000000020000000000200000000,
                  0x0000002020022000000000000000000000000000000000020000000000000020,
                  0x0000000000000000000000000220000000020020000000000000000000000000,
                  0x0022000000220000000000000002000000200000000000000000000000002000,
                  0x0000000022000000000000000000000200000200000000000000200000000000,
                  0x0200200020020000000000000000020000000000000000000000000000000000,
                  0x0200002000000000000000000000220000000000000000000000000000000002
                ]
              freelyPackedNat%[
                  0x200000000000000000000200000000000020000002,
                  0x0000020000000000000020000000000000000000020000000000000000000200,
                  0x0000000000000000002000200000000000000002000200000000000000000000,
                  0x2000000000020000000000000020000200020000000000200000000000000000,
                  0x0000000000020200002000000000000000000000000022000000200000000000,
                  0x0000000000000000000000200000020200000000000000000000000000000000,
                  0x2000200002000000000000000000020000000000000000000002000002000000,
                  0x0000000020000000000000002002000000000000002000000200000000000000,
                  0x0020020000000200000002000000000000200000000020000000002000000020
                ]))

/-- Chunk 8 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk8 : ℕ :=
  packedWordAppend 8888
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000200002000000000000000000000200000200,
                  0x0000000000000000000020000022020020000000000000000000000000002000,
                  0x0000000000000000000000000220000000000000000000000000000000000000,
                  0x0000000000000000002000020200000000000000000020000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000020000,
                  0x2000000000000020000000020000200000000000000200000202000000200000,
                  0x0000000000000000000000000000000000000000020000000000200022000000,
                  0x0000000000000020000000000000000000000000000000000000002000200000,
                  0x0000002020000200000000000000000000000002000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000002000000000000000200002020000000000,
                  0x0002000000200000000000000000000000002020000000000000000000000000,
                  0x0000000000000000000000200000200020000002000000000000000000002002,
                  0x0200000000000000000020000000000000000000000000000000000002000000,
                  0x2000000000000020000000000000200000000000000000000200002200000000,
                  0x0000020000000000000020000020000000000000020000000000000002000000,
                  0x0000000000000020000002000000000200000000000000000200200000020000,
                  0x0000002000000000000000000000000000000000020000000000000000000000,
                  0x0000000000200000020000002000000000000000000002000000000000200000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000020022002000000000000000000,
                  0x2020020200000000000000000000000002000000000000000000000000000020,
                  0x0000000000000000002000000000000000002000020000000000000000000020,
                  0x0000000000000000000000000020000000000000000000000000000000002002,
                  0x0000000000000000202020000000000020000200000000200000000000000000,
                  0x0000000000000000000000200000000200000020000000000000000000020000,
                  0x0000000000000000000002020000000000000000000000000002000000000000,
                  0x0000000000000000000000002000000000000000000002000020000002020000,
                  0x0000000000000000200000000000000000000000000000020200000000000002
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  0x0002020000000000000000002000000002000020000000200000000000000000,
                  0x0000000002000000000000000002000000000002000020000000000000000020,
                  0x0200000000000000000000000000020000000020000000000000000000000000,
                  0x0000200002000000000000020000002000020200000000000000000000000000,
                  0x0000000200000000000000000000200200200000000000000020200002000000,
                  0x2000020000000020000200000000000000000000000000000000002000000000,
                  0x0000000000020000000000200002020000000000000200002000000000000000,
                  0x0000000000000000000000000200000000000000000000000000020000000000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000002000220000000020020000000200000,
                  0x0000000000000000000000000000020000020200000020000000000020000000,
                  0x0000000000000000000000000000020000002000020000000000000000000000,
                  0x0000000002000200000000000000000000200200000000000000000000000002,
                  0x0200000000020000000000000000000020200000000000000000000000000000,
                  0x0000020000000000000200000000000000000000200000000000202000020000,
                  0x0000200000000000000000000200000200000000000000000000000000000000,
                  0x0000020000000000000000002000000000002000000000000020000000000000,
                  0x0000000000000000000002000000002000000000000000000000020000200000
                ]
              freelyPackedNat%[
                  0x200000000000002000020200000000000000000000,
                  0x0000000200000000000000000000000000200000200000022000000000000202,
                  0x0000022000020200000000000000000000002000000000000000000000000200,
                  0x0000000000002000000000000000000000020000000000000000000000000000,
                  0x0020002002000000000000000000000000000000000000000000020000020000,
                  0x0000020020000000000000002020002000002020000000000000000000000200,
                  0x2000000000000000000000000000202000002200000000000002000000000000,
                  0x0002000000000000000000200002000000000000000000000000000000000002,
                  0x0000000000000000200020000000000002000200000000000002000000000200
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  0x0000000000220000000000000200000000000000000000202000000000000000,
                  0x0000000020200002020000000000020000000020000200000000000000000000,
                  0x0000000000020022002000000000000000000000000000000200000000000000,
                  0x0002000020000000000000002000000000000000000000000000000000000000,
                  0x0000000200000020000000000020200000000000022000000000000000000000,
                  0x0000020000000000000000000000000002000002000200200000000000000020,
                  0x0000020000200000000000000000000202000000000000000000000000020000,
                  0x0000000000000000000020000000000000200002000000000002000000202000
                ]
              freelyPackedNat%[
                  0x200000,
                  0x0000000000000020002000000000000000000002000020000000000000000000,
                  0x0000000000000200000000000000000000000000002000000020000002000020,
                  0x0000000002000000000002000000000000000000000000000000000000000000,
                  0x0000002020020000000000200002000000000002000200200000000000000000,
                  0x0000200000000000000000000020000000000000200002000000000000000000,
                  0x0022000000020000000000000000000000200020000000200000000000202000,
                  0x0202000000000000000000000000000000000000000000000000200000000000,
                  0x0000200000000000000000000000020020000202002000000000000000002000
                ]))

/-- Chunk 9 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk9 : ℕ :=
  packedWordAppend 8888
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000,
                  0x0000000000000000000020000002000000000000000000002000000000000000,
                  0x0000000000000000000000000200000000000002000002000200200000000000,
                  0x0020002000020000200000000000000000000200000000000000000000000000,
                  0x0000000020000000000000000000020000000000200002020000000000000200,
                  0x0020000002000000000000000000000000000200000000000020000000200000,
                  0x0000000000200000000000000000020000020000000000000000000020000000,
                  0x0000020000000000000000000000000002000000002000000000000000200000,
                  0x0000002000000200000000000000000020200000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200020000000000000000000000000000002,
                  0x0000000000000000000000000200002000000000000000000002020000000000,
                  0x0000000002000002020000000000000000000000200000000000200000000000,
                  0x0000000202000000200002000000000000020000000000200000000000000000,
                  0x0000000200000000000020000000000000000020000200002000000000000000,
                  0x2000000000002000000000000000000000000000220000000000000000000002,
                  0x0000000000000200000020000000000000200002200000202000000000000000,
                  0x0000020200020000000000000000000000000020000000000000200000000200,
                  0x0000000000000200000000000200000000000200000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2200000002000000000000000200000020000000000,
                  0x0000000000000002000000000002000000000000000000000020000020000000,
                  0x0000000200000000000020020020000000000000000000002000000020200200,
                  0x0000000000000000002020000200000000000000000000002000000000000000,
                  0x0000000000000000000200000000000000000020200002000000000000000000,
                  0x0020000000000200020000000000000000200020000000002000000000000000,
                  0x0000020000200002020000000000000200002000000000000000000000000000,
                  0x0000000020000002000000000000020000000000000000000002000000000000,
                  0x0200002020000002000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000002000000000000000002000000200000,
                  0x0200000000000000000000200200000000000000000000020000000000000020,
                  0x0000020000000000000000000020000000000000000000000000202000002000,
                  0x0000000000000000000000000000000200000002000000000000000000200000,
                  0x0000000020000000000000000000020000000000000200000000000000000000,
                  0x0000000020000020000000000000000000000202000000000000020000200000,
                  0x0000000000000220000000000000000000000000000200000000000000000000,
                  0x0000000000000000200200000000000000000000002000000000002000000000,
                  0x0000000020020200000000000000000000000002000000000000000000000020
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000220000,
                  0x0000000000000000000000002020000000000000200000000000000000000000,
                  0x2200000000000000000000020200002000000000000020000000000000200000,
                  0x0000000000000020000002000000020000000000020000000000000002020000,
                  0x2000000000002020000002000020000000000000000000000200000000000000,
                  0x0000000000000000002000000200020000000002000200000020000202000000,
                  0x0000000000200000000000000000000000000000000000000000002000000000,
                  0x0000202000000000000000000200000000000002000002000000000000000000,
                  0x0020000000200000200000000000000200000200000200020000000002000000
                ]
              freelyPackedNat%[
                  0x200000000020200000000000000000000000002,
                  0x0000000000000000000000000002000000000000000200000000000000020000,
                  0x2000000200000000000000000000000000000000000000000000000020000200,
                  0x0000000000000200000000000020000000000000000000000020002002000020,
                  0x0002000000002000020000000000000200000000000000000000000000000000,
                  0x0000200000000000000000000000000020000000000000000002020000200000,
                  0x0000000000000000000000000020000000000000200000000000000000000000,
                  0x0000000002020000200000020200200000000000000000200200000000000000,
                  0x0000000200000000000002000000000000000000000002000020000002000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000020000000000000000000000000000020,
                  0x0000200000000000000000000000000000020020000002000000000020002200,
                  0x0000000002000000000000000000000000000000000000000000000000202000,
                  0x0002000000200002020200000000000202000000000000000000000000200000,
                  0x0000000020000000000000000000000020000000000000000000000002000002,
                  0x0000000000000000000000200000020000200000000000000000000200000000,
                  0x0000000000000000000000000002200000000000200020000000000020000000,
                  0x0000000000000000000020000202000000000000000000002000000000000200,
                  0x0000000000000000002000000200000000000000002000020000000000020000
                ]
              freelyPackedNat%[
                  0x200000000000200000000000000000000020000,
                  0x0000000000200000000000000000000000000020000000000000000000020000,
                  0x2000000000000000000000000000000020002000000000200000000002000000,
                  0x0002000000000000000000000000020000202020000000000020000000000020,
                  0x2000000000000000000000000022000000020000000000020200000000000002,
                  0x0000002000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200200200020000000000020200000000000002,
                  0x0020000000000000000000020000000000000000000000000000000000002000,
                  0x0002000000000000000200000000000200000000000000000000200000200000
                ]))

/-- Chunk 10 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk10 : ℕ :=
  packedWordAppend 8888
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000000000002002000000000000,
                  0x0000020000000000000000000000000000000020000000020000200000000000,
                  0x0000200202000002200000000000020000000000000000000020000000000000,
                  0x0202000200000000000000000002000000000020000002002000200000000000,
                  0x0000000000002000000200000000002000000000000000000000000000000200,
                  0x0000000000000002000000000000020000000000000200000000002000000000,
                  0x0000020000220020000000000000000000000000000000200000000000000000,
                  0x0000000000000200000000002000000000200200000000000000000000000000,
                  0x0000000002200000000000000000000002000000000000000000000000020000
                ]
              freelyPackedNat%[
                  0x2000000200000000000002002200200000000000000000000000002020000,
                  0x0000000200000000000200000000000000000000000000000000000000000000,
                  0x0000020000000000000020200000000000000002020000200000002000000200,
                  0x0000000000000000000002000000000000000002000000000200000000000000,
                  0x0000002000000000200020000000000020000000020000000000000000000020,
                  0x0000000000000000000000002000000002000000000000000000000000000000,
                  0x0000000000020002000000000000000000000000002200000020020000000000,
                  0x0000000000000200000000000002000200000020000002000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000,
                  0x0000000000020000000002000000200000000000002000000000020000002000,
                  0x0002000000000000000020000000000000000000000000000000200000000020,
                  0x0000000000000000000200000000020000000000000200000000000000000000,
                  0x0000000000000020200000000000000000000002000000000000000000000000,
                  0x0002000000000000000000000000000000020000000000000000200000020000,
                  0x0000002000002000200000000000000000000000002020020002000000000000,
                  0x0000200000020200000000000000020000000000000000000000000000002200,
                  0x0000000200020000000000000000000200000000002002020000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000020000200000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x2000000000000000000000000000002000000000002000000000000000000000,
                  0x0200000000000002000000200000000000020000002000000000000000020002,
                  0x0020000000000000000200000002002002000000000020000002000000200000,
                  0x0000000000000000000000000000000000000000000000000000002200000000,
                  0x0000000200000020000000000000000000020000000000000000000000000000,
                  0x0020000000000000200000000002000020000020000000002000200000000000,
                  0x0000020002000002000000000000002000000000000200000020000000000200
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2,
                  0x2000000000000000000000000000002000000000020000000000000000200000,
                  0x0200000020000002000200000000000002000000000000002020000002002000,
                  0x0000000000000000020000000000000000000000000000000000000000002000,
                  0x0000000000000200000000000000000000000000000000000002200000000000,
                  0x0000000000000000000000000020002000000000000000000000000000000200,
                  0x0000000000020000000000000200000000000000000000200200000000000000,
                  0x0000000000000002000000000000020000200000000000000020000000000000,
                  0x0020000000000000000000000002000002000000000020002002000000000000
                ]
              freelyPackedNat%[
                  0x2002002000000000000000002000000,
                  0x2000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000020000200020000000000220200000000000000000000000020000,
                  0x0002000002000000000000000000000002000000000000000000000000200000,
                  0x0000000000000000000000000000002020000000000000000200000020000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020200000200000000000000002000000200020,
                  0x0200000020002000000000000000000000000002000200000000020000000000,
                  0x0000020000000000020000000000000000000000000000200000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x220000000000000000000000000000002002000000,
                  0x0000200000000002000000000000000000020000000000200000000002000000,
                  0x0002000000000000000000000000000200200020000000000000000000020020,
                  0x0000000000000000000000000000000000020000000000020000000000000022,
                  0x0000002000000000000000000020000002000000200000000000000000000000,
                  0x0000000000000000002000002000200000020000000000000200000000020002,
                  0x0000000000020000000000020000000000000000000000000000020000002000,
                  0x0000000000000000000200000020000000000000000000000000200000000000,
                  0x0000000000000000000002000000020000000002000200000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000020020002000000000000000020,
                  0x0000020000002000000000020000000000000000000000000000002200000000,
                  0x0000000000000000000000200002000002000000200000000000000000000000,
                  0x0000000200000020000000000200000000000000000000000000000000000000,
                  0x0020002000000000020000000002000020000000000000002000200000200000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000002,
                  0x0000000000000000020000002000000200000000000000002000000000000000,
                  0x0000000002000000000000000000000000000000002000000000000000200000
                ]))

/-- Chunk 11 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk11 : ℕ :=
  packedWordAppend 8884
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000002200000020000022000,
                  0x0000000002000000000000000002000200000000020000000000000000000000,
                  0x0000020020200000000000000000020000000000000000000000002000000000,
                  0x0000000000000000000000200200000020000000000000000000000000200002,
                  0x0002000020000020000020000000020000020000000002000000000000000000,
                  0x0020002000002000000000020002002000000000000000000000000000200202,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000020020002,
                  0x0002000000000000020000000002000000200000000000000000000200202000
                ]
              freelyPackedNat%[
                  0x200000000000000000000,
                  0x0000000002000002000000000000000000000000000000200000000000002000,
                  0x0000000000200000000000000000000000000000000000000000000000020000,
                  0x0000020002000200000000000000002000000200000020000000000000000000,
                  0x0000000000000000000000200000000000000000000000002000002000000000,
                  0x2000020000000000000002000000000202000000000000200000000000000000,
                  0x0020000000000200000000000000000000200000020000000000000200000000,
                  0x0000020000000000200000000020000200002000000000000000000000000000,
                  0x0000000000000022002000000000000000000000000000200200000000200002
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000002000000000000,
                  0x0000020000002000002200000000000000002000000000200000020000000200,
                  0x0002000000200000000000000000200000000000000000000000000000000000,
                  0x0000000000000200000000000002000000000000020000000000000000000000,
                  0x0000020000000000000000000000000000000000200200000000000000000200,
                  0x0020000000000000000000200000000000000000000000000000000000000000,
                  0x2000000000000000000020000000000200000000000000000000200000000000,
                  0x0000000000000200000000000000000000200000000020000000000200000000,
                  0x0000000020000000000000200000020020002000000000000000000000000020
                ]
              freelyPackedNat%[
                  0x2000000000,
                  0x0000002000000000000000000000000000000200000002002000200000000000,
                  0x0200000000000000200200020020000002000000000000020000000000000000,
                  0x0000000000020000000000000000000000000000002000000000000000002000,
                  0x0000000000000000000000000000000000000000000000000020000000020000,
                  0x2000000000000000000000000002000000000200020000000000000000000020,
                  0x0000220000000002002000000000000000000002000000000000002000000000,
                  0x2000000000000000000000000000000002000000000000000000000000000002,
                  0x0000000000000000000000000200000000200000000002000000000000000000
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000200000200000000000020000002,
                  0x0000002020000020000020002000000000000000000000000000000200000000,
                  0x0020002000000000000000000000000000200200000000000002000000000000,
                  0x0200000000000000002200000000000000000000000000000020000000000000,
                  0x0000200000000020020002000000000000020000002002000000000000000000,
                  0x0000000002000000200000000000000000000002000002000000020000020000,
                  0x0000000000000000000000000000000000000200000000000000000002000000,
                  0x0000200220020000002000000000020000000000000000000000000000002000,
                  0x0000002000000000000000200000000000000000000000000000200000000000
                ]
              freelyPackedNat%[
                  0x20000000000000020000000,
                  0x0000000000000000000000000002000002000000000000000000000000000200,
                  0x2000000000020000000002002200000000000020000000000000200020020000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000020000000000000000000000000002000020000000000002000000200000,
                  0x2000000000000000000000000200000020000000002000000200000000000000,
                  0x0000000000200000000000000000000000000000020000000000000000020000,
                  0x0000000000000000000000000020000000000200000000000000000000000000,
                  0x0000020000000000000000000200000000002000000000020020000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000000000000000200000000000000,
                  0x0000000000020000200020020000002000000000020000000000200000000000,
                  0x0000000000000000000000020000000000000000200000000000000000000000,
                  0x0000000000000000000002000200000020000202000000000000020022000000,
                  0x0000000000000000000000002000000000020000000000000000000200000000,
                  0x0020000000000000000000000000000000000000000000000002000000000000,
                  0x0000002000020200000200000000000000000000000000000020002000000000,
                  0x0000200000020020000000000000000200000000002002000200000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000200200,
                  0x2200000020000000000000000000000020000002000020000020000000002000,
                  0x0000000000000000020000000002000000000000002000002000000000000020,
                  0x0000000000000000000200000000000000000000000020000000000020200000,
                  0x0000000020000000000000000000000002000000000000000000022002000000,
                  0x0000000200000000000002000200200000000000000000000000000000000000,
                  0x0002000000000000200000020000000000000020000000200000000000000000,
                  0x0000000000000000020000000000000002000000000200000020000000200000,
                  0x2200000000020000002000000200000000000000002000000000000000000000
                ]))

/-- Chunk 12 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk12 : ℕ :=
  packedWordAppend 8892
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000000000000000200000000000000000000000,
                  0x0000000000000000000200000000000000000002202000000200000020000200,
                  0x0000000000000000022000000200000000000020000000002000000000000000,
                  0x0002000000000000000000000020000000000000200020000000000000000000,
                  0x0000000000020000000000000000000000000000000200000002000000200000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000202000000200000020000200000000000200000022000000000000000,
                  0x0000020000000002000000000020000000000000000000200000000000000200,
                  0x0002200000002000000000000200000000020000002000000000000000020200
                ]
              freelyPackedNat%[
                  0x20000000000000000000,
                  0x0000000000000000000000200000000000000000000000000020020000202000,
                  0x0000000000000000020000000000000000000000000000000000000020000000,
                  0x0000000200000000200000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000020000200000200000000000000000000000,
                  0x0000020000020000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000200000000200000000002202000000000000020,
                  0x0202000000200000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002000002000000000000000000002000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000022,
                  0x0000000000000002000000000000000000000000000200000000000200000000,
                  0x0000000000020000000002000000000020000000000000000000200000000000,
                  0x0000000000000000000020000000000000000020000000002002000000000000,
                  0x0000000000000002220000000000000000000020200000020000000000000000,
                  0x0000000000000002000000020000020000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000002200000000200000000002,
                  0x2000000000000000000000000000000000000000220000000000000020000002,
                  0x0200000000000002000000000000020000200002200200020000000000000200
                ]
              freelyPackedNat%[
                  0x2000000200000000000000000000000000000,
                  0x0020000000000000020000000000000002000000000022000000002000000000,
                  0x0000000000000000000000200000022000000000000000200000020000000000,
                  0x0000000000000002000000000000200000000000000000000000200000000000,
                  0x0000000000000000000020000000002000000000000000002000000000200000,
                  0x0000000000000000002000000000000000000000000000022000000000000000,
                  0x0000000000000000000002000000000000000020000000000000000000002000,
                  0x0020000000000000020000000000000000000020000000002000000000000000,
                  0x0000020000000000020200000000000200000000200000000000000000000200
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000000200000000000000200000200200000000000,
                  0x0000000000000000000002000000200000200000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000002020000002000000,
                  0x2000000000000000000002002020000000000000000000200000000000000200,
                  0x0000200000220000000000000002000000000000000000000000220000020000,
                  0x0000000000000000000200000000000000000020000000000000000000000000,
                  0x0000000000000002002000000000000000002200002000200000000000000000,
                  0x0000000000000222000000000000000000022020000000000000200002000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200020000000000000000000000000000,
                  0x0000002000000000020000000002000000000000000000000000200000200000,
                  0x0000000000000000020000000020002002000000000000000000000000200000,
                  0x0220000000000000000000020200000000000002000020000000000000000000,
                  0x2000000000000002000002200000020000000000000000000000200000000000,
                  0x0000000000000200000020000000200000000000002000000000000000200000,
                  0x0000000000000200000220000000000000000000000000002000000000000200,
                  0x2000000000000000000000000000200000000020002000000200002020000000,
                  0x0000000000000000002000000000000000000000000000000000020000002000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20200000000000002000000000000020000000000,
                  0x2000000000000000000002000000000000000000000000000000000020000000,
                  0x0000002000000000000000000002000000000000000000002000000000000000,
                  0x0000000000000000000200000200000000000000020000000000000000000020,
                  0x0000020000000000020000000000200000000000000000200000002000000000,
                  0x0000002000020000000000002000000000000000000000202000200200002000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0020000002020000000000000000000000000000000000000022000000000000,
                  0x0000000200000000000000000000000000002000000000000200000000020000
                ]
              freelyPackedNat%[
                  0x202000220000000020020000000000000000,
                  0x0200000000020000000000000000000000000000000000002000022000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000202,
                  0x0002000000000000000000000000000000000020000020000000000000022000,
                  0x0000000000000000220000000020000000000000000000020000000002200000,
                  0x0020000002000000202000000000000020000000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000200000000000020000000,
                  0x0000000000000000000020000000002000000000000000000000000000000000,
                  0x0000000000000000000000000022000000000000000200000000000202000000
                ]))

/-- Chunk 13 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk13 : ℕ :=
  packedWordAppend 8892
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000020000000000200000020000000000000000200,
                  0x0020000000000000000000000000000000000200000000000000000002000000,
                  0x2000000020000002000002002000000000000000000000000000200202000000,
                  0x0020000000000200000000000000000000000000000000000000000200000000,
                  0x0200000000000000000020000000000000002000000000020000000002000000,
                  0x0000000000000000000000000200000002000000000000020200000000000000,
                  0x0000200000000000000000002000000000000000000000000000000000000000,
                  0x0000000000000000000000020020020002000000000002020000000000000200
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  0x0000002000000020000002000000002000000000000020000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000200000200,
                  0x0002000000000020000000002020000020000000002000000000002000000000,
                  0x0000000000000000000020000000000220000000000000000000220000000020,
                  0x0000000000000000000200000000002000000000000000000020000000000000,
                  0x0000000000020000000000000000000000000000000000000002000002000000,
                  0x0202000000000020000000002000000000000000000000000000000022000000,
                  0x2000000000000000000000000000000000000000000000020000000000000022
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000000000000000000,
                  0x0000000000000000000000000000000020000000000000002000000000020000,
                  0x0000000000000000000000000000000000000000000000000000200000020000,
                  0x0000000002020000000000000000000000002000000000000000000002000000,
                  0x0000000000000000000000000000200000200020000002000000000000000000,
                  0x0020000200000000000000000000000000000000000000000000000000000002,
                  0x0000002000000000000020200000020000000000000000000000000000000200,
                  0x2000000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000000000002020002002000000000000000000000000000200002000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000200000,
                  0x0202000000000020000000000000000000002000002000000000000000000000,
                  0x0000000000000000200020000000000000200000000020002002000000000000,
                  0x0000002000000000000000000002000000000000000000000000000000000000,
                  0x0000220000020000000000000020000000000000002000020000000020000000,
                  0x0002200000000000000000022000000020200000000002000000000200000000,
                  0x0000020002000000000000002000000002000020200000000002200000000000,
                  0x0000000000000000002000000000020000000200000020000022000000000000,
                  0x2000000000000000020000000000220000020000002000000000000002000000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000200000000000000000002000000000,
                  0x0000000000022000000202000000000020000000002000000000200000000000,
                  0x0000000002000000000000000200000000200000000000000000000000000000,
                  0x0200000020000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0002002000000000000000000000000000200000000200000020000000000000,
                  0x0000000002000000000000000000200000020000200000000000000000000000,
                  0x0200000000002000000000000000000000002000000000000000000200000000,
                  0x0000020000000000002200000000000000000000000000000000020000002000
                ]
              freelyPackedNat%[
                  0x200000000000000000002202000000000,
                  0x0000200002000000000000000000000000000000000000000020000000002000,
                  0x0000000000000000000000000002000000000000002200000000200000000002,
                  0x0000000000000000000000000000000000000000200000000200000020000002,
                  0x0200000000000000000000000000000000000000220000220000000000000000,
                  0x0000000000000000002000000000200000000002002000000000000000020200,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000002000000000000000000000000000002000020000,
                  0x2200000000000000000000200000002000002000000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x22000000002000000000000000000000000000000222000000200000000,
                  0x0000200000000020000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000020000000000002200000000000,
                  0x0002000002200000020200000000000000000000200000000000000000000000,
                  0x0200000000000000200000000000000020000002000000200000000000000000,
                  0x0000000000000002000000000000000000000000000002000000000002000002,
                  0x0000000000000000000000000000200000200200000000000000000200000000,
                  0x0200000000000000000000000000000000000000020000002000002200000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000220000000000,
                  0x0000000000000000000000002000000000200000000002000000000000000020,
                  0x0200000000202000000000000000000000000000000000020000000000000000,
                  0x0000000000000002000000000000002000000000000000000000020000000000,
                  0x0000002000000000000000000000000000000000000200000000000020020000,
                  0x0000000000000200200020020000000000020000000000000002000000000000,
                  0x0000000020000200000000000000000000000000020000000000000000000000,
                  0x2000000000000020000000000000000200000000000000200000000000020000,
                  0x0000000000000000000000000002000000000000000000000000000000002000
                ]))

/-- Chunk 14 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk14 : ℕ :=
  packedWordAppend 8884
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20020000000000000000220000000002000000000000,
                  0x0000000000000000002000000000000000000002000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000200000000200000000000000000000000000000000,
                  0x0000000200000000002000000000020000000000000000000200020000000000,
                  0x0000000000000000000000200000200200000000000000000200000000020000,
                  0x0020000000000000000000000000000000200000200000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000002000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000002020,
                  0x0000000000000000000200000000000000000000000000020000000000000000,
                  0x0000000200000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000020000200000022000000000000000000000,
                  0x0000000002000000000000000002000000000000000000020000000000000000,
                  0x0000200020000000000000000000000000000000000000000000000000000200,
                  0x0000200000000000002000000000000020000000000000000000002000000002,
                  0x0000000000000000000000000000000200000000000000002000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000022000000000000020000000,
                  0x0000000002000000000020000000000000000000020000020002000000000200,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000020000000000000000000200200000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000200000000002000000000000,
                  0x0000000000000000002000000000000000000000000000000220000000000000
                ]
              freelyPackedNat%[
                  0x20000002200200002000000,
                  0x0000000000000000200000000000002000000000000000000000002000000000,
                  0x0000000000000002000000000000000000000000000200000000020000000000,
                  0x0000200000020000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000002200200200000000002000000000000020000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000200000000000000002000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000200000000000000000000000000
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000200,
                  0x0000000000000002000000200000000000000202000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000000002000000000002000000000002000000022020000000000000000000,
                  0x0000000000000002000200000000000000000002200000000020000000002000,
                  0x2000000000000020020000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000200000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000020000000000000000000,
                  0x0000000000000000000000000000200020000000000000000000020000000002,
                  0x0000000000000000000000000002000000000020000000002000000000000000,
                  0x0000020002000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000002000000000000000200000000000020000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000002000000000,
                  0x0200000020000000000000000000000020000200000000000200000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000002,
                  0x2000000000002000200000000000000000000000000000000200000000200000,
                  0x0000000000000000000000200200000000000000000000000000000000000000,
                  0x0002000000000000000000000000200000000000000000000000202000000000,
                  0x0000000000000000000000000000000000000200000000000000200000000000,
                  0x0000000020000000000200000000002000000000000000000000000000000000,
                  0x0000000020000020000000000200000000000002000000000000020020000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0020000000000000000002000000000000000000000020000000000000000020
                ]
              freelyPackedNat%[
                  0x200000000020000000000000,
                  0x0000200200000000000000000000000000020000000000000000000000000000,
                  0x0020000000000200000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000200020000000000000000000000000000000000200,
                  0x0000000002000000000000200000000020000000000000000000000000000000,
                  0x0000000200000200020000000002000000000020000000000220000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000020002000000,
                  0x0000020000002020000000000000000000000000000000000000000000000000
                ]))

/-- Chunk 15 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk15 : ℕ :=
  packedWordAppend 8880
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000,
                  0x0000200000000000000000000000000000002000000200000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000200000000000000000000000020000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002002000000,
                  0x0000000000000000000000000000000000020000000000000000000000002000,
                  0x0000000000000000000020000000000000000000000020000000000000000000,
                  0x0000020000000000000000000000000000000000200000000000000000000000,
                  0x0000000200000000000000000000000000000000000000200200000002000000
                ]
              freelyPackedNat%[
                  0x2002002000000000000000,
                  0x0000000000000000000002000000000002000000000000000000000200000002,
                  0x0000000000000000000000000000000002000000020000000000000000000200,
                  0x2000000000000000020000000000000000000000000000000000000000020002,
                  0x0000000000000000000000000000000000200200000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000002000000000,
                  0x0000000000000000000002200000000000000000000000000000000000000000,
                  0x2000000000000000000000000000200200000000000002000000000000000000,
                  0x0000002000000000000000000020000000000000000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000200000000000000002000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0002000000200000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000200000000000000000200000000000000000000000000,
                  0x0000000000000000002000000000000020000000000000000000000000000000,
                  0x0000000200000000000000000000000000200000000000002000200002000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000020000000002
                ]
              freelyPackedNat%[
                  0x200000000000002002000000020000,
                  0x0000000000000000000000000000002000000000000000000000200000000200,
                  0x0000000000000000000000000000200000002002000000000000000000000000,
                  0x0000000000000000020000000000000000000020000000000000000000000000,
                  0x2000000000002000000000000000000002000000000000000000000000000000,
                  0x0000000000000000002200000000000000000000000000000020000000002000,
                  0x0000000000000000002000000000200000000000000000000000000000002000,
                  0x0000002000000000000000000000000000000000000000200000000200000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000200000000000000000,
                  0x0000000000000000000000000000020000020000000000002200000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000220000000000000000200000000000002000000,
                  0x0000000200000000000000000000000000000000000000000000000020000000,
                  0x0000000000000200000000000002000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000002000002000000000000,
                  0x0200000000000000000000000000200020000000000000000000000000000002,
                  0x0000000000200000000002000000000000200020020000000000000000000000
                ]
              freelyPackedNat%[
                  0x200020000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000200020000000000000000000000000000002000000020000000000,
                  0x0002000000000000200020000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000020000000000000000200000000002000000000000000000000000,
                  0x0000000000000000020000000000000000020000000002000000000002000000,
                  0x0020000000002000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000200
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x22000000000000000000000002,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  0x2000000000000000000000020000000000020000000000000000000000000000,
                  0x0000000000000000000000000000020200000000020000002200000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000200000,
                  0x0000000000002000000000000020000000000000000000000000000000002000,
                  0x0002000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000020000000000000002000020000000000000000020
                ]
              freelyPackedNat%[
                  0x2000000000002000000000000000000000020000000000,
                  0x0000000200000000000000002000200200000000000000000000000200000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000020000000000000,
                  0x2000000000002020000000000000000000000000000002000200000000000200,
                  0x0000000000000000000020000000000020000000000000000000000000000000,
                  0x0200000000000002000000000000002000000020000020000000000000000200,
                  0x0000000020000000000000000000000000000000000000000020000020000000
                ]))

/-- Chunk 16 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk16 : ℕ :=
  packedWordAppend 8852
          (packedWordAppend 4428
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x200000020000000000000002000000200000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000020000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000000002000000200000000000000000000000000020000000000020000,
                  0x0000000000000000000000000000000020000200000000000000000000000002,
                  0x2000000020000000000000000000000000000000000000000000000200000000,
                  0x0000000200000000000000000000200000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000002,
                  0x0000202000000000000000200002000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000020000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000200000000000000000000000000000000,
                  0x0020000020000000200000000000000000000200000000000000000000200000,
                  0x0000000000000000000000000000020000000000000000002000000000000020,
                  0x0000000200000000000000000000000000000000000000000200000000000000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x200000000000002,
                  0x0000000000000000000020000000000000000000000000020000000000002200,
                  0x0000000000000000000000000020000000000000200000000000000000000000,
                  0x0000000000000000002000000000000000000200000000000000000000002000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000020000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x2000000000000000000000000000000000000000000000002200000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000200002,
                  0x0000000000000000000000000202000000000000020000000020000000000000,
                  0x0000000000000000000000000020000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000020002000000000000000,
                  0x0000000000000002000000000000000000000000200000000020000000000000,
                  0x0020000000000000000000000000000000000002000020000000000000200000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000020000000020000000000000000000000000200000000000000000000000,
                  0x0000000000000000000000000002000020000000000000000000000000000000
                ]))
          (packedWordAppend 4424
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000002000000000000000200,
                  0x0000000000000000000000000000000020000200000000000000000000000000,
                  0x0002000000200002000200000000000000000000000000000000200000020200,
                  0x0000000000000000000000000000000020000000000000000000000000002000,
                  0x0000000000000200000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000200000000000200000000000000000000000,
                  0x0000000020000200000000000000000000000000000000000000002000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000202000002200000000000000000000000000000200,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000200000000000000000000000000000000,
                  0x0000000000000000200000000000000002000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000020,
                  0x0000020000000000000000000000000000000000000000020000000020000000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x2000000000000000000002000000000000000000000000000000000000000000,
                  0x0000002000020000000000000000000000000002000000000000020000000000,
                  0x0000000000002000000000000000000000002000000002000000000000000000,
                  0x0020000000000000000000000000000000000000002000200000000000000000,
                  0x0000000000000000000000000000000000002000000000000000200000000000,
                  0x0000000000000000000000000000000000000200000000000000000020000000,
                  0x0200022000000000000000000000000000000000000000000020000000000000,
                  0x0002000000000000000000000000000002000000000000000000000000000200
                ]
              freelyPackedNat%[
                  0x2000000000200000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000002000000000000000,
                  0x0000020000000000000000000000000000000000200002000000000000000000,
                  0x0000000000000000200000020000000000000000000000000002000000000002,
                  0x0000000000000200000000000000000000000000000000000000000000020000,
                  0x0000000002002000000000000000000000200000000000000000000000000000,
                  0x0000002000020000000000000000000020000000000000000000000000000000,
                  0x0000000200002000000000000020000202000000200000000000020000000000
                ]))

/-- Chunk 17 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk17 : ℕ :=
  packedWordAppend 8852
          (packedWordAppend 4424
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x200000000000200000000000200000000000,
                  0x0020000002000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000202000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000200000000000000000000000000000,
                  0x0000020000000020000200000000000000000000000000000000000020000200,
                  0x0000000000000002000000000000020020200000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000002000000000000000020,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000200000000000002000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000200020000000000000200002000000000,
                  0x0000200000000200000000000000000000000002000000002000000000000000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x2000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000200000000000,
                  0x0200000000000000000000000000000000000000000000200000000000002000,
                  0x0002000000000000000000000000000000000000000200000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  0x0000000000020200000000000000000000000000000000000000000002000000,
                  0x0000000200000000000000000000000000000000002000000000000020000000,
                  0x0000000002000000000000000000000000200000000000000000000000002000
                ]
              freelyPackedNat%[
                  0x200000000000000000020000000000000200,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000002000200,
                  0x0020000000000000000000000000000000000200000020000000000000000000,
                  0x0002000000000000020000000000000000020000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000200000000000000000000000000000000000000000,
                  0x0000000000002020000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000
                ]))
          (packedWordAppend 4424
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x2000000000000000,
                  0x0200020000200000000000000000002000002000000000000000000000000000,
                  0x0000000000020000000000000000000000020000002200000000000000000000,
                  0x0202000000000000020000000000000000000000002000000000000000000000,
                  0x0000000000000000000002000000000000020000000000000000000000000000,
                  0x0000000000000000000020000000000000000000020000000000000200000000,
                  0x0000000000000000002000000020000000000000002000000000000000000000,
                  0x0000000002000000000000000000000000200000000000000000000000002000,
                  0x0000000000000000000000000000000000000020000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000002000000000000000000000000,
                  0x0020000000200000000000000000000200000200000200000002000000000000,
                  0x0000000000000000200000000000020000000000000020000000000000000000,
                  0x2000000000000000000000200000000000000020000000000020000000000000,
                  0x0000000002000020000000000000000000000000200020000000000020200000,
                  0x0000000000000000000000000000000000000000020000000000000000002000,
                  0x0000020000200000000000000000000000000000000000020000002000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x200000000000000000000200000000000,
                  0x0000000002000000000000000000000000002000000020000000000000000000,
                  0x0000000000000000000020000000000000000000000202000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000020000000,
                  0x0000000020000202000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000200000000000002000000000000000000000000000000000,
                  0x0000000000200000000000200020000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20,
                  0x0000000000000000000000000000000000000000000200000000200000000000,
                  0x0000000002000000000000020000000000000000000000000000000000000000,
                  0x0200002000200000000000000000000000000000020200000000200000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200002000200002000000000000000,
                  0x0000000000000000000200000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000020000000000000000
                ]))

/-- Chunk 18 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk18 : ℕ :=
  packedWordAppend 8868
          (packedWordAppend 4436
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x2000002000000000000000020000000000000000000,
                  0x0000020000000000000000000000000000000000000000020000000000000000,
                  0x0000200000000000000000002000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000022000000000000000000020000000000000,
                  0x0000000000000000000000000000020000002000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000200000200000002,
                  0x0000000000000200000000000000002000000000000000000000000200000020,
                  0x0000000000000000000000000000000000000000000000000000000000002000
                ]
              freelyPackedNat%[
                  0x200000000000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000200000000000000002000000020000000000000200000000000,
                  0x0000000000000000000000000000000000002000000000020000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000002000000000000000000000000000200000000000000000002,
                  0x0000000000000000000200000000000000200000000000000000000000000200,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000200000000000000000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  0x0020000000000000000000000020000000000000000020000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000020000000200000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000020000000000,
                  0x0000000000000000000000000000000000000000000000000002000000002000,
                  0x0000000000000000000000000000020000000200000000000000000000020000
                ]
              freelyPackedNat%[
                  0x2000000,
                  0x0000000000000000200000200000002000000200000000000020000000000000,
                  0x0000000000000020000000000000000000200000000000000000000000000000,
                  0x0000000000000000000200000000000000000000002000000200000000000000,
                  0x0000000000020000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0000002000000000020000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000020000000000
                ]))
          (packedWordAppend 4432
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000,
                  0x0020000000000000000000000000000002000000000000000000000020000000,
                  0x0000002000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000200000000000002000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000200000000000000000000200000000000000000000,
                  0x0000000022000000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000002200000000000000000000000000000000000,
                  0x0000020000000000000000000020000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000,
                  0x0000000000020000000000000000000000000000000000000000022000000200,
                  0x0000000000200000000000000200000000000000000000000000020000000000,
                  0x0000000002020000020000000202000000000020000000000000000000000000,
                  0x0000000000000000220000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000020000000000000000020000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000002,
                  0x0000000000000000000000000000000000000000000000002000000020000002,
                  0x0000000000000000000000000000000000000000200000200000000000002000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x2000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000020000000000000000000000000002000000000000020000,
                  0x0000000000000000000000020000020000000200000200000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000002000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000002000000020000000000000000000000000000000000000,
                  0x0002000000000000000200000000000000000000000002000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000002000000000020,
                  0x0000000000000000000000000000020000000200000000000000000000000000,
                  0x0000000200000002000000000000000000000000000000000000000002000000,
                  0x0000000020000000000000000000200000000000000000000000000220000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000020000002000000000000000000000000000000000000,
                  0x0000000000000000000200000000000002000002000000000000020000000000,
                  0x0000000000000000000000002000000000000200000000000000000000020000
                ]))

/-- Chunk 19 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk19 : ℕ :=
  packedWordAppend 8868
          (packedWordAppend 4436
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000020000200000000200000000000,
                  0x0000000000000000000000000000000002200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200002000000000000002002,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000200000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000,
                  0x0000000220200000000000000002000000000000000000000200000000000000,
                  0x0000002000000000000000000020200000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000002020000,
                  0x0000000000000020000000000000000000000000000000000000000000200000,
                  0x0000000200000220000000000000200000000000000000000000000000000022
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x20000002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000020000002000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000002000,
                  0x0000000000200000000000020000000000000000000000000000000000000000,
                  0x0020000020000000200000200000000000000000000000000000000000000000,
                  0x2002000000000000000020000000000000020000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000200000000000002,
                  0x0000000000000000000000000020000002000000020000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000,
                  0x0020200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000000200000220000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000002000000000000000000020000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002200
                ]))
          (packedWordAppend 4432
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x2000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000020000000000020000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000020000002200000000000000,
                  0x0000000020002002000020000000000020000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000200000000000000000000000000,
                  0x0000000000000002000002000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000200000020000000000000000000000000000000000000,
                  0x0002020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000200000000000000000000000000000000,
                  0x0000000000000002000000020000022000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000002000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x2200000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  0x0000002000002000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000200000000000000000000220000000000000000002000,
                  0x0000000000000000020000000000000002000000000000000000000000000000,
                  0x0000000000000000020000022200000000000000000000000002200000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000020000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000,
                  0x0000000000000000000000000000000000020000200000000200000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000002000002000000000000002000,
                  0x0000000000000000000000000000000000000200000000000000000000002000,
                  0x0000000000000000000000000000000000000000000020000000000000200000,
                  0x0020000000000000000000200000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000200000000000000
                ]))

/-- Chunk 20 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk20 : ℕ :=
  packedWordAppend 8780
          (packedWordAppend 4392
            (packedWordAppend 2196
              freelyPackedNat%[
                  0x2020000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000020000020000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000200000000000000000000000020000200000000000,
                  0x0000000000000020000000000000000000000200000000000020000000000000,
                  0x0000002000000020000020000000000000000000000200000000000000000000,
                  0x0000000000000000000020000000000000000000020000000200000000000002
                ]
              freelyPackedNat%[
                  0x200000000000000000002000,
                  0x0000000000000000000000000000000000000000000000000000000000202000,
                  0x0000000000000000000000020000000200000200000000000000000000000000,
                  0x2000000020000000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000000200002000000000000000000000000000000000000000020,
                  0x0000000000000000000000000200000000000000000000000000002000000000,
                  0x0000000000020000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2196
              freelyPackedNat%[
                  0x20000000000000000000000000002000000000000200000000,
                  0x2000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000020000,
                  0x2000000000000000000000000000000000002000000000000000000000000000,
                  0x2000000000000000000000000000200000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000220,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000002000000000000020000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000200,
                  0x0000000000000000000000000000000002000000000000000000000000000000
                ]))
          (packedWordAppend 4388
            (packedWordAppend 2196
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000200000000000000200000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000020000000000000,
                  0x0000000000000002000000000000000000000000002000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000020000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000002000000000000000000020000,
                  0x0002000002000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000020000020000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2192
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000002000,
                  0x0000000000000000002000000000000200000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000022000000000000000000000000000000000000000000
                ]))

/-- Chunk 21 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk21 : ℕ :=
  packedWordAppend 8780
          (packedWordAppend 4388
            (packedWordAppend 2196
              freelyPackedNat%[
                  0x200000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000200000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000002000000000,
                  0x0002000000000000000000000000000000000000000000200000200000000200
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000002000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000020000000000000000000000000000000000020000,
                  0x0000000000000000000000200000000000002000000200000000000002000000
                ])
            (packedWordAppend 2192
              freelyPackedNat%[
                  0x2200000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000020000000000000000200000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000002000200000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000020000000000000200
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000,
                  2 × 0x0020000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x0000000000200000000000000000000200000000000000000000000000000000
                ]))
          (packedWordAppend 4388
            (packedWordAppend 2196
              freelyPackedNat%[
                  0x200000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000020,
                  0x0000000000020002000000000002000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000200000000000000000000000,
                  0x0020000000200000000000002000000000000020000000000000000000200000,
                  0x0002000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000020000020000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000000002000000020000000000000000000000000000002000000000,
                  0x0000000000000000200000000000000000000000000020000000000002000000,
                  0x0000000000000000000000000000000000000000002000000000000000000002,
                  0x0000000000000000000000000000000000000000200000000000000000000020,
                  0x0000000000000000000000000000000000000000000000200000002000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2192
              freelyPackedNat%[
                  0x20000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000002,
                  0x0000000000000000000020000000000000000000000000000000000200000200,
                  0x0000000000000200000000000000000000000000000000000000020000000000,
                  0x0000000000002000000000000020000002000000000000020000000020002000,
                  0x0000000000200000000000002000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000022000000000000000000000002000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000,
                  0x0000000000000200000000000000200000000000000000002000000000000000,
                  0x0000020000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0020000000200000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000200000000000,
                  0x0000000000000000000000000000000000002000000000000020000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000
                ]))

/-- Chunk 22 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk22 : ℕ :=
  packedWordAppend 8804
          (packedWordAppend 4400
            (packedWordAppend 2200
              freelyPackedNat%[
                  0x202000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000002000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0000000000020000000000000000002000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000200,
                  0x0000000000000002000000000000000000000000000000000000000000000020,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000020000000000000000000000000002000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000020000000000000
                ])
            (packedWordAppend 2200
              freelyPackedNat%[
                  0x200000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000020000002000000000000000000000000000000002000000000000000,
                  0x0000000000000000000200000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000020000000002000000002000000000000000000000000000000000000000,
                  0x0000000002000000200000020000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000002000000000000,
                  0x0002000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000200000000000000000200000000000000000000,
                  0x0000000000200000000000000002000000000000020000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000020000000,
                  0x0000002000000200002020000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000020000000000000000200000000000
                ]))
          (packedWordAppend 4400
            (packedWordAppend 2200
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000002000000000000000000000000000200000000000000000200,
                  0x0000200000000000000000000200000000000000000000000000020000000002,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000020000000020000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000002000000000000000000002000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000002020000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000
                ])
            (packedWordAppend 2200
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000020000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000020000200000000000000000000000002000000000020000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000
                ]
              freelyPackedNat%[
                  0x200200000000200000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000020000000000000200000000000000000000000000000000000000000200,
                  0x0020000000000000000000000000000000000200000000000000020000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))

/-- Chunk 23 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk23 : ℕ :=
  packedWordAppend 8804
          (packedWordAppend 4400
            (packedWordAppend 2200
              freelyPackedNat%[
                  0x20200000020000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000002000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000020000002000000000000000000000000000000000000200000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200200000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2200
              freelyPackedNat%[
                  0x20000200000000000000000000002000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000020000000000000,
                  0x0000000000002000020000000020000000000020200002000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000002200,
                  0x0000000000000000000000020000000000200000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000002000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020
                ]))
          (packedWordAppend 4400
            (packedWordAppend 2200
              freelyPackedNat%[
                  0x20000000020000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000002000000200,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000020000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000002000020000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000020000000000020000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000020200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000200000000000002000000000000020000200000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2200
              freelyPackedNat%[
                  0x20000000000000000000020000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000002000020200000000000000000020000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000002000000000000000000
                ]))

/-- Chunk 24 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk24 : ℕ :=
  packedWordAppend 8840
          (packedWordAppend 4420
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200200000000000000000,
                  0x0000000000200000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000200000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000020000000000000000000000000,
                  0x0000020000002002000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002020000000000000000000000000002000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0002000000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  0x0000000000000000000002000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000002000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000200000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020020000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4420
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  0x0002000000000000000000000000000000000000000000000000000000020000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000200000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000020000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0200000000002000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000200000,
                  0x0000000000200000000000000000000000000020020000000000200000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000200000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000002000000000000000000000000000000000000,
                  0x0000000000000000200000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020002000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000002000000020000000000000000,
                  0x0000000000000020000000000000000000000002000000000000020000000000
                ]))

/-- Chunk 25 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk25 : ℕ :=
  packedWordAppend 8840
          (packedWordAppend 4420
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x2000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000020000000000000000000000000000002000000,
                  0x0000200000000000000000000000000000000000000000000000000020000000
                ]
              freelyPackedNat%[
                  0x20020000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000220
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x2000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200200000000000000000000000000020,
                  0x0000000000000002200000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000200000000002000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000020000000,
                  0x0000000000200000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000000000000000000200000
                ]))
          (packedWordAppend 4420
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x2200000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000200000000000000000000000000000020000000000000000200000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000020000000000000000000000000000002000000000000020000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000200020000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000002,
                  0x0000000000000000000000000000002000000000000020000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000020000000000000000000000000
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x20000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0200000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000002000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))

/-- Chunk 26 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk26 : ℕ :=
  packedWordAppend 8896
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0020000000000000000000000000002000000000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000022000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000200000,
                  0x0000200000020000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000002000000000000000000000000200,
                  0x0000000000000000000000000200000002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000002000000000000000000000000000000000000200
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2002000000000000000020000000000000000000000,
                  0x0020000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000020,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000200000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2,
                  0x0000200000020000000000002000000000000000000000000000200000000020,
                  0x0000000000000000000000000000000000000220200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000002002000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000002000000000000000
                ]))
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000002000000000000000,
                  0x0000000020002002000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000020000000000000000000000000000000000000020000000002000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002200000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000200000000000000000000000000002000000002000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000020000000000000000000000000002002000220000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000002000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000020000000000000000000000000200000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000200000000020000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000200000,
                  0x0000000020002000000200000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000002000000000000000,
                  0x0000000000000000000200020000000002000000000000000000002000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000020020000000000000000000,
                  0x0000020000000002000000000000000000200000000000000000000000000000
                ]))

/-- Chunk 27 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk27 : ℕ :=
  packedWordAppend 8892
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000000000000000000000000000020000002000,
                  0x0000000000000000000000002000000000000000000000000000000000020000,
                  0x0000000000000000000000000200000000000000000000000020000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000020000000000000,
                  0x0000200000000000000000000000000000020000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000200000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  0x0000000000200000020000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000200000000000000000000000020000000000000000200000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x220000000000000000000220000000000000000,
                  0x0000000000000200002000000000000000000000000000000000000000000020,
                  0x0020000000000000000000020000000002000000000002000002000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000020000000020000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000002000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000020000000000000000000000000000000000000000000200002,
                  0x0000000000000000000000000020000000002000000000000000000002000000,
                  0x0000000000002020002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000200000000000000000000000000000020000002000200000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000200000000000000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000002000002000000000000000000000000000,
                  0x2000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000002000200000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0002000000000000000000002000000000000000000000000000000000000000,
                  0x0000000000000000020200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  0x0000000020002000000000200000000000000000000000000000000000000020,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000002000000000000000020000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000002200000000000000000000000000000000000000000,
                  0x0000000000000000000002020000000000000000020000000000000000000020,
                  0x0000000020000000000000000000000000000000000000000000000002000000
                ]
              freelyPackedNat%[
                  0x200000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0020000000000000000000000002002000000000000000000000000000000020,
                  0x0200000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000
                ]))

/-- Chunk 28 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk28 : List ShiftMaskRow :=
  [
   ⟨1,
    (packedWordAppend 17792 candidate27AlternativeMask862Via17794MasksChunk0
      candidate27AlternativeMask862Via17794MasksChunk1)⟩,
   ⟨2,
    (packedWordAppend 17764 candidate27AlternativeMask862Via17794MasksChunk2
      candidate27AlternativeMask862Via17794MasksChunk3)⟩,
   ⟨3,
    (packedWordAppend 17784 candidate27AlternativeMask862Via17794MasksChunk4
      candidate27AlternativeMask862Via17794MasksChunk5)⟩,
   ⟨4,
    (packedWordAppend 17756 candidate27AlternativeMask862Via17794MasksChunk6
      candidate27AlternativeMask862Via17794MasksChunk7)⟩,
   ⟨5,
    (packedWordAppend 17776 candidate27AlternativeMask862Via17794MasksChunk8
      candidate27AlternativeMask862Via17794MasksChunk9)⟩,
   ⟨6,
    (packedWordAppend 17772 candidate27AlternativeMask862Via17794MasksChunk10
      candidate27AlternativeMask862Via17794MasksChunk11)⟩,
   ⟨7,
    (packedWordAppend 17788 candidate27AlternativeMask862Via17794MasksChunk12
      candidate27AlternativeMask862Via17794MasksChunk13)⟩,
   ⟨8,
    (packedWordAppend 17764 candidate27AlternativeMask862Via17794MasksChunk14
      candidate27AlternativeMask862Via17794MasksChunk15)⟩,
   ⟨9,
    (packedWordAppend 17704 candidate27AlternativeMask862Via17794MasksChunk16
      candidate27AlternativeMask862Via17794MasksChunk17)⟩,
   ⟨10,
    (packedWordAppend 17740 candidate27AlternativeMask862Via17794MasksChunk18
      candidate27AlternativeMask862Via17794MasksChunk19)⟩,
   ⟨11,
    (packedWordAppend 17560 candidate27AlternativeMask862Via17794MasksChunk20
      candidate27AlternativeMask862Via17794MasksChunk21)⟩,
   ⟨12,
    (packedWordAppend 17608 candidate27AlternativeMask862Via17794MasksChunk22
      candidate27AlternativeMask862Via17794MasksChunk23)⟩,
   ⟨13,
    (packedWordAppend 17680 candidate27AlternativeMask862Via17794MasksChunk24
      candidate27AlternativeMask862Via17794MasksChunk25)⟩,
   ⟨14,
    (packedWordAppend 17788 candidate27AlternativeMask862Via17794MasksChunk26
      candidate27AlternativeMask862Via17794MasksChunk27)⟩]

/-- Chunk 29 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk29 : List ShiftMaskRow :=
  [⟨15,
      (packedWordAppend 17768
        (packedWordAppend 8884
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000200000000000000000002000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000002000000000000000000000000,
                  0x0000002000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000,
                  0x0000000000000000000000000002000000000000000000000000000200000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000002000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000002000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000002000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000020000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000002000000000000000000002000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000200000000000000000000000200000,
                  0x0000000000000002000000000000000000000000000000000000000000002000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0020000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000200020000000000000000000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000200200000000
                ]
              freelyPackedNat%[
                  0x20000000000,
                  0x0000000200000000000020000000000000000000000000000000000200000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8884
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000002000000000000000002000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000020000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000200000020000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020020000000000000000020000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000020000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000002002000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000200000000000000000000000,
                  0x0000200000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020002,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000
                ]))))⟩]

/-- Chunk 30 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk30 : List ShiftMaskRow :=
  [⟨16,
      (packedWordAppend 17784
        (packedWordAppend 8892
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0020000000000000000000000200000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000002000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000020000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000000000000000020000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000002000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000200000000
                ])))
        (packedWordAppend 8892
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000
                ]
              freelyPackedNat%[
                  0x20000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000002000020000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000002000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000020000200,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000020000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000000000000020002000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000020000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000200000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000002000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 31 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk31 : List ShiftMaskRow :=
  [⟨17,
      (packedWordAppend 17740
        (packedWordAppend 8872
          (packedWordAppend 4436
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000002000000000000000000002000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000002000000000000000000002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4436
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000200000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8868
          (packedWordAppend 4436
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x20000020000000000000200000000000000000000,
                  0x0000000000000000000002000000000000002000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000200000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000,
                  0x0000200000000000000000000000000000000000000000000000000000020000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4432
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x2000000000000002000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000002000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000020
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000
                ]))))⟩]

/-- Chunk 32 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk32 : List ShiftMaskRow :=
  [⟨18,
      (packedWordAppend 17044
        (packedWordAppend 8520
          (packedWordAppend 4260
            (packedWordAppend 2132
              freelyPackedNat%[
                  0x200000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000002000000
                ]
              freelyPackedNat%[
                  0x20000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2128
              freelyPackedNat%[
                  0x20000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4260
            (packedWordAppend 2128
              freelyPackedNat%[
                  0x20000002000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000020000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2128
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000020000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002020000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000
                ])))
        (packedWordAppend 8520
          (packedWordAppend 4260
            (packedWordAppend 2132
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2128
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000200000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4260
            (packedWordAppend 2128
              freelyPackedNat%[
                  0x2000000200000000000002,
                  0x0000000000000000000000000000000002000000200000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2128
              freelyPackedNat%[
                  0x20,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000020000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 33 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk33 : List ShiftMaskRow :=
  [⟨19,
      (packedWordAppend 17688
        (packedWordAppend 8844
          (packedWordAppend 4420
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4420
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000200,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8844
          (packedWordAppend 4420
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000200002000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4420
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x200002000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 34 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk34 : List ShiftMaskRow :=
  [⟨20,
      (packedWordAppend 17372
        (packedWordAppend 8688
          (packedWordAppend 4344
            (packedWordAppend 2172
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000002000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000
                ])
            (packedWordAppend 2172
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4344
            (packedWordAppend 2172 0x0
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2172
              freelyPackedNat%[
                  0x200000000000000000000000000020000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8684
          (packedWordAppend 4344
            (packedWordAppend 2172
              freelyPackedNat%[
                  0x200000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2172
              freelyPackedNat%[
                  0x20000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000020000000000200000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000
                ]))
          (packedWordAppend 4340
            (packedWordAppend 2172
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000
                ])
            (packedWordAppend 2168
              freelyPackedNat%[
                  0x20000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 35 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk35 : List ShiftMaskRow :=
  [⟨21,
      (packedWordAppend 17768
        (packedWordAppend 8884
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000200000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000020000000000,
                  0x0020000000000000000000020000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000002000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000022000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000002000000000000000002
                ])))
        (packedWordAppend 8884
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200
                ]
              freelyPackedNat%[
                  0x20000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000020000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000220000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000200000000000000000000200,
                  0x0000000000000000000000000000000000000000200000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 36 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk36 : List ShiftMaskRow :=
  [⟨22,
      (packedWordAppend 17348
        (packedWordAppend 8672
          (packedWordAppend 4336
            (packedWordAppend 2168
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000,
                  0x0000000000000000000000200000002000000000000000020000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000
                ])
            (packedWordAppend 2168
              freelyPackedNat%[
                  0x200000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000002000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000
                ]))
          (packedWordAppend 4336
            (packedWordAppend 2168 0x0
              freelyPackedNat%[
                  0x200000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2168
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000
                ])))
        (packedWordAppend 8672
          (packedWordAppend 4336
            (packedWordAppend 2168
              freelyPackedNat%[
                  0x20000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2168
              freelyPackedNat%[
                  0x20000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x200000000000000000000000000000000000000000000000000000000000000000000))
          (packedWordAppend 4336
            (packedWordAppend 2168
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2168
              freelyPackedNat%[
                  0x200000000000000000000000000000002000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000200000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000002000000200000000000000000
                ]))))⟩]

/-- Chunk 37 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk37 : List ShiftMaskRow :=
  [⟨23,
      (packedWordAppend 17728
        (packedWordAppend 8864
          (packedWordAppend 4432
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x2000000000000000000000000000000002000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2216 0x0
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4432
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000000020,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8864
          (packedWordAppend 4432
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x20000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2216 0x2000000000000000000000000000
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000
                ]))
          (packedWordAppend 4432
            (packedWordAppend 2216 0x0
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000200000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2216 0x0
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩,
    ⟨24,
      (packedWordAppend 17152
        (packedWordAppend 8576
          (packedWordAppend 4288
            (packedWordAppend 2144
              freelyPackedNat%[
                  0x2000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2144
              freelyPackedNat%[
                  0x200000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4288
            (packedWordAppend 2144 0x0
              freelyPackedNat%[
                  0x200,
                  0x0000000000020000000000000000000000000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2144
              freelyPackedNat%[
                  0x200000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8576
          (packedWordAppend 4288
            (packedWordAppend 2144
              freelyPackedNat%[
                  0x200000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2144
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000020000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4288
            (packedWordAppend 2144
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2144
              freelyPackedNat%[
                  0x20000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0))))⟩]

/-- Chunk 38 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk38 : List ShiftMaskRow :=
  [⟨25,
      (packedWordAppend 17488
        (packedWordAppend 8744
          (packedWordAppend 4372
            (packedWordAppend 2188
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x2000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0))
          (packedWordAppend 4372
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x2000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8744
          (packedWordAppend 4372
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2184 0x0
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4372
            (packedWordAppend 2184 0x0
              freelyPackedNat%[
                  0x200,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000
                ])
            (packedWordAppend 2184 0x0
              freelyPackedNat%[
                  0x2000000000000000000000000000200000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩,
    ⟨26,
      (packedWordAppend 12440
        (packedWordAppend 6220
          (packedWordAppend 3112
            freelyPackedNat%[
                0x2000000000,
                3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000002000000,
                0x0000000000000000000000000000000000020000000000000000000000000000,
                7 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000,
                10 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3108 0x0 0x0))
        (packedWordAppend 6220 (packedWordAppend 3108 0x0 0x0)
          (packedWordAppend 3108
            freelyPackedNat%[
                0x200000000000000000000,
                7 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000000000000000000,
                4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000002000000000000000000000000000000000000000000020000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])))⟩,
    ⟨27,
      (packedWordAppend 17444
        (packedWordAppend 8724
          (packedWordAppend 4360
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x2000000000000000002000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x20000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0))
          (packedWordAppend 4360
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2180 0x0 0x0)))
        (packedWordAppend 8720
          (packedWordAppend 4360
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x200000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2180 0x0
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4360
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x200,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0))))⟩]

/-- Chunk 39 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk39 : List ShiftMaskRow :=
  [⟨28,
      (packedWordAppend 15004
        (packedWordAppend 7500
          (packedWordAppend 3752
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000,
                6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000002000,
                0x0000000000000000000000000000000000000000000200000000000000000000,
                4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000002000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000000000,
                6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000200000000000000000000000000000000000000000000000000000000,
                5 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3748
            freelyPackedNat%[
                0x20000000000000000000000000000000000,
                11 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000002000000000000000000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000200000000000000000000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000002000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000
              ]))
        (packedWordAppend 7500
          (packedWordAppend 3752
            freelyPackedNat%[
                0x2000000000000000000000000000,
                4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000002000000000000000000,
                7 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000,
                5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000200000000000000000000000,
                7 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3748
            freelyPackedNat%[
                0x2000000000000000000200000000000000000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x200000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000200000000000000000000000000000000000000000000,
                3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000020000000000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])))⟩,
    ⟨29,
      (packedWordAppend 16372
        (packedWordAppend 8188
          (packedWordAppend 4092
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000000000000000000000,
                8 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000002000000000000000000000000000000000000000000000000000,
                6 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x20,
                0x0000000000000000000000000000000000000000000000000000000002000000,
                7 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 4092
            freelyPackedNat%[
                0x2000,
                15 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0))
        (packedWordAppend 8184
          (packedWordAppend 4092
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000,
                6 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x200000000,
                7 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 4092 0x0
            freelyPackedNat%[
                0x200000000000000000000000000000000000002000000000000000,
                9 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])))⟩,
    ⟨30,
      (packedWordAppend 16824
        (packedWordAppend 8412
          (packedWordAppend 4204
            (packedWordAppend 2104
              freelyPackedNat%[
                  0x20000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000002000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2100
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4204 (packedWordAppend 2104 0x0 0x0)
            (packedWordAppend 2100
              freelyPackedNat%[
                  0x2000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8412
          (packedWordAppend 4204
            (packedWordAppend 2104
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2100
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0))
          (packedWordAppend 4204
            (packedWordAppend 2104
              freelyPackedNat%[
                  0x20000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2100
              0x20000000000000000000000000000000000000000000000000000000000 0x0))))⟩]

/-- Chunk 40 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk40 : List ShiftMaskRow :=
  [⟨31,
      (packedWordAppend 16944
        (packedWordAppend 8472
          (packedWordAppend 4236
            (packedWordAppend 2116
              freelyPackedNat%[
                  0x200000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000
                ]
              0x0)
            (packedWordAppend 2116 0x0
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4236
            (packedWordAppend 2116 0x0
              freelyPackedNat%[
                  0x2000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2116 0x0 0x200000000000000000000000000000000000)))
        (packedWordAppend 8472
          (packedWordAppend 4236 (packedWordAppend 2116 0x0 0x0)
            (packedWordAppend 2116 0x0
              freelyPackedNat%[
                  0x2000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4236 (packedWordAppend 2116 0x0 0x0)
            (packedWordAppend 2116 0x0 0x0))))⟩,
    ⟨32,
      (packedWordAppend 10868
        (packedWordAppend 5432
          (packedWordAppend 2716
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000,
                10 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 2716 0x0 0x0))
        (packedWordAppend 5432
          (packedWordAppend 2716
            freelyPackedNat%[
                0x20000000000000000000000000000,
                8 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x200000000000000000000000,
                6 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 2716
            freelyPackedNat%[
                0x20000000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)))⟩,
    ⟨33,
      (packedWordAppend 15692
        (packedWordAppend 7848
          (packedWordAppend 3924
            freelyPackedNat%[
                0x200000000000000000000,
                15 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 3924 0x0 0x0))
        (packedWordAppend 7844
          (packedWordAppend 3924
            freelyPackedNat%[
                0x20000000000000000000000000000000000000,
                14 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 3920
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000000000000000000,
                9 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)))⟩,
    ⟨34,
      (packedWordAppend 10940
        (packedWordAppend 5472
          (packedWordAppend 2736
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000,
                10 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x200000000000000000000000000000000000000,
                6 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 2736 0x0 0x0))
        (packedWordAppend 5468 (packedWordAppend 2736 0x0 0x0)
          (packedWordAppend 2732 0x0 0x0)))⟩,
    ⟨35,
      (packedWordAppend 16788
        (packedWordAppend 8396
          (packedWordAppend 4196
            (packedWordAppend 2100
              freelyPackedNat%[
                  0x2000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2096 0x0 0x0))
          (packedWordAppend 4196
            (packedWordAppend 2100
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2096
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8392
          (packedWordAppend 4196 (packedWordAppend 2100 0x0 0x0)
            (packedWordAppend 2096
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000002000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4196
            (packedWordAppend 2096 0x0
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2096 0x0 0x0))))⟩,
    ⟨36,
      freelyPackedNat%[
          0x2000000000000000000000000000000000000000000,
          21 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000200000000000000000000000000000000000000000000000000,
          9 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨38,
      (packedWordAppend 9972
        (packedWordAppend 4988
          (packedWordAppend 2492
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000000000,
                9 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 2492 0x0 0x0))
        (packedWordAppend 4984 (packedWordAppend 2492 0x0 0x0)
          (packedWordAppend 2492
            freelyPackedNat%[
                0x20000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)))⟩]

/-- Chunk 41 of the table `candidate27AlternativeMask862Via17794Masks`. -/
private def candidate27AlternativeMask862Via17794MasksChunk41 : List ShiftMaskRow :=
  [⟨39,
      freelyPackedNat%[
          0x2000000000000000000000000000000000000000,
          15 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000020000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000200000000000000000000000000000000000000000000,
          41 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨41,
      (packedWordAppend 16176
        (packedWordAppend 8088
          (packedWordAppend 4044
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000000000,
                15 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 4044 0x0 0x0))
        (packedWordAppend 8088 (packedWordAppend 4044 0x0 0x0)
          (packedWordAppend 4044 0x0 0x0)))⟩,
    ⟨42,
      (packedWordAppend 15096
        (packedWordAppend 7548
          (packedWordAppend 3772
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000000000,
                14 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 3772 0x0 0x0))
        (packedWordAppend 7548
          (packedWordAppend 3772 0x0
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000000,
                10 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3772 0x2000000000000000000000000000000000000000000000000000000
            freelyPackedNat%[
                0x200000,
                8 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000002000000000000000000000000000000000000000,
                4 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])))⟩,
    ⟨43,
      (packedWordAppend 11444
        (packedWordAppend 5724
          (packedWordAppend 2860
            freelyPackedNat%[
                0x200000000000,
                11 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 2860 0x0 0x0))
        (packedWordAppend 5720 (packedWordAppend 2860 0x0 0x0)
          (packedWordAppend 2860 0x0 0x0)))⟩,
    ⟨44,
      freelyPackedNat%[
          0x20000000000000000000000000000000,
          17 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000200000000000000000000000000000000000,
          11 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨45,
      freelyPackedNat%[
          0x2000000,
          30 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨59,
      (packedWordAppend 10712
        (packedWordAppend 5356
          (packedWordAppend 2680
            freelyPackedNat%[
                0x200000000000000000000000000000,
                10 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 2676 0x0 0x0))
        (packedWordAppend 5356 (packedWordAppend 2676 0x0 0x0)
          (packedWordAppend 2676 0x0 0x0)))⟩]

private def candidate27AlternativeMask862Via17794Masks : List ShiftMaskRow :=
  candidate27AlternativeMask862Via17794MasksChunk28 ++
    candidate27AlternativeMask862Via17794MasksChunk29 ++
    candidate27AlternativeMask862Via17794MasksChunk30 ++
    candidate27AlternativeMask862Via17794MasksChunk31 ++
    candidate27AlternativeMask862Via17794MasksChunk32 ++
    candidate27AlternativeMask862Via17794MasksChunk33 ++
    candidate27AlternativeMask862Via17794MasksChunk34 ++
    candidate27AlternativeMask862Via17794MasksChunk35 ++
    candidate27AlternativeMask862Via17794MasksChunk36 ++
    candidate27AlternativeMask862Via17794MasksChunk37 ++
    candidate27AlternativeMask862Via17794MasksChunk38 ++
    candidate27AlternativeMask862Via17794MasksChunk39 ++
    candidate27AlternativeMask862Via17794MasksChunk40 ++
    candidate27AlternativeMask862Via17794MasksChunk41
private def candidate27AlternativeMask862Via17794Rows (r : Fin 35588) : Fin 1 × ℕ :=
  (0, ShiftMaskRow.select candidate27AlternativeMask862Via17794Masks r.val)
private def candidate27AlternativeMask862Via17794Tail :=
  periodicSquarefreeChoiceTail (P := 35588) (by decide)
    (fun _ : Fin 1 ↦ candidate27AlternativeMask862Via17794Option0)
    candidate27AlternativeMask862Via17794Rows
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
          candidate27RadicalWord35588D17794D4Criterion 975 29817 (by decide)
          candidate27RadicalWord35588D17794D4Values
          candidate27AlternativeMask862Via17794Masks (by decide +kernel)
          (by decide +kernel) (by decide +kernel) r hr
      simpa only [candidate27AlternativeMask862Via17794Rows,
        candidate27AlternativeMask862Via17794Option0, candidate27OrdinaryOption,
        DetSeventyFourLocalCriterion.radical, Bool.true_and, Nat.cast_one, mul_one,
        one_mul] using hg)

private def candidate27AlternativeMask862Via17794Quartic : SplitBinaryQuartic :=
  ⟨-1, -3, -1, -1, 5, 4, 29⟩
private def candidate27AlternativeMask862Via17794Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (2, 0), (0, 1), (-1, 1), (1, 1), (-2, 1), (3, 0), (2, 1), (-3, 1),
    (4, 0), (3, 1), (-4, 1), (0, 2), (-1, 2), (4, 1), (-2, 2), (5, 0), (-5, 1), (2, 2),
    (-3, 2), (3, 2), (-6, 1), (-5, 2)]

theorem candidate27AlternativeMask862Via17794_universal_of_comp {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 862).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 862) (B :=
        candidate27AlternativeMask862Via17794Quartic.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27AlternativeMask862Via17794Quartic
      candidate27AlternativeMask862Via17794Tail sharedBinaryWindowBasisR512 91730 15
      candidate27AlternativeMask862Via17794Pairs splitPrimeWindowExceptions _
      (fun e he _ ↦ splitPrimeWindowException_mem e he) (by decide +kernel) hc f he
  intro r
  exact
    ShiftMaskRow.selectedCost_le candidate27AlternativeMask862Via17794Masks
      (fun w ↦ (975 * w ^ 2 + 36) / 37) 91730 (by decide) (by decide +kernel) r.val

end Freely290
