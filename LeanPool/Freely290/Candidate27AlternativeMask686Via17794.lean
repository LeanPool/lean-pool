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

/-! # Candidate 27 alternative mask 686 via 17794

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

private def candidate27AlternativeMask686Via17794Code :
    OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (7, 12, 35)
private def candidate27AlternativeMask686Via17794Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix
        candidate27AlternativeMask686Via17794Code)
      35588 :=
  candidate27OrdinaryOption candidate27RadicalWord35588D17794D4Criterion (by decide) 795
    (by
      intro t w y hy
      exact
        candidate27_represents_of_even_adjugate_coset
          candidate27AlternativeMask686Via17794Code (d := 795) (by decide +kernel)
          (by decide +kernel) w y hy)

/-- Chunk 0 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk0 : ℕ :=
  packedWordAppend 8896
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xccccccccccccceccccccccecccceccccecccccccccccc,
                  0xcceccccccecccccccecccccccccccececccccccccccccececccceccccccccccc,
                  0xececcccceecccceccccccceccccccecccccccecccccecceccceccecccccccccc,
                  0xccccccecccccceeccecceccccccecccecccccceccccececcccccccccccccccec,
                  0xccccccceccccccccccccccccccccccccccceccccceecccccceccccccececcccc,
                  0xcecccccceccccecccccccceccececcccceccccccecccccccccccceecccccccec,
                  0xccceeccccccccceccccecccccecccccecccecccecccccecccccccccceccceccc,
                  0xccececccccccccccceccccccccccccececcccecccccccccceccceccccceccccc,
                  0xcccccccccceccccccccccccccceccceecccccceccccccccccceccccccccccecc
                ]
              freelyPackedNat%[
                  0xcceccccceccccccecccccccececceccceccccccecccc,
                  0xececcceccccceecccccceccccccccccccccececccecceccececcccecccccccce,
                  0xccccecccccccceccccecccccccccccccccccccccecccccceccccccceccccceec,
                  0xeccccccecccccccccccecccccccccccecccccceeececcecccccccccccccceccc,
                  0xcccccccccecccecccecccccccececcccccccceecccccccccecccccccccececec,
                  0xcceeccccccececcecccccccccccccccccecceccccccecccccccccccccceccccc,
                  0xccecccccecccccccecccceecccccccccecccceccccccecccccccceccccecccce,
                  0xcccccccecccccceccccceecccccccececceeccecccccccccccecccccccccccee,
                  0xccecceecceccecccccccccceccceececcccccccceccccccceecccccccceccccc
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xccccecccccccccceccccccccceeeccccceeccccccecc,
                  0xccecececccccceccceececcccccccccccccccccccccccecccccccecccccecccc,
                  0xcecccccccccccccecccecccccccccccecccccccccccceccccceccccccccccccc,
                  0xcccccccceeccccccececcecccccccccccccecccccceccccccecccccccccceccc,
                  0xcccccccccccccceecccccccccccecccecccccccccccececccccccccccccccccc,
                  0xcccccccecccceeeccccceccccccccccccccececcccccecccecceccccccecccec,
                  0xcccccecccccceccccccccccccecccecccceccccecccccceccccccccecccccccc,
                  0xcccececcccccccccccccccccceccccccecccccceeccccccecccceecceccccccc,
                  0xcccceccccccccccccccceccececcccecccecccccccccceccccccccccccccccec
                ]
              freelyPackedNat%[
                  0xceecccccccccecccccccccceccccccccceccccccccce,
                  0xcccccccceccccccececcecececccccccccceecccceccceccececcccccccccccc,
                  0xcccccccccccceecccccccecccccccccccecececccccccccceecccccceccccccc,
                  0xcccceccccccceccecccecccccceccccccecccccccccecccccccccccccccccccc,
                  0xcccceccccceecceccecccecccccccccccececccccccccecccecceccccccccecc,
                  0xcccccccccecccccccccccccccccccccecccccceeccccccecccccceccccccccec,
                  0xccccceccceccecccceccccccccccccccccccccececceecccccccccccceeccccc,
                  0xccececcecccccccecccccccececcceccccceccccccceccecccccccccececcccc,
                  0xeececcecccecccccccccccecccceccccccecccccceccccccccccecccccccccce
                ]))
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xecccccccccccccccccceeecccccccceccccccccccccc,
                  0xccccccceccccecccceeececcceecccccccccccecccccccccceccceccecccecce,
                  0xcccceccccceccccccecccccccccecceccccccececccccecccccecececceccccc,
                  0xcceeccccecccecccceccccecccccccccceccceccccceeeccccceeccccccccccc,
                  0xcccccccccccccccccccccccccccccccceccecccccccccceccceeccccccccccce,
                  0xcccccccceccccccccecccccccccccccccccccccccccccccceecceccccccccccc,
                  0xececcccececcccccecccccccccceccccceccccccccccccccccccccccccecccec,
                  0xccccececcccceccccccceccccececccccccccccccececccceccccccccccccccc,
                  0xcccceccccceeeccccceccccceecccccccccccceccccccccccccccccceccceccc
                ]
              freelyPackedNat%[
                  0xcceccceccccccecccccccccccccccccccceccececccc,
                  0xcccccccccccccceccccccccccccccccccccccccecccecccccccecccccceccccc,
                  0xccccccceececccccceccceeccccccccccccccccccccecccceecceccececcccce,
                  0xcccccecccccccceccccceccccccccceccccecccccccccccceccecccecccccecc,
                  0xccccccececccecceccccccccceccccccccccccceccceccececcccecccccccccc,
                  0xeccceccccccccccccccccccccceccccccececccccccccceccccccccccccccccc,
                  0xccececcccceecccccceccccccccccccccccccccececceecceccceccccccccccc,
                  0xccecccccccccecceecceccecccccceccccccccececcececccccccccccccecccc,
                  0xcccccccecccccccccccccccccccccecccccceeccccceccccccccccccececcccc
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xccccccceccecccceccccccccecccccccccceececcccc,
                  0xccccccccccceecccccccececccccccccceccccccccceccccccccceeccecccecc,
                  0xccccccccccecececccccceccccececceccccccceeccccccccccccccccccccccc,
                  0xcccccceccccccccceecccccccecccccceccccceecccccccceccceecccccccccc,
                  0xccccceccccccccceeeccccceeccccceccccccccccccccecccceccccccceccecc,
                  0xccececccccccccccccecccecceccccccccceccceccceeccccccececccccccccc,
                  0xeccccccccceccccecccceccccccccccccccccccccececcccccccccccceccccee,
                  0xccecccccccccceccccccccccccccccecceccccccececccceeccccccccccccecc,
                  0xcccccceccccecccecccecccccccccccccecccccceccccceecccccccccccceccc
                ]
              freelyPackedNat%[
                  0xecccccccccececcccecccccccecccccecccecceccccc,
                  0xcccccccccccceccccccccceccccccceecccccceccccccccccccccccccccccecc,
                  0xcceccccccccecccceccccccececcececcccccccccccecccccccccecceecccccc,
                  0xeccccccccccccccccccceecceccecccccceccccccecececcccecccccceccccec,
                  0xcccccceeccccecccccccccccccccccccccccccccceccccceecccccccccccccce,
                  0xccccecccccccccceccceececcccccccccccceccccecccccccccccecccccccecc,
                  0xccccccccccccccccceeccccccccceccccecccccecccccceccccccccceccecccc,
                  0xcccccceccceececceccceccecccccccecccccccccccccceccccecccccccccccc,
                  0xccecccccececcccccecccccceccccecececccccccccccccccccccccccccccccc
                ]))

/-- Chunk 1 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk1 : ℕ :=
  packedWordAppend 8896
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xececcccceececceeccccccccccccecccccccccccccee,
                  0xcceccceccecccccceccccccccccecceccccccccceccccccececcccccececcccc,
                  0xcccceccccccccccccccccccccececcccccccccccccceccccccccccccccccceec,
                  0xcccccccccceeeccccccccccccecccccccecccccccceccececccceecccccececc,
                  0xccccccccccecccccccececccecccccccccccccccceccceccccceecccccceccec,
                  0xceccccccccccccccceccccecccccceccccccceeccccecccecccccccccccccccc,
                  0xcccccccccccccceeecccccceccccccccccceeccccccccceccccecccccceccccc,
                  0xcccccccceccccecececccccccccceccccceecccccccecccccecccccceccccccc,
                  0xececccecccccecccccceeccccceccccccececcccceeccccecececccccccccccc
                ]
              freelyPackedNat%[
                  0xcccccccceccccccccceccccccccccecccecccccccccc,
                  0xcccceccccccccccceeccecccccceccccccecccccccccccccecccccccccecccec,
                  0xceeecccccccccccccccccccccccccccccecccccccccccececccecccccccccecc,
                  0xecccecccccccccccececccecceccececccccccccccceccccccccceccecccccce,
                  0xccccccccccccccccccccececcccceecccccceccccceecccccccccccceccecccc,
                  0xccccccccccccccecccceeccecccccccccccccccceccccccccccecceecceccccc,
                  0xcecccccceccceccccccccccccecccecceccccccccececccccccccecccccccccc,
                  0xcccccecccceccceccccecccccccccccccccecccccccccceecccccecccccccecc,
                  0xccceccccccccccccccececccccccccccccccceccccccecececcececccccecccc
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xcecccccccceccccecccccccecceccccccccccecccccc,
                  0xeccecceeccecccccccccececcccccccccceccceccecccccccccccccccccecccc,
                  0xecccccccccccccccecccecccccccecccccccccccccccccccccceccccccccccee,
                  0xceccccecccccccceccececccccccceccceeccccceccccceecccccccccccccecc,
                  0xcccccccecccccceccccccccceeccccceccceccecccccccceccccccececcccecc,
                  0xcceccccccceccccccccccccececccccccccccccccecccccccccececccccccccc,
                  0xcccccccceeececcccccecccccceccccecccccccccccecccccceeeccccccecccc,
                  0xccccccceeccccccccceccccccccccecceccccecccccccccccecccecccccceccc,
                  0xcccccceccceccceeccccccccccccccccccccecccceccceccececcccecccccccc
                ]
              freelyPackedNat%[
                  0xccecccccccccceeccccccecccccceccccecccccccccc,
                  0xecccecccccccecccccccceccecccccccccccccececcccccccccceecccccccece,
                  0xccecccecccccceccccececccccccccecccecceeccccccccccccccccccccecccc,
                  0xcccccecccccccccceeccccccccccccceccccecccccccccceccceccccceeccccc,
                  0xceeccccccccccccecccccccccecccecceccccecccccccccccececcccececcccc,
                  0xeeccccccccccccecccccccccccccecceccceccccccceccccceccccceeccecccc,
                  0xccccceccccccecccccccecceccecececcecccccccccccccccccecccccccccecc,
                  0xcccccccccccccccccccccccccceccccccccccccccecccccccceccceeccccccec,
                  0xcccccccecccccccccceececceeccccccecccccceccccccccccccccccecccecce
                ]))
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xcccceccccceccccceccceccecccccccccccccecececc,
                  0xceecccceccccccccccccccecccccecccccccceccccecccccccccccccccccccce,
                  0xccccccceccccccceccccecccecccccceccceececcccccccccccceccececccccc,
                  0xececccccccccceccccccccccccccecccceeccecccecccccccececccccccccccc,
                  0xceccceccecceccccccececcccceccccccccccccccccccccecccccecccccceccc,
                  0xccceccccccccccccccecccccececcccceecccccccccccceccecccccccccceecc,
                  0xcccceccccccccecccccccccececccceccccccceccccceeccccccccceccccccec,
                  0xcceccecccccccccccccccceecccccccccecccccccccecccccccccceccccecccc,
                  0xeccccccceecccccccceccececcccccccccccccceccceccccceeecccccecccccc
                ]
              freelyPackedNat%[
                  0xccccccccececcccccecccceccccccccccccccceccece,
                  0xccccceeccccececccccecccccecccccccccceccceccccccecccccccececccecc,
                  0xcccccccccceccccccecccccceccceccceececcecccecccccccccceeccccccccc,
                  0xcceccccccecccccccccceccccccccceeccccccccccccccecccceeececccccccc,
                  0xcccececcccecccccccceccccecccceeccecceeeccccceccccccecccccccececc,
                  0xeecceccccccccccccccccccccccceccccccceccccceccccccccecccccccccccc,
                  0xcccecccccccccceeccccccccecceccccccccccccccccccccccccccceecccccce,
                  0xecccccccccccccccecccccceccccccccccccccccccccccccceccccccccccceec,
                  0xccccccccccccccccccccececcceccccccccceccccececccccccccceccecceecc
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0xecceccccccccccccccecccccccececcecccccccceccc,
                  0xceccccccececccceccccccccccccccccccccceeccccccccccccccccccceccccc,
                  0xcccccccceececcccccccccccccccececcccecccccceecccccceccccceccccccc,
                  0xcccecccecceccccccccccccceccceccccccccceccccccccceccccccccccecccc,
                  0xeccccecececcccccccccceccccecccecccccccccccccccccccceccceccccccec,
                  0xcccccecccccccecccceeccecccccccccceccccccceccccccccccccceccccecec,
                  0xeccceeccccccccccccecccccccccccceeccccccecceccccccecccccccccecccc,
                  0xccecccccceccccccecececccccceccccccecccccccccccccccceccceccececcc,
                  0xcccccccccccccccceccccccccccccccecccccceccccceecccccccceccccececc
                ]
              freelyPackedNat%[
                  0xccccccccccceccecccccceeecccccecccccceccccccc,
                  0xccccccccceccecccccccecccccccececcccccccccecccccecccecccccccccecc,
                  0xcccccecceccccccccceccccccceecccceccceccccccccceccccccccccccccecc,
                  0xccceeeccccccccccccccccccceececcccccccccccceccccecccccccceccccccc,
                  0xcceeccccccccccccccccccceeccccccceccccccccecccccceccccccecccecccc,
                  0xceeccecceecccccccccccccccccccccececceccceccecccccccecccccecccecc,
                  0xececccccccccccccccecccecccccecccccccecccccccccccceeecccccccceccc,
                  0xecceccccccccccccccccecccccceeccecceeeccccccccccccccccccccececccc,
                  0xccccccccceccccecccccccccccccccccceecccccccccccccceccccceececccce
                ]))

/-- Chunk 2 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk2 : ℕ :=
  packedWordAppend 8884
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000020000022020000200000000000002,
                  0x0000000020000200000000000000000002000000200000002000000000000020,
                  0x0000000000002020000200000000000200000002000002000000020000002000,
                  0x0000000000200200020020000000000000000200000022002002000000000020,
                  0x0000020000202000000000000000000000000020000000000000000000000000,
                  0x0020000020000000200000020200000020000002000020000000020020200000,
                  0x2000000200000000000022000000020000220000000002000020000020000020,
                  0x0020002000002000000000020002000002000000000000002000000000000002,
                  0x0000200000000002000200000000000000000000020000000000000002000220
                ]
              freelyPackedNat%[
                  0x20000000000020000000000200000000002000,
                  0x0002000000020200200020000002000000200020000022000000200000000000,
                  0x0002020002002002020000200000000200002000000002000000000000000000,
                  0x0000000020000002000000020000020020000002000000000002000000000002,
                  0x0000002220200000000000000000200000000000020002000200000002020000,
                  0x0000022000000000200000000020202000220000002020020000000000000000,
                  0x0200000000020000000000000020000000200000200000002000022000000000,
                  0x2000020000002000000002000000000200000002000000200000220000000002,
                  0x0022002000000000000000000000002200200020020020000000000200022020
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000220000000020000000000000000,
                  0x0000200000000022200000220000002000020202000000200022020000000000,
                  0x0000000000000020000000200000200000200000000000002000200000000000,
                  0x2000000000000200000200000000000000000000022000000002002000000000,
                  0x0000000000020000002000000000020000000000000000022000000000000000,
                  0x2000000000002020000000000000000000000000000002200000020000000000,
                  0x0000202000000200020020000002000200000020000002000000000000000020,
                  0x0002000020000002000000002000000000000020000000000000000000200000,
                  0x0200000020000000200002200200000000000200000000000000020020200002
                ]
              freelyPackedNat%[
                  0x2000000000020000000000000000200220000000,
                  0x0020000000000200000000020000000002000000002000000202002020200000,
                  0x0000022000000002002020000000000000000000000000020000000200000000,
                  0x0002000200000000002200000020000000000020000000200200020000002000,
                  0x0002000000000200000000000000000000000020000022002000000200000000,
                  0x0002020000000002000200200000000200000000000000000000000000000000,
                  0x0200000022000000200000020000000020000002000200200002000000000000,
                  0x0000000020200020000000000002200000000020020000000200000000020002,
                  0x0000020000000200200000000020200000220200200020000000000020000200
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000002000000000022000000000,
                  0x0000000000200000000020000000000000000000020000000002200200022000,
                  0x0000000020000000000200020020002002000020000020000002000000000200,
                  0x2000000002000002000002000200200000002200000000200002000020000000,
                  0x0002000200000222000002000000000000000000000000000000000000000000,
                  0x0020020000000000200022000000000002000000000000000002000000000000,
                  0x0000000000000000002200200000000000202000020200000020000000000200,
                  0x0002000000000000000000000000200020000000200000200000002000020200,
                  0x0000000000020200002000000000000000000020000022000000200000220000
                ]
              freelyPackedNat%[
                  0x20000000000000000020002000002000200,
                  0x0000200000000000000000000200200000000000000000000000000000000000,
                  0x0000000000200020000000200000020000000000002002000000200022000000,
                  0x0000000000000020000220020000200000200000200000000200000200000000,
                  0x0200000000000000000200200020000020000000020200020020000000002000,
                  0x0000000000200020000200000000000000020002000000000000000000000200,
                  0x0000202000000000020000000000000000000200000002200000020000000000,
                  0x0000000000002002200200020000000000000200000000020002002002000000,
                  0x2000000002020020200000000000002000000000002000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000220000020000000000000000000000000002,
                  0x0020000200000000200000000002202000000000000000022000000020200000,
                  0x0000020000000002000000000220020002000000000000202020000002000000,
                  0x2002000000022000000000000000000000000000002000000000220000000000,
                  0x0000200000220000000020002200000000000000020000000002200000020000,
                  0x0020000000000000000000200000002002000020200000000000002000200200,
                  0x0000000000020002200000020200000000002000000000200002000020000000,
                  0x0000000000000202000000000000020000020020000000000200000000000000,
                  0x0020020000002020000220000000000002000000002000020002000200000000
                ]
              freelyPackedNat%[
                  0x20000002000002200000000000020002000000,
                  0x0002000000200000002000000000200000000000000000000200000000000000,
                  0x0002000000020000000000000000000000200002000000002000020000002020,
                  0x0202000000000000200000000020022000000200000000000000000002200200,
                  0x0000000200000020202000020000002000020000000220000200000000000000,
                  0x0000000000000020000022000000000000002000020000000000200022020000,
                  0x0000000002000020000000000000000000200000000000000000002200000000,
                  0x0200000000002000000200000000020020000000000200022020020002002000,
                  0x0000200000000000000200000000000000000002000002020000002000000200
                ]))

/-- Chunk 3 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk3 : ℕ :=
  packedWordAppend 8880
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000000000000002000000,
                  0x0200200220000000000002000000000000022002000200200000020000000000,
                  0x2002000000000200000000200000020200000000020000000000000000000020,
                  0x2000000000000000200000000000000000200000000000022200000000000020,
                  0x0000002000000002002020000220000020000000000000020000000002000200,
                  0x0000000000000020002000002200000020020020000000000000002000020000,
                  0x0020000000220000000020000000000000000000000000000000220000002000,
                  0x0000000002000000000200002000000200000000000002000020202000000000,
                  0x0200000220000000200000200000020000000202000200000200000022000002
                ]
              freelyPackedNat%[
                  0x2020000022000020002000000000000000000,
                  0x0020000000002000000000020002000000000000000000000000002200200000,
                  0x0200000020000000000000200000000020002000200000000000000000000000,
                  0x0000000200000000000002000200000000020020002000000000002020002002,
                  0x0020200000000000020000000002000000000000000000000000000000202000,
                  0x0022000000200000200000000000002002000000000000000000000002200200,
                  0x0000000000000020000000000200220020000002000000200020000000000000,
                  0x0002002000000002020000000002000000000000000200002000200002000000,
                  0x0000000002000000000022000002000000020000020000000000000020200000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000002000200202000002000002000,
                  0x0000000000200000002002000000000020000002002002200200000000000200,
                  0x0000000002000200200000000000000000200002000000000000000200020000,
                  0x0002000000000000000000000020000000000220200002000000002002020000,
                  0x0000200020000002000002200000000000002000000000200000020000000002,
                  0x2000002000200200000000200000020200000000020000000200000000000020,
                  0x2000000000000000200000000000200000000000000000002202000000200000,
                  0x0200002000000000002000000220000000200000000000220000000002000000,
                  0x0000200200002000000000002000200000020000000000000200022000000000
                ]
              freelyPackedNat%[
                  0x20000000020000200002000000000020,
                  0x0000000002200000000000002000020000000000200020000000200000000200,
                  0x2000000000000000000000000000220000000202002000200000020000202000,
                  0x0000002000200020000000000000000000020000000002000000000022000000,
                  0x0000000200002000000000020002000000200000022000000000000200000000,
                  0x0200020020000200000000000200000020200000220000000000002000000000,
                  0x0000200200020000000000000200000220020000000002000000200000002002,
                  0x0020202002000000000000000002000000000000000000000000000000000000,
                  0x0020000000000000000000000020002200000020000000020000000000200200
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000020000002000000000000000020002002000,
                  0x0200000200000200020020000000000000002020002200002000000000000002,
                  0x0000020000000020000200000000000000000000200000002000000020000000,
                  0x0200000020002202000000000000020020000000020200000000002000000000,
                  0x0000000000220020002000000020200000000000002000200200200000020200,
                  0x0002000000000000000000002000000000000200000020000000000000020000,
                  0x0002000002000000000000020020000000000220000002000000002000000000,
                  0x2000000200000002000002200000000020000002000200200000000000000002,
                  0x2000000000200000000000000000000200000000020000000220000000020020
                ]
              freelyPackedNat%[
                  0x2000000000000000200020000022200000200000000,
                  0x0000002020000002000020000000000000002002020000022000000000000200,
                  0x0002000000000020002000000200000000020002000000000000000000020000,
                  0x0020002000220200200020000000000220000000000000000000000000000020,
                  0x0000000002000000000000002000022002000000000002020000200000000200,
                  0x0000000220020022200000200000020000000202002200200000000000000000,
                  0x0000002000000020000020000000020000000000000002000000000022000000,
                  0x0020020000000000000000000000000002200000022000000000000000200000,
                  0x0200000000000000000000000002000000000000200000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000200000000020000202000000000020020002002,
                  0x0020000000000000020000000202002000000002000020000002020000200000,
                  0x0000000000000000220000000000000000000200000000000002202000000000,
                  0x0000000200000020000002200000020000020000000000200020020000000000,
                  0x0002000200000000020000000002000000000020000200002000200000000000,
                  0x2000020002000000000000000000002000200000020000002000000020000020,
                  0x0200000000002000000020000000000000200002000200020000000000000200,
                  0x0000000000220000002002000000200000000020000002000000200000000202,
                  0x0000002000000200000000000000000000200002000000000000000000020000
                ]
              freelyPackedNat%[
                  0x20000022000000002000020200,
                  0x0000000000020020000002220000020000002000000000000000020020000000,
                  0x2000000000200000000002000000000200000000020000000200200000000020,
                  0x0000002200002000200000000000000000000000020000002200000000000000,
                  0x0000022020000000000000200002000000002000000000220000000000000000,
                  0x0002200000002000000002000000200000020002000002200200220000000000,
                  0x0000000000020200200020020000000200000200020020200000000000000020,
                  0x0020000020000000200000000000022000000000200020020000000000000000,
                  0x2000000220020002200000000000000000000202000000000000020000000000
                ]))

/-- Chunk 4 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk4 : ℕ :=
  packedWordAppend 8888
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x22000000000200200000000200000020200002000020,
                  0x0000000000000000000202000000000000000200000000000200000000000000,
                  0x0000202000000002000000200002000000000002000000002000000200000000,
                  0x0000200000000000000000000000200002000000000002000200000000000000,
                  0x0020002000220000000000000000000020000200020020200002000000000020,
                  0x0000000000200000020000002000020000000000200020000000200000000000,
                  0x2000000000000000200000000000000000000200000000200000020000200000,
                  0x0000002000200020000000000000000000020000000002000000000022000000,
                  0x0000000200002000000000020002000002200000022000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000200002000000000002020000202000000200,
                  0x0000000000200000000000002002000000000002000002000000200200000000,
                  0x0200000020000000200200202020020000000000000000020000000002000000,
                  0x0000000000000000000000200000000000000200000000200022000000200000,
                  0x0000000000000002020020000000200000020000000000000000000000020000,
                  0x2000000000000000200200000000000002020000002000020000000000000020,
                  0x0000200000000200002000000000000000000002000000000000000200000000,
                  0x2000000200002000000000000000000202000000202000000000020000000000,
                  0x0000200000200200000000000202000000000000020002002002000000202000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000020000002,
                  0x0000000000000000000000200000020000000000000002000000000002000000,
                  0x2000000000000000000002000020000000200000220000000002000000200020,
                  0x0200000000000000000200000000000000000002000000000020000200002000,
                  0x0000220000000020020200000000000000020000000002220000000000000000,
                  0x0000200000000200002000000000000000200202000000200000020000020000,
                  0x0200000000002000200000000000000200000200000000000000000002000000,
                  0x2000200002020020002000000000002000000000002000000200000000002000,
                  0x0000000200000000000000200000020200000000000202000020000000000000
                ]
              freelyPackedNat%[
                  0x2000020002002220000020000000000000020000020,
                  0x0200000000000000000000000200000002000002000000002000000000000000,
                  0x2000000000002000000002002000000000000000000000000000020000000200,
                  0x0000000000000200000020000000000000000000000000200000000000020000,
                  0x0000000000000000020200020000000002000020000000000002002002200200,
                  0x2000000000000002000000020200200000000200002000000202000020000000,
                  0x0000000000000002000000000000000000000000000000000220000000000000,
                  0x0000020200002000000000000002000000000000000020002000000000000000,
                  0x0000000000000002000000000200000000000000020000202020000000000020
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20002000000000000000000002000200000000000,
                  0x0000000000200000000200000000002000000020000000000000200000020200,
                  0x0020000000000002000000000000020000002002000000000000000000000002,
                  0x0000002000000202000000002000000200000000000000002000200202000000,
                  0x0000000000000200000000000000200000020000002000000002000020000000,
                  0x0000000020020000002220000000000002000000000000000020020000000000,
                  0x0000020200000000002000000000000000000020000000000200000000020000,
                  0x0002200002000200000000020000000000000000000020200000000000000000,
                  0x0002000000000000000000002000000000000000000020000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000002000000200000000002000002,
                  0x2002002200000000000000000000020200200020020000000200000200020020,
                  0x2000000000000000200020000020000000000000000000000200000000200000,
                  0x0000000000000000002000000000020020200000000000000000000200000000,
                  0x0000000200002000000000000000000020000000000000020000022020000200,
                  0x0000000000020000000020000200002000000000000002000000200000002000,
                  0x0000000020200000000000002020000200000000000202000000200002000000,
                  0x0200000000000000200000200000020020000000000000000200000002002002,
                  0x0000002000200000020000202000000000000000020000000020000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000020000002000000202000000,
                  0x2000000000002000000002002020000000000000000000000000000000000200,
                  0x0022000000000200002000000000000000200020000020000000000200020000,
                  0x0202000000000000000000000000020200002000000000020002000000000000,
                  0x0000000002000000000000000200002000000200000000000200000000002000,
                  0x0200000200000000000000202002000000000020000202000000000220000002,
                  0x0000000000000020000000020020200002000000002000020000000020000200,
                  0x0000000000000000000000000000000000200000220000000020000000000020,
                  0x0000000000200000020202000000000000000002000000000000200000000000
                ]
              freelyPackedNat%[
                  0x200000000000020000000000000000000202020,
                  0x0022000000202002000000000000000002002000000200000000000000000000,
                  0x0020000000000000200002000000000020000200000020000000000000200002,
                  0x0000000000000020000000000000020000020000000000000020000000000002,
                  0x0020022000002000000000020000202000000000200000000200000000200000,
                  0x0000200000000002000000000022000000200000020000202000000002000020,
                  0x2000000000000000000000000000000002000002000002000000000000000002,
                  0x0000000000020000000000002000002000000000000000000000020000002020,
                  0x0200000000000002000000200000020000000000200000000000000000020000
                ]))

/-- Chunk 5 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk5 : ℕ :=
  packedWordAppend 8888
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000000000000000200000000000000000000,
                  0x0000000200000020000020000000000000020000000000002002000000200020,
                  0x0000020000002000000000000200020000200002000000200000000200000000,
                  0x0002020000000000000000000200000020000000200000020000000000000000,
                  0x0000200000000000000020020200000000200000000002000000000000000000,
                  0x0020000000002000000000020000000002000000000200000000200000020200,
                  0x2020200000000000200002000200202000000000000000000000000000000000,
                  0x0200000000000002020000000000020000002000000000002000000000020000,
                  0x0000002000000200000000000000000000000000000000000000002200200000
                ]
              freelyPackedNat%[
                  0x2000000000002000000000002000200200000000200,
                  0x0000000002000000000000000000000000000022000000200000020000000000,
                  0x0000020002002000020000000000000000000020200000000000000002000000,
                  0x0020200200000000000000020000020000020000000200200000000020200000,
                  0x2202002000200000000000200002000000200000020000000000200000000000,
                  0x2000000000000000000002000000002000000000000000000000000020000002,
                  0x0200002000000000002000000000000002002000000200002000002000000200,
                  0x0000000000200000020200000200000202020020000000020000200020000200,
                  0x0020000000000200000000000200000220000000000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000200002000000000002,
                  0x0000000020000000000000000000000000000000000000000200200000000000,
                  0x2020000202000000200000000002000002000000000000000000000000200000,
                  0x0000202000000000000020000202000000000000020000002000000000000000,
                  0x0000000000002000002000000200000000000000000000000000000020002000,
                  0x0000002000000200000000000000000000200202000000000000000000200000,
                  0x0000000000000000000200000000000200000020000000000000202000000200,
                  0x0220000000000000000000020000000020020200000200000000000000200000,
                  0x2000000000200002000000000000200200020000020000000020000000020000
                ]
              freelyPackedNat%[
                  0x20000000000000200020020200002000000000,
                  0x0200020000000000000000000002000000200000000000020000000000000000,
                  0x0002020000002000000200000000000000000000202002200200020000000000,
                  0x0000000000000200020020020000002000000002020020200000000000002000,
                  0x0000000020000000000000000000000000000220000000000000000000020000,
                  0x0000000020020000200000000200000000000202000000000000000000000000,
                  0x0200000000000020000000000000000000020020002000000000000202000000,
                  0x0020000202002000000022000000000000000000000000000002000000000220,
                  0x0000002000000200000020000000020000200000000000000020000000000020
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2200000200000000000000200002000000000020,
                  0x0002000000000000000200020000000000002000000002000000202000000000,
                  0x0200000000020000200002000000000000000000002020000000000000200002,
                  0x0002000000000000000000000000000000200000020200002000000000000020,
                  0x0000000200000000000020000000000000200000020000002000000000000200,
                  0x0000000000020200002000000020000020002002000000000000000002000000,
                  0x0002000000002000000200000000000000000000000000020000000020000200,
                  0x0000202002020000000000002000000000200220000002000000000000000000,
                  0x0020020020000002000000202020000200000020000200000000200002000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000,
                  0x0200002000000000020000200000000000000020000200000000000200000002,
                  0x0000000000000000000020000000002000020000000000002000000000200200,
                  0x0000000000000202002000200200000000000000000000002000020000000000,
                  0x0000000000002000000200000020000002000000000000000000000000000000,
                  0x0020200000220200000000000000000000000000000002002000200200000020,
                  0x0000000002002000000000200000020200000020200000000020000000000000,
                  0x0000000202000000000000000200000000000000000020000000000022200000,
                  0x0000000200000002000000002002020000200000000200000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000020000000000000000200000000002000000200,
                  0x0002000000000000000200002000000200000000200002000200000000000000,
                  0x0000000000000000002000000200000000000020000000002000020000002000,
                  0x0000000000200002020200000000002000002000000002000002000000000000,
                  0x0020000000000020000002200000200000020200000020000202020000000000,
                  0x0000000000200000000020000000000200020000000000000020000000000000,
                  0x0020000002000000200000000000000000000000200020000200000000000000,
                  0x0000000000000000000000000002020000000000000200200000000000000020,
                  0x2000200200202000000000000200000000020020000002000000000000000000
                ]
              freelyPackedNat%[
                  0x20200000020000002000000200000000000000020,
                  0x0000000000000000020000000020000000000000000200000000002002200000,
                  0x0000200000020002000000000000200000020000000020000000000020000000,
                  0x0000000020000200020000200000000000000020000000000020000000000000,
                  0x2000000000000000000002000000000000000000200000000202002020000020,
                  0x0000000000000200002000000020020000000000000000020020002000000000,
                  0x0002020000000000020002002000000000000000002000020000000000000002,
                  0x0000000000020000000000000000000000000000000002202000020000000020,
                  0x0202000000002000020000020000022000000000000020000000002000000200
                ]))

/-- Chunk 6 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk6 : ℕ :=
  packedWordAppend 8896
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200020000000000200000000020020000000000000000,
                  0x0200020000020000000200000000000022200000000000000020000000000000,
                  0x0002000000000000022200000000000000000000202000000000000020000000,
                  0x0000000000000000200000000000000020000000020000200000000000002000,
                  0x0000020000200002000000000000002000000200000002000000000000020000,
                  0x0000000002020000000000000000200000000200002000000000000000000000,
                  0x0200000000200000020000000000000000000000020000000000000200000000,
                  0x0000000202000000000000000020000000020000000000000000000000000000,
                  0x0000022000000000000020200000000000002000020000000000020200000000
                ]
              freelyPackedNat%[
                  0x2000000000000200000000200000000000000020,
                  0x0000000002000000000200000000020000000000200000000000200000000000,
                  0x0200000000000000200000000000000000002000002000000000000000200000,
                  0x0000000000200022000000200000000000200000000000000020000000000000,
                  0x0000000200002000200000000000202000000000000000000000000000000002,
                  0x0000000020020200000000000002000020000000000000000000000000000000,
                  0x0000000000020000000000000220200000020000000000020000000000020000,
                  0x0002200002000000000000000000000000000000020002000000020200000000,
                  0x0000000000000000000000202020000000000020000000000000000000000200
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000000020000020000000,
                  0x2000000000000000200002000000000000000200002000020000000200000000,
                  0x0000220000000200002000200000000000200000000000000000022000002000,
                  0x0000000000002020000000000000000022000000000000000000000000000002,
                  0x0000000002000000022000000000002020200000000000202000000000000000,
                  0x0000000002000000020000000000020000000000000000020000000000000000,
                  0x0000000020000020000000000000000000002000000020000000000000000000,
                  0x0000000000000200000000000000000000000000002200000000000000020000,
                  0x0000000202000000000000000000000000000000222000000000000000000002
                ]
              freelyPackedNat%[
                  0x200000000000002000000000000000002000,
                  0x0000000002000200002000000000000000000002000000000002000000000000,
                  0x0000000002000000000000022000000200002000200000000000200000000000,
                  0x0000000202000020000000000000000000000000000000200220000000002000,
                  0x0000000200000000000000000002000000002000000000000020000000000000,
                  0x2000000000002020000000000000000000000000200000000200000000000002,
                  0x0200000000000200000000000000000020000000000000020000000000000000,
                  0x0000000000000000000000000000000000000002002002000000000000000202,
                  0x0000000000000200200000000200000000000200000000000000000000020000
                ]))
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000000200000000200000000000002000,
                  0x0200000000000000000000200002200000000000022000000020200200000000,
                  0x0000000002000200000200000000000000000000002000000200000000000000,
                  0x0000002000000000000000000000000000000000000000002000000000000000,
                  0x0002220000000020000000000000000000000000000002000200022000000000,
                  0x0020000000000000000020000002000020000000000002000000000000000000,
                  0x0202000000000002020200200000002200002000200002000020000000000200,
                  0x0200000000000002200000000000000000000000000000000000000000002002,
                  0x0000000000000022000000000002000000002000000002000000000000000000
                ]
              freelyPackedNat%[
                  0x20002000000000002000000200000000,
                  0x2000000000000000020000000000000000000000000000200000202000002000,
                  0x0000000002020000000000000202000020000000000000000000000000222000,
                  0x0000000022000000000000000000000000000000200020000020002000000000,
                  0x0000000000000000002002020000000000000000002000000000000000000000,
                  0x0002000200000000000000200000000000002020000002000020000000000000,
                  0x0000000200000000200202000002000002000000002000000000000000200002,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000002000020000000000000020000000000000000000000000000202
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000000000,
                  0x0020000000000000000000020000020020000000000000000020000000002002,
                  0x0002000000000000000000002002020000000000000200000000000200000000,
                  0x0000000000000200000002000002000000000000002000000000000000200002,
                  0x0000000020000000000020200000000000000002200000002000000000000000,
                  0x0000000200000000020002000000000000000000200000000000002020000000,
                  0x0000200000000000000000000000000000200000000002000000020000000000,
                  0x0002000000002000220000000000000000000000000000000002200000200000,
                  0x0000000002000000000000000000002020000000000000000000020000000000
                ]
              freelyPackedNat%[
                  0x20002000000020000000000002000000000000000,
                  0x0000200000000000000000000002000000000000020000020020000000000000,
                  0x0000000000000020020000000020000220000000000002000000002000020002,
                  0x0000000000000000000000000000002200000000000000002000000000202000,
                  0x0000000000000000000200200000000000000000200000000000000000220000,
                  0x0020000000000000000000000200000000000002000000000000000020200000,
                  0x0000000200000000000020000000000000000000000000000200200200000000,
                  0x0000020202000000000002000000000000220000200000000000000000000000,
                  0x0000020000002000000000000002000000000000000000022020000000000000
                ]))

/-- Chunk 7 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk7 : ℕ :=
  packedWordAppend 8896
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000000200000002000000000000000000,
                  0x0200000000002000000000000000000000000000000000000000000000020000,
                  0x2000000000000000000000000000002000020000000000000020000020000000,
                  0x0200000000000202020000000000000000000000000000002000000002000022,
                  0x0000000000002000000000000000002000200000000020000000000200200000,
                  0x0000000000020200000020000000000000000000000000000000020000000000,
                  0x0000000000000000000000000220000000000022200000000000020000000200,
                  0x0000002002020000000000020200000000000000000000202000000000000000,
                  0x0000020000000000000000000000000000000000000002000000000000000000
                ]
              freelyPackedNat%[
                  0x2200002000200000000000000000000000000000022,
                  0x0000000200000000000200000000002000020000000000000000000000000002,
                  0x0000000000000000002200000002000000000000200000002020002000000000,
                  0x0002000000000000020200000000000002020000000000000000000000000000,
                  0x0000000000000000020000000000000020000000000002002000000000000020,
                  0x0000000000002000000000000020022200000000000000000000000000000200,
                  0x0000000000020002000000000000200000000000000020000020000000200000,
                  0x0000000200000000020000000002000000000000000000002000000022000000,
                  0x0000002200000000000000020000000000000000002000000000000000000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000000000000002002000000000000020002000,
                  0x0000000002000200200000000202000000000000000000000000020000200020,
                  0x0000000000000000000000000000000200000200000002000000000000000000,
                  0x0020200000000000000002000000000020020200000000000200000000200002,
                  0x0000000000200000000000000000000000200000000000002020000000000020,
                  0x0000000000000000000000000000200000000000000020002000000020000000,
                  0x0000000000000002000000000002020000000000000000202000000000000220,
                  0x0000000000200000000000000200000000000000002000000000000000020002,
                  0x0020000000020000000020000200002000000000000000000002000000000000
                ]
              freelyPackedNat%[
                  0x200000000020200000000000000000002202000,
                  0x0000000000200002000000000002000000220000000200000000000200000000,
                  0x0000000000000000200000000000000000000000000000000000002000200002,
                  0x0000000000000000000020000000020000200000000000000020000000000000,
                  0x0000020000002000020000000000200000000000000000000000200000000000,
                  0x0020200000000000200000000200002000200000000000202000000000000020,
                  0x0220000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000002000002000000022000000000000200000000000002002000,
                  0x0200000000000200000020000000220000000000000000000000000000020000
                ]))
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2020020000000000000000020000000000000000000000000000,
                  0x0000000000200000000000000200000000200002000000000000000000000000,
                  0x0002000022000000000000020000000000000000200000020000200000200000,
                  0x0000200200000000000000020200002000020000000000000000000020000000,
                  0x0200000000000000000000000000000000020000000200002000200000000002,
                  0x2020000000000000200200000000200000000000000000000000000020000200,
                  0x0200000000000002000000000000020000000000000000002000000000000000,
                  0x0000000000020000000000000000000200000000000000200000000000002200
                ]
              freelyPackedNat%[
                  0x2000000000002000000200000000000,
                  0x0000000002000020000000000000220000000000000000200000020000000000,
                  0x0000002200000000000000000000000000000000000200002000000022000000,
                  0x0000020200000000000000000002000000020000020000000000000020200000,
                  0x0200002000000000000000200200000000000002020000000000020000000000,
                  0x0000000000000000000202000200000000000020000000000000200000002200,
                  0x0020002000000000022000000000000000000200000000002000000000000000,
                  0x0000000000000002020200000000000202000020000000020000200000000000,
                  0x2220000000000002000000020000000020000000000000000000000020000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000000000000000000000002,
                  0x0000000000020000000000000000000000000002000000022000000000000000,
                  0x2000000200000000000000000000000002000000000002200000000000000000,
                  0x0000202000000000000000000202000000000000020022000000000000000000,
                  0x0020000000202000000000002000000000000000000200000000000000000000,
                  0x0020000000000000000000000000000000000202000000000000000020200000,
                  0x0000002200000020000020000000000000000020000000000000200020000000,
                  0x0000000000000000000000020000000002020200000000000200002000000000,
                  0x0000000000000002000200000000000002000000020000020020000000000000
                ]
              freelyPackedNat%[
                  0x2000220000000000,
                  0x0020000000000002200000000000000002000000000000000020000000000000,
                  0x0020000000000000000000000000000000000002002000000000000000000000,
                  0x2000000000000002000000000000020000000000000202000000000000020020,
                  0x0000000200000200000020000000000000000200000000000000000000200000,
                  0x0000000000020002000000000200000000000000000000000000000200002000,
                  0x0000000000200000000000000200000022000000000000000000022020000000,
                  0x0000002000000000000000000000000000000000000000000002200000002000,
                  0x0000020000000000000200000000000000002000000000000000000000020000
                ]))

/-- Chunk 8 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk8 : ℕ :=
  packedWordAppend 8888
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000200000000020000000000000000000,
                  0x0200000000000000000200000020000002000000000000020022000000000000,
                  0x0000000000020020000002000000020000000002002000000000000000002000,
                  0x0000002000000000000000000002200000000020000002000000000000000000,
                  0x0000020000002200000000000000000000020200000000000002000000000000,
                  0x0000000000020000000000000000000000200000000000000000000200000000,
                  0x2000000000000000000000000000000000000000200000000000200000000000,
                  0x0000200000000000000000000200000000000000000002000000000000000000,
                  0x0020020000002000000000000000000000002200200200000020002000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000200000000000,
                  0x0020000000000000000000000000000002000000002000002000000000200000,
                  0x0000020000000002000000000200000000000000200000200000000000000200,
                  0x0000000000000000000000000000200000000020000000000000000000000000,
                  0x0000002000020000002000000000000000000000020000000000200000020000,
                  0x0000000000002000000200000020000000000000000000000000000000000200,
                  0x0000000200000020000000000000200000000000000000000000000000000000,
                  0x2000000000000000000002002000000200000000000000000000000200000020
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000000000000000000000000002000000,
                  0x0000000000000000000000000000200000000000000000200000000000020000,
                  0x0000000000000200200000000000000000000000000000000000000000000000,
                  0x0020000000002000000000000000000002000020000200000002000000000000,
                  0x2000000000020000002000000000002000000000002000200200020020000000,
                  0x0000000220200000000020000000200000000020000000000000000000020000,
                  0x0000020000000200000000000000000000000200002020000000000000000000,
                  0x0000000000000200000200000200000000000000000200000000000200000000,
                  0x0000000000200000000000000000000000000000002002000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000020000000000000000000000,
                  0x0000000000002000000000002000000000000000000000000000000000200000,
                  0x0200000000000000000000000200000020000002000200000000000002000000,
                  0x0000000000000002000020000002000000000000000000002020000000000000,
                  0x0000000000000200000000000000000002200200000000000000000000000000,
                  0x0200200000020002000000000000000000000000000200000000000002000000,
                  0x0000000000000020000000002000000000000000000002000000000000002000,
                  0x0020002002000000000000000000000000000200000000000000000000000000,
                  0x0000000000200000020000000000000000000000000000000002000000200000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000000000000200000200020020,
                  0x0020000000000000200000000020002002000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000200000020000002000020,
                  0x0000000000000000000202000200000000000000000000020000200000000000,
                  0x0000200000000000000000000002000000000200000002002002000200000000,
                  0x0002000000000002000000200000000002000000000020000000000000000000,
                  0x0200000000020000000000000000000020000000002000000020000000000000,
                  0x0000000000200020020000002000020000000000000000000000200200000000,
                  0x0000002000002000000200000002200002000200000000000000000000200000
                ]
              freelyPackedNat%[
                  0x200000002200000000000000000000000000000,
                  0x0000000000000020020000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000002200200000000000000000000000000020,
                  0x0000000002000002000000000000000000000000200000000020000000000000,
                  0x0000000200000000000000020000000000000000000000000000000022000000,
                  0x2000002200000000000000000000000000000000000000002000200000020000,
                  0x0000000000000000200200000000000000000000000000000000000000000000,
                  0x0200020000000000000000000000000002002000000200002000000000000000,
                  0x0000020000200000000000000200000000000000200000200000000020000200
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000200000000002000200200,
                  0x0000000200000000000002000200200000020000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000020000002000000000000000002000000000200220,
                  0x0200200000000000000020000200000000000000020000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  0x0000002000000000000020000000000000000000000000200000000000000000,
                  0x0000020000000000200200020000000000000000000000020000002002000000,
                  0x0220000000000000000000000000000020000000002200000002000000000000
                ]
              freelyPackedNat%[
                  0x2000000000200000000000000000000200000000020,
                  0x0000002000000000000000000000200000000000000020000200000000000000,
                  0x0200000020000000000000200000000000200000000000020000000002000000,
                  0x0000000000000000000000002000000000000000000000200200000000000000,
                  0x0000000000000200000000020000002200000000000020000000000000000020,
                  0x0000000000000000000000000000022000000000000000020000000002000000,
                  0x2000000020000020002002000000000000000002000000000200000000200000,
                  0x0000000000000000000000002000000000000020000200000000000002000000,
                  0x0000000000000000200000000000000000000000000000002002002000000000
                ]))

/-- Chunk 9 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk9 : ℕ :=
  packedWordAppend 8884
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000002000000022000000000,
                  0x0000000000000000000000002000002200000000000000000000000000000020,
                  0x0000000000000000000200000000000000002000000000000000000000000000,
                  0x0000000000020000200000200000020000000002000000000000020000002002,
                  0x0002002000000020000000000000000000000000000000000000000200000000,
                  0x0000000200000020000000000000000000000000000000020200000200200000,
                  0x0000000000000000000000000200020000002000000200000000000002000000,
                  0x0000000000000000000200000000000200000000000000000000000000000000,
                  0x0000002000000000000000000200000000000020000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000002000000000000000000000000000,
                  0x0020000000000000000000000000000000022000000200200200000000000000,
                  0x0200002000000200000002200002000200000000000000000000000000000020,
                  0x0000000200000000000220000000002000020000000000000000000000000200,
                  0x0000000000002000000000000002000000000000000000002020002000000000,
                  0x0002000000000000020000000000000202000000000000000000000020000000,
                  0x0020000000000200000000000000000000000000000022000000000200000020,
                  0x0000000000002000000000200020000000000000000000000000000000000200,
                  0x0000000002000002000000000200200020000000000000200020020020000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000200000000000000000000000000,
                  0x0000200000000200000020000022000000000000000000000000000000000000,
                  0x0002200200000000000000000000000000000022002000000200000000000000,
                  0x0000000002000200000000000000000000000200000000000000020000000020,
                  0x0000000000000000000200000000000000000000000002000002000000000000,
                  0x0020200000000000000000000000200000020000000200000000000000200000,
                  0x0000000200200000000002000000200200220020000000000000000000000020,
                  0x0000020000000000000000020000000000000000000020000000000000000000,
                  0x0000000000000002000000000000000000000000000200002000000002000200
                ]
              freelyPackedNat%[
                  0x20000000,
                  0x0000000000000000200020020000000000000002000000000002000000020000,
                  0x0000000020000000000000000020000000002000000000000000000002200000,
                  0x0000200000000000000000000000000000020200000000000000000020000000,
                  0x0002000000000000020000000000000000000020000002000000000000020000,
                  0x2000000000000000000002000000002000000000000000000002000000000000,
                  0x0000002000000000002000000000020000000000000000000020000000000000,
                  0x0000000000000000020000000000000200020000002000000200000000000002,
                  0x0020000000000000000000002000000000200000000002200000000000000000
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000002200000002000000000000,
                  0x2000000000200000000000000000000000000000020000000220000000000000,
                  0x0000000000000200200000000000000000200000000020000000000000000000,
                  0x0000000000020000002000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000020002000000000000000020000000,
                  0x0000202002000000000000000000000000000000020000002000020000000000,
                  0x0000020020000000000000002000002200002000000000000002000002000000,
                  0x0000000000000000000000000000200000000000000000000200020000002000,
                  0x0002000000000000020000200000020000000000000000000000000000000002
                ]
              freelyPackedNat%[
                  0x20002000000000000000000000002000000200000,
                  0x0000000000000000000000000000000002000000000000200000000000000000,
                  0x0000000000202000000000000000000020000000000000000000000000000002,
                  0x0000000002000000000000000000002000000000020000002000000200000000,
                  0x0000000000000000000200000000000000000000200000000020000000200000,
                  0x0000200000000000000000000200000000020000000000000000000000002000,
                  0x0002000000000000000000002002000000002000020200000000000200000000,
                  0x0000000000000000000000020002000000000000200000000000002000000000,
                  0x0000200020000000000200000000000020000000000000000020000000002200
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000022000000000000000000000000,
                  0x0000002000020000200020020000000000000000000000002000200200000000,
                  0x0000000000000002000000020000000000000000000000000000000000000000,
                  0x0200000000020000000000000000000000000000002000000000000000000000,
                  0x0000000000200000000000000000000000002000000000000000000000000000,
                  0x0000000200000200000000020000200000000000000020020002000000000000,
                  0x0000000000000002002000000002000020000000000000200000000000000000,
                  0x0000220000000000000000000200000000000002202000000000000000000000,
                  0x0020000002000000020000020000000000000000020000000000000200000000
                ]
              freelyPackedNat%[
                  0x20000000002000000000020000000002000000,
                  0x0000000000000000002000000000000000000002000000000000000000000000,
                  0x0200002200000000000000000000020000000000000200002020000002000000,
                  0x0000000000000000000220000002002000000200000000000000002000000200,
                  0x0000200000000002000000000000000000000002000200000000000000000000,
                  0x0000000000000000000200000000000020000000002000000000000000000002,
                  0x0000000002000000000000000000000000000000000000000000200000000000,
                  0x0000000002000002000200000000000000000200000000000020000000200000,
                  0x0000200000000000000000000000000000020000000000000000000002002000
                ]))

/-- Chunk 10 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk10 : ℕ :=
  packedWordAppend 8876
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000020,
                  0x0000020000000000000200000000000000002000000000000000020000000020,
                  0x0000000000000000020000000000000200000002002000000000020000000000,
                  0x0002002000000000000000000000002000200000000000000000000200000000,
                  0x0000000000000000200000000000000000000000000000000000000000200000,
                  0x0000000000000020200000000000022000000000002200000000000002000000,
                  0x0002000000200000000020000000000000000000000000000000200000000000,
                  0x0000002000000000000002000000000000000200000000020200000000000000,
                  0x0000022000000000000000000000000000000002000000220000000200000000
                ]
              freelyPackedNat%[
                  0x2200000000000000000000200000002000000000,
                  0x0000000000000000000000000000000200000000000000000000020000200000,
                  0x0002000000000000000000000000000000000000000000000020000000000000,
                  0x0200000002000000000000000000000000000000000000000220000000000000,
                  0x0000000000000002000000000002000000220000000000000000000020000000,
                  0x0000000000000220000000000000200002000000000020002000002000000020,
                  0x0000000000002000000000200020000000200000000000000000000200000000,
                  0x0000000000020000000000000200000020000000200000000000000000000000,
                  0x0000000000000000020020000002000000000000000000002000000000200000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000020000,
                  0x0000000020000000200000000000000000002000002000000020000002000000,
                  0x0000000000200020000000200000000000000000000000000000000000000002,
                  0x0000000000000000000020000000000000000000000000000000000000000200,
                  0x0000020000000000000000000000000002000000000000000020020000000000,
                  0x0000000000020000000000000020000000000002000000020000000000000000,
                  0x0002000000000000200000002000000000000000000002000000000000000000,
                  0x0000000000000000000000200000002000000000000020000000000000220000,
                  0x0000000000000000000000020000200000002000002200000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000022000000000000000000000,
                  0x0000000000000020000200000002000000000000202000000000000000000000,
                  0x0000220000002000000000000002020000002000000000000000000002002000,
                  0x0000020000000000000000002000000000000002000000200000002000000000,
                  0x0000000000000000200000000002000220000000000000000000220000000000,
                  0x0200000020000000000200000000022000000000000002000002200000000000,
                  0x0000000002000000000000000000000000022000000000000020000000002002,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000220000000000000000000000000000000000000002200000020
                ]))
          (packedWordAppend 4436
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x22000000000000000000000200000000000000000000200,
                  0x0000000000200000020000000000000000000020000000202002000000000000,
                  0x0200000000200000000000000000000000000000000000000000000000200000,
                  0x0000000020000000000000000000200000000000000200000020000020000000,
                  0x0000000200000000000000000000200000000000000000002000000000000000,
                  0x2000000200000000000002000000000000000000000000000000000200000000,
                  0x0000020000000000002200000000000002000000020000000000000000000000,
                  0x0000000000000000002000000000000020000002000000000200000000020000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000,
                  0x0000000020002002020000000000000000000200000000000000200000000000,
                  0x0220000000000000200000000000000020000000000200000000000002000000,
                  0x0000000000000200000002000000020000000000000000000000200000000000,
                  0x0000002002000000000200000002000000000000000000000000000000000020,
                  0x0000220000000000000000000022020000000000000000002000000000000000,
                  0x0000200000000000000000002200000000000000000000000000000000002000,
                  0x0000000000200000000000000000000000200200000020000000200000000000,
                  0x0000000000000000000000000000020000000200000000000002200000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000000000002000000020020002200000,
                  0x0000000000000000000000000000000000002000000000000000000020000000,
                  0x0000000200000200000000000000000000020000000000000200002000000000,
                  0x0000000000002000000000000000000020200000000000000020000000000000,
                  0x0000000000000000000000000200000020000000200000000000020000000000,
                  0x0000000000000000020020000000000000000000000000200000000000000000,
                  0x0200000000200000000000000000000000000020000020000000000000020200,
                  0x0000000000000000200000000000000000000000000200000000000022000000,
                  0x0000002000000000020000200000000000000000002000000000000000000002
                ]
              freelyPackedNat%[
                  0x20000000000002000000000000000000020,
                  0x0000000002000200000200000000000000020000000000000000000200000002,
                  0x0000000000020000000000000002000000000000200000002000000000000000,
                  0x0000020000000000002000000200000000000000002000200200000000000000,
                  0x0000000000000000000000000000000000000000000002000000200000002000,
                  0x0022000000000000000000000000000000002000000022020000000000000000,
                  0x0200000000000020000000200000002000000000000200000000000000000000,
                  0x0000000220000002000020000000000000000000000000002000000000000002,
                  0x0000000000000200000000000022000000000000000000000000000000000000
                ]))

/-- Chunk 11 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk11 : ℕ :=
  packedWordAppend 8876
          (packedWordAppend 4436
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000200000220000000000002000,
                  0x0000000000002000000000002200200020020000000000000000022000000000,
                  0x0020000000200000000000000000002000000000000000000002000000020000,
                  0x0000000000200000000000020000000000000000000000000002000000000000,
                  0x0000000200000000000000000000000000000200000000000000000000000000,
                  0x0000000000000022000000002000000000000000020000002000000000000000,
                  0x0020000000000000000020000000000002000000000000000000000000000000,
                  0x0000000000000200002020000000000000000000020000000000002000000000,
                  0x0000200000000000002000000000000200000000000002000000000000000000
                ]
              freelyPackedNat%[
                  0x200000020000,
                  0x0022000000000002200000000000000000000000000000020000000000000000,
                  0x0000000020000000000000000000220000000000000000000020000000000000,
                  0x0000002000000000000000000000020000000000002200000000000000000000,
                  0x0000000000000000000200000000000000000000002000000000000200000000,
                  0x0000000000000000000200000020000002000000200000000000000000000000,
                  0x0000000000020000002000000000000000000000000000000000200000020000,
                  0x0000000000000000200000000000000000000000000000000000000000002000,
                  0x0000000000000000200000000000000000000000000000020020000000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x2200000000000000000000200000002000000000000,
                  0x0000000200000000000000200000220000000020000000000020000000000000,
                  0x0000000000000000200000000002200000000000000000022200000000000000,
                  0x0000000000000002000020000000020000000000000000200000000000000200,
                  0x0000200000002000000000000200000000020020000002000000020000000000,
                  0x0000000000200000000000000000000000000000000002000002220000020000,
                  0x0000000000000000000000000000000000000000200000000000000000200000,
                  0x0000000200000000000000000000000000000000000000000000000002000000,
                  0x0000000000000002020000000000000000020000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000200000002000000000000002000000,
                  0x0000000000000000000000000000000000200000222000000000002200000000,
                  0x0000200000000000000000200020000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000200000000000000,
                  0x0000200000000000022000000000000200000000000000000000000000200000,
                  0x0202000000000002000000000000000000000000000002000000000000200000,
                  0x0200000000000000000000200000000000000000000000000200020000200000,
                  0x0000000000000020000000000000000000000000000200000000000020000000,
                  0x0000000000002000000002000000200000000000000000000200000000000020
                ]))
          (packedWordAppend 4436
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000200220000000000000000,
                  0x0000020200000000000000000020000000000000000000000000000000002000,
                  0x0000000000200000000000020200000000000020020000200000000000000000,
                  0x0022000000000000000000220000000000000000000020000000000000000000,
                  0x0000000020000000000000020000000000000200002000000020000000000000,
                  0x0000000000000000020000000002000000000000000000000220000000000002,
                  0x0000000000000000200000000002200000000000000000000000000000000000,
                  0x0000020020000202000000000000000002000000000000200000002000000000,
                  0x0000000000020000000000000020000200000000000000000000202000000000
                ]
              freelyPackedNat%[
                  0x200000000000002000000000000000020,
                  0x0200000000000000000000000000020000000000000000000002000000000000,
                  0x0200000020000002000000000000000000000000002020000200000002000000,
                  0x0002000000000000000000000000000000200000002000000000000000000000,
                  0x0000000002000020000000000000000000000200202000000000000200000000,
                  0x0000220000002000000000000000000020000000000000000000000200000020,
                  0x0000000000000000002000000000000000000000000000000000000000020000,
                  0x0000000000020000000000000002000200200000000000002000000000000000,
                  0x0200000002000000000000000000002000000000000002000000000000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000000200000000000020000000,
                  0x2000000000000000000020000000000000000000020000000000000000000000,
                  0x2020000000000000000000000000000000020000002000000000000000000200,
                  0x0000000000022002000200000000000000000000200000000000020000002000,
                  0x0000000000000000020000000000000000000020200000000000000020000000,
                  0x0000000000200000000000022200000000000020000000000000000000000000,
                  0x0000000000200000000000020000000000000000000000000000000000200000,
                  0x0200000020020000000000000000002000000000000000000020000000000000,
                  0x0000000000000000000000000002200000000000000000000200000000000000
                ]
              freelyPackedNat%[
                  0x200000020000000000000000000020000000000002,
                  0x0000022000000000000000000002000000020200000000000000000200000000,
                  0x0000000000002200000020200000000000000000000000000000020000000000,
                  0x0000000000000000000000000000000220020000000000000000000000000002,
                  0x0000000002000000222000000000000000000000000000000000000000002000,
                  0x0000000000000000000000000000000000000200000000000000000000200000,
                  0x0000200200000020000000000000000000020000000200000000000002200000,
                  0x0000000200200000000000000000000000000020000000000000000200000000,
                  0x0020002000000000000000000002000000000000200000020000000000000000
                ]))

/-- Chunk 12 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk12 : ℕ :=
  packedWordAppend 8892
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000000000000000000000000000000200000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0020000002000000000000000000002020000000000000000000000000200000,
                  0x2000000200000000000000002000000000000000000002000000000000000020,
                  0x0020000000000000000020020000000000000000000000000002000000000000,
                  0x0000000000000000000020000000000000000000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000002,
                  0x0000002000200000020000022000000000000000000000200000000200000000,
                  0x0000000000002002000000000000000002000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000,
                  0x0000002200000000000000000000002000000000000000000000000000000000,
                  0x0000220000000000000000000002020000200000000000002000000000000000,
                  0x0000000000000000000000000200000002000000000002000000000000000200,
                  0x0000200000000000000000000200000000000020000002000000000000000000,
                  0x0000000000000000000000000000002002000000000000020000000000020000,
                  0x0000000000000020000000000000000000000000000000000002000000200000,
                  0x0000000000000000000000000000000000000000000200000000000020000000,
                  0x0000000000000000000000000000000000000000020000000002000200000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200020000000200000000000020000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0002000000200000000000000000000002000020000020000002000000000200,
                  0x0000000000000000002000200000000000002000000000000002020000002002,
                  0x0200000000000000000020000000020000000000000000000000000020000002,
                  0x0000000000000000000000000000000000020000000000000000000020000000,
                  0x0000000000002000000000000000020000000000000200000000022000000000,
                  0x2000000000002020002200000020000000000000000000000000000000000000,
                  0x0000000000200000002000000000000000000000000000000000020000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000020000002000000000000,
                  0x0020200220020000000000020000000000000000000200200000000000002000,
                  0x2002000000000000000000000000000200000000000000000000200000000000,
                  0x2000000200000000000002000000000000220200000000000000000000000020,
                  0x0000002000002000000000000000000000002000000000002000000000000000,
                  0x0002000000000000000000000000000002000000000000000000200000000000,
                  0x0000000000000200000000000000000220000000000000000000000000002000,
                  0x0000000000000000000000002000002200000200000000000000202000000000,
                  0x0200200000020002000000000000020000000000000000200000000000000000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x202000000000000000000000,
                  0x0000020000000200000000000020000000000000020000000000000000000000,
                  0x0000000000000000002000000000000000020000000000000000000000002000,
                  0x0000002000000000000000000000000000000202000000000000200000000020,
                  0x0002000000000000000000000000000000000020000000000000000000000000,
                  0x0220000000000000000000000000000020002000000200000020000000002000,
                  0x0000000000000000000002000000000200200020000000000000200000000000,
                  0x0000000000000000000000000020000000000000000000000000000200000002,
                  0x0000002000000000000000000000000000200000000000000000000200000200
                ]
              freelyPackedNat%[
                  0x2020020000000000000002020,
                  0x0020000000000000200200000000020000000220000000000000000000020000,
                  0x2000000000000000000000000200000000002000000000000000000000000000,
                  0x0000000000000000000000002000000000002020002000000000000000000000,
                  0x0020002000000000000002000002000000200000000020000000000000000000,
                  0x0000002000020000000000000000020000200000000000000020002000002000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000200000000000000000000000000000,
                  0x0220020000000000000200002000000000000000000020000020000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000000000000000,
                  0x0000000000000020200000000000000000000000020000002000000200000000,
                  0x0000000000000000000000000000020002000000000200000020000000000000,
                  0x0000000200002000000000000000000200000000000000000000000020000000,
                  0x0000000000020000000000002000000000000002000000000000000000002000,
                  0x0000020000200000200000000000000200000000000000020000200000000000,
                  0x0000200020000020000000000200000020000000000000000000000000000000,
                  0x0200000000000000020002000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000200000000000000000000000000000200020
                ]
              freelyPackedNat%[
                  0x200000000000000000200000000000002002002000,
                  0x0000000000002020000200000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000020000000000000000000000000000000,
                  0x0000000002202000000000000000000000000020200000000000000000000200,
                  0x0000000020020002000000000000002020000000000020000000000000200000,
                  0x0000000000000000000000002000000000000000000200000000000000000000,
                  0x0020002200000000000000020000000002020000020000002000000000000002,
                  0x0000000000000000000020200000000000002000200200000000000002000000,
                  0x0000020000000000002000000000200002000020000000000000000000000200
                ]))

/-- Chunk 13 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk13 : ℕ :=
  packedWordAppend 8892
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000000002000000000000,
                  0x0000000000000000200000200000000000000000000000000000020000000000,
                  0x0000000200000020000022000000000000000020000000000020000200000000,
                  0x0000000000002000000000000000000000000000000000000200000000000000,
                  0x0000000000000002000000000000020000200000020000002000000000000200,
                  0x0000000200000000000000000000000000000022002000000000000000000002,
                  0x0000200000020000000000000000002000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000020200000000000000000000000,
                  0x0000000000000002000000000000000000022000000000200002000002000000
                ]
              freelyPackedNat%[
                  0x2000000000000020002000002000000000,
                  0x0000000000000000000020000000000000000000000000000000000200000000,
                  0x0000000200000000000000000000000000000000000000020000020000000000,
                  0x0000000000000000000000000002000000200000000002000000000000000000,
                  0x0000000000202000000000200000000000000000000002000000000000000000,
                  0x0000000000000002200000000000002000000000000200000002000000002000,
                  0x0000000000000000000000000000200000000020000000000000000000020002,
                  0x0000002000000200200000000000000000020000200000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000002000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000200000020000000000000000000020000000000,
                  0x0020000000000000020000000000002000000020200020000000000000200000,
                  0x0000000200000002000000020200000000000000000000200000000020000000,
                  0x0002000000000000000000200000000000000000000000000000200000000000,
                  0x0000000000000000200020000000000000000000000000000002000000000002,
                  0x0200020000000000002000200000000000002000000200002000000000000200,
                  0x0000000000000000000000000000000000000020000000020000000000000000,
                  0x0000000000200200000000000000000020000000020000000000000000000000,
                  0x0000020000000000000200000020002000000000000000020000000000000200
                ]
              freelyPackedNat%[
                  0x20000000000,
                  0x0000000000200000000002000000000000002000000000000000000002000000,
                  0x0000000000000000000002020000000000200000000000000000000000000000,
                  0x0200000000002000000000200220020000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000002020000200000000000002000000000000200000020000,
                  0x0000000000000000200000000000000002000000000000000000002000000000,
                  0x0000000000020000200000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000002000000000000000000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000000000000000000000000000002000000,
                  0x0000000200000000000000000000200000020000000000000200002000000000,
                  0x0000000000020000000020000200000000000000000000000000220000002000,
                  0x0000000000000000000200020000000000000000000000000000000000020000,
                  0x0000000000000000002000000000000020000002000000000000000022000000,
                  0x0000000000000000000000002000000000022000000000000000000000000000,
                  0x0000002000000000000002000000000000200000000000000002000000000000,
                  0x0000002000000200000220000000000002000000000000000020002000000000,
                  0x0000200000020000000000000000000000000000000000020000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000,
                  0x0000000000000000000000000200022000000000000000000000000002200000,
                  0x2000000200000020000000000000000000000020000200000200000000000020,
                  0x0000000000000000200020000000000000000000020000020000000000000200,
                  0x0000000000000000000000000000000000000000000000000000002200000000,
                  0x0000000000000000000202000000000020000000000000000000020020000000,
                  0x0000002000000000000000002002000000000002000002000000000000000000,
                  0x0020000020000000000000000000000000000000000002000000200000000000,
                  0x0000200000000000200000020000000000000000000020000200000002000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000020000000000000000000000,
                  0x0000000020000000002000000000020000200000000000000000000000002020,
                  0x0000000000000020000000002020000000000000000000020000000020000200,
                  0x0000000000000000002000000200000020000020000000000000000200020000,
                  0x0000000000002000200000000000000000000000000000020000000000000000,
                  0x0000000020000000000000000000000000000000000000000200000000000000,
                  0x0000000220200000000000200000020000000000000000000000200022000002,
                  0x0000002000000020200020020000000000000000000000020000000200000000,
                  0x0000000000000000000000200000000002000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000,
                  0x0000000000000000000000000200000000000020000000000000000000002020,
                  0x0000000000000000020200000000002002000200200000000000000000200000,
                  0x0020000000000000000002000000000000000000000000000000000002200000,
                  0x0000000000000020000000000000220200000000000000000020000000000002,
                  0x0000002000000000000000020002002000000000000020002000000000000000,
                  0x0000000000000002000000000002020000000000000000000000000000000000,
                  0x0000000000000000002000000200000002000002002000000000000000000200,
                  0x0000000000000000002020002200000000000020000000000002200000000020
                ]))

/-- Chunk 14 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk14 : ℕ :=
  packedWordAppend 8884
          (packedWordAppend 4444
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000000000000000000020000200,
                  0x0000000000000200000000000000000000000000000000020000002000000000,
                  0x0000000000000000000000000000000000000000000000000000202020000200,
                  0x0000000000000000000000002000000200000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000200000020200000000000,
                  0x0000000020000000000000000000002000000000000000000000000000000000,
                  0x0000000000000202000002000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000020,
                  0x0000200000000000000000000000000002000000200000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000,
                  0x0000000000000000220000000000000000000000000000000000200000020000,
                  0x0020000000000000000000000000020000002000000020000020000000020000,
                  0x0000000000020002000000000000000000000000000200000000000000002000,
                  0x0000000000000000000002000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000020000000000000000000200000020000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0002000000020000000000000000000000000000000000000000200000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000020000000000000,
                  0x0020000200000000000200000000000000000000000000002000000020000000,
                  0x0000000000000200000200000000020002000000000000000000000000002000,
                  0x0000000000000000000000000020000000000000000000200000200000000000,
                  0x0000000000000000000020002000000000000000000020000000000000002000,
                  0x0000000000000000020000000000000000000020000020000020000000000000,
                  0x0000000000000000002002000000000000000000000000000002000000000000,
                  0x0000000000000020000002000000000000002000000002000000000000000000
                ]
              freelyPackedNat%[
                  0x20000200000000000000200000000,
                  0x0000000000002000000000000000000000000000000000000000020000000020,
                  0x0000020000000000000000000000000000000020000000000000020000000200,
                  0x0000000000000000000000000000000020000000000000000000020000200000,
                  0x0000000002000000200000000000000000000000000000000000000000000000,
                  0x0200000000000000002000000000000000000000000200000000000000000002,
                  0x0000000000000000000022000000200000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000022000000000000000
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000020000000000000000000020,
                  0x2000000000000000000020000002000000200000000000000002000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000002200,
                  0x0000000000000000000000000000000000000020000000020000002000000000,
                  0x0000000000000000000000000200000000000000000000000000200000000000,
                  0x0000000020000000000000002000000000000000000200000000000000200000
                ]
              freelyPackedNat%[
                  0x200000020000000000000000000000000000000000,
                  0x2000000200200000000000000000000000000000020000002000000000000000,
                  0x0000020000000000000000000002000000200000002000000000000000000000,
                  0x0000020020000000000000000000000000000002000000000000002000000000,
                  0x0000000000000000000200000200000000000000000000000000000000000000,
                  0x0020000000000000000000020000000000000000000000000000000000020000,
                  0x0000000000000002200000000020000000000000000000000000200002020000,
                  0x0020000000000000000000000000000000002000000020000020000000000000,
                  0x0000000000000000000000000002000000000000000000000000200000000020
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000220000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000200,
                  0x0000000000000000000000002000002000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000222000000000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000020000000200000000000000000000200000000200000,
                  0x0000000000000000000000000000020020000000000000000000000200000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000200002000000000020,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000200000000000000000000000000200000000000000000000,
                  0x0000000000200020000000000000000000000020000000000000000000000000,
                  0x0000020000000000000000000002000000200000020000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000002000000020,
                  0x0000000000000000000000000000000200020000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000020000
                ]))

/-- Chunk 15 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk15 : ℕ :=
  packedWordAppend 8884
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000200000000200002000000000000,
                  0x0000000000000220000000000000000000000000000000000000000000000000,
                  0x2000000000000000000020000000000000000000020000000200000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000002200,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000002000000000000000020,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000002000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000002
                ]
              freelyPackedNat%[
                  0x200000000200000020000200,
                  0x0000000000000000000000000000000000000000200000220000000000000000,
                  0x0000000000000000002200000000000000000000000000000000200000002000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000002000000000000000000000000000000000,
                  0x0200000000000000000000020000000000000000000000000000000000000000,
                  0x0000000020000200000000000000000000000000002000000200000000000000,
                  0x0000002000000000000000000020000000020000000000020000000000000000,
                  0x0000202000000000000000000000000000000000200000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000,
                  0x0000000000000000000000002000000000000000000002000000200000020000,
                  0x0000000000000000000000200000020000000200000200000000000000000000,
                  0x0000000000000002000000000000000000020000000000000002000000000000,
                  0x0000000020000200000000000000000000020000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000002000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000002000
                ]
              freelyPackedNat%[
                  0x20000020000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000002000000000002000000000000000000000,
                  0x0000000000020002000000000000000000000000000000020000002000000000,
                  0x0000000000000000000200000000000000000000000000000200002000000000,
                  0x0000000000020000200000000000000000000020000002000000000000000000,
                  0x0000000000000002000000200000000000000000000000000000000000000000,
                  0x0200000002000000000000000000000000000000000020000000000000000002
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000020000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000202000020,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000002000000000000000000000002220000002000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200020000200000000000000000000000002000000000000000000000,
                  0x0000000000000022000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000200000,
                  0x0000000000020000000200000000000000000000000000000000000000000200
                ]
              freelyPackedNat%[
                  0x2000020000000000000020000002000,
                  0x0000000000000000000000000000000200000000000000000000000000202000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000002000002000000000000020000000000000000000020,
                  0x0000000000000000002000000000000000000000000000022000000000000000,
                  0x0000200000200000000200000000000000000000000000000000020000000200,
                  0x0000000000000000020000000000000000000200000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200002000000000000000200000000000,
                  0x0000200000000000000000000000000000000000000000000020000020000000,
                  0x0000000000000000000002000000000000020000000000000000000000000002,
                  0x2000000000000000000000000000200002000000000000002000000000000000,
                  0x0000020000000000000000000020000000000000000000200000000000000020,
                  0x0002000000000000000000000000000000000000002000200000220000002000,
                  0x0000000000000000000000000200000000000000000000000000020000002000,
                  0x0000000000000000000000000000002000000000000020000000000000000000,
                  0x0000000000020000200002000000000000002000000000000000000020000000
                ]
              freelyPackedNat%[
                  0x2000000000020000000000000000000200000000,
                  0x0000000200000000000000000000000000200000202000002000000000000002,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000002000000000000000000000000000000000000000002000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0200000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000002200000000000000000000000000000000020000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000
                ]))

/-- Chunk 16 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk16 : ℕ :=
  packedWordAppend 8784
          (packedWordAppend 4392
            (packedWordAppend 2196
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000020000000002000000200000000000,
                  0x0000000000000000002000000000000000000000000000000002000000000020,
                  0x0000000000000000000000000000022002000000200000000000000000000000,
                  0x0000000000000022000000000000000000000000000000200000000000002000,
                  0x0000000000000200000000000000000200000000020000000000000020000000,
                  0x0020000000002000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200200000000000002000200000000000000000002000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000002000,
                  0x0000000000000200000000002002000000000000000000000000000000000002,
                  0x0000000000000200000020000000002000000000000000000000002000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000200000000000000000000000000000000200000000200020000002000,
                  0x0000000000000000000000000002000000200000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000002000000000000000000020020000002000000000000000000000000
                ])
            (packedWordAppend 2196
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000000000000000200000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000020000000002000000,
                  0x0000000000000000000000000000000020000000000020000000000000000000,
                  0x0000000000200020000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000002000000000000020000000000000000200000,
                  0x0000000000002000000000000000000000000000000000000000000002000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000,
                  0x0000000000020002000000200000000000000000000000200000000000000000,
                  0x0000002000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000200000,
                  0x0000020020000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000002000000000000000000002000000000200000000000,
                  0x0000000000000000000000020000000000000000000000000000000000002000,
                  0x0020000000000000000200000000002000000020000000000000000000000000
                ]))
          (packedWordAppend 4392
            (packedWordAppend 2196
              freelyPackedNat%[
                  0x20000000000000000000000020002,
                  0x0020000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000200000020000000000000000000020000000000200000202000002000,
                  0x0000000000000000000000002000000000200000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000020000000000020000000000000000000,
                  0x0000000200000000000000000000200000000020000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000200000000
                ]
              freelyPackedNat%[
                  0x20000002000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000020000000000000200,
                  0x0200000000000000000000000000000020000000000000000200000000000000,
                  0x0000000000000000000002000000000000000000000000000000000020000000,
                  0x0000000000000020000000000020000000200000000000000002000000200000,
                  0x0000000020002000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000020000000000,
                  0x0020002000000000000000000200000000000000000000200000200000000000
                ])
            (packedWordAppend 2196
              freelyPackedNat%[
                  0x200000020000000002000,
                  0x0000002000000000000000000000000200000000000002000000000000000000,
                  0x0000000000000000000000000002000000000000002000000000000000000000,
                  0x0000000000000000000000200000000000000000000000020000000000000000,
                  0x0000000000000000000002000000000000000020000000000000000000000000,
                  0x0000000002000000020000000000000000000200000000000000000000020000,
                  0x0000000000000000200200000000000002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000002000000200200000000000000000200000000000
                ]
              freelyPackedNat%[
                  0x2000200000000000000000000000,
                  0x0002200000000000000000000000000000000000000000200000200000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000020000000200000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000020000002000000000000000000000000
                ]))

/-- Chunk 17 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk17 : ℕ :=
  packedWordAppend 8784
          (packedWordAppend 4392
            (packedWordAppend 2196
              freelyPackedNat%[
                  0x200000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000200020000000000000000000000000000000000000200000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020002000002000000000000000000000000200000020000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0002002000000000000000000200000000000000000002002000000000000000,
                  0x0000000000000000000200000000000002000000000200000000002000000000,
                  0x0000000000000000002000000000000000000002000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000020000000000000000002000000000,
                  0x0200000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000200000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000002000,
                  0x0000000000000002000200000020000002000000000000000000000000000000,
                  0x0020000020000020000000000000000020000000000020000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000000000202000000000000000000000000000000000000
                ])
            (packedWordAppend 2196
              freelyPackedNat%[
                  0x2000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000020000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000002000000000000200000000,
                  0x0000000000000000000000000000000002000000000000000000020002000000,
                  0x0000000000000000000000000000000020000000000000200000020000000000,
                  0x0000000000000000000000000000002000200200000000000000000200000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000200020000000,
                  0x0000000000000000000000020000000000000000000000000002000000000020,
                  0x0000000020002000000000000000000000000002000000020000000002000000,
                  0x0000000000000000000000002000000000020000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200020000000000000000000000000000002000000000,
                  0x0000000000000020002000000000000000000000000000000000000000002000,
                  0x2000000220000020000000000000000000000000000000000000000000020000,
                  0x0000000000000200000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4392
            (packedWordAppend 2196
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000002000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000020000000000000000000000000000000000000200000000000000000,
                  0x0002000000000000000000000002000000000000000000002000000000000000,
                  0x0000000002000000000002000000000000000000000020000000000000000000,
                  0x0000000000000000000000200200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000200000000000000000200000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000,
                  0x0200000200000000000000000000000000000020000000000000000000000002,
                  0x0000000002002000200000000020000000000200000000000000000000000000,
                  0x0000000000000000000000000020000002000000000000000000000000000000,
                  0x0000200000000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000020,
                  0x0000020000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000002000000,
                  0x2000000000000000000000000000000000020000000002000000000000020002
                ])
            (packedWordAppend 2196
              freelyPackedNat%[
                  0x200000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002002000000000000000000000000000200000000020000002200000000000,
                  0x0000000000000000000000000000000000000000000000000022000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000002000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000002000000000000000,
                  0x0000000000000000002000000000020000000000000000000000002000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2002000000000000000000000000000000,
                  0x2000000020000000000000000000000000000000000020000000000000000000,
                  0x0002000000000000000000002000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200020000000000000000000,
                  0x0000000000020000000200000220000000000000000000000000000002000200,
                  0x2000000200000000000000000000000000000020000000000000000000020000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0200000000000000000000002000000000000000000200000000000000000000,
                  0x0000000000000000000000000000000020000000002200000020000000000000
                ]))

/-- Chunk 18 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk18 : ℕ :=
  packedWordAppend 8896
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000002020000000000020000000000000000000000,
                  0x0000000000002000000000000000000000020022000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000000020000000000000000000020000000000000000000000000,
                  0x0000000000000020000000000020200000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000202000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000200000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000200000000000000000000,
                  0x0000020000000000200000020000000000000000000000000000002000200000,
                  0x0000000000000000000000000000000000200000000000000000002000000000,
                  0x0000000000000000000200000000200000000000000000000000000000000200,
                  0x0000000000000000000000000000002000000000000000002000000000000000,
                  0x0000000000000002000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000000000000000000,
                  0x0000002000000000000000200000020000000002000200000000000000000000,
                  0x0000000200200000000000000000000000020000200000000000000000002000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000002020000200000000000000000000002000,
                  0x0200000000000000000000000000000000000000000000000020000000000000,
                  0x2000000200000000000000000000200002000000000000000000000020000000,
                  0x0000020000000000000000000200000000000000000000200000000000000000
                ]
              freelyPackedNat%[
                  0x2000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200002000000000020000200000,
                  0x0000000000000000000020000000000200000000000200000000000000000000,
                  0x0000000200000000000000000000000002000000000000000000000000000000,
                  0x0000002000000000000000000200000000002000000000020000000000000000,
                  0x0002000000000020000002000000000000000000000000000000000000000002,
                  0x0000200000000000002000000000000000000000000000000000000000020000,
                  0x0000000000200000000000000000000000000020000000000000000000020200
                ]))
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000000000000000,
                  0x0020000000002000000000000000000002020000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000002000000000000000000002000020000000000000000000000000,
                  0x0000000002000000000000000200000000000220000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000000000200000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000200020000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x0000000002000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000020000000000000000000200000000002000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000200000000000002000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000,
                  0x0000000020000000000020000000000000002000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000020002000000020000000,
                  0x0000000000000200000000000000000000000000000000200000000000000000,
                  0x2000000000200000000000000000000000000000002000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000200000000000002000000000000000000000000000000200000000200000,
                  0x0000000000000000000000000000000000002000020000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000020000002000000000000000,
                  0x0000000020000000000000000000000000000000000002000000000000000000,
                  0x0020000000000000000000020000000000000000000000000000000000000000,
                  0x2000000000000200000000000000000200000000020000000000000000000000,
                  0x0000000002000020000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000002000002000000000000002000000000000000000002000000000
                ]))

/-- Chunk 19 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk19 : ℕ :=
  packedWordAppend 8892
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000200000020000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000200000020000000000000200000000000200000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000200000000000000000020000,
                  0x0000000000000000000000000000000000000000000000000002000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000020000000,
                  0x0000000000000000000020000200000000002000000200000000000000000000,
                  0x0000000000200000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000020000000000000000000000000002000020000000000000,
                  0x0000000000000000000000000000000000000000000000000002000020000000,
                  0x0000002000000200000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000002020000000000000000000,
                  0x0000000000020000000000000000000000000002000000000000000000002020
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000020000000000000200002000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000000000000000020000002,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000020000000000000000020000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000020200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000200000000000000020000000,
                  0x0000000000000000002000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000202000000000,
                  0x0002000000000000002000000000000000000000020000000000000000020000,
                  0x0000000000200000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000200000020000200000000000000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000000000000000000000000000200,
                  0x0000000000000000002000000000000200000000000000000000000000200000,
                  0x0000000000000000000000000000020000000000200000020000000000000000,
                  0x0000000000000000202000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000002000000200000000000000000000200002000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000200000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000020000000002,
                  0x0000000000000000000000000000000000002000020000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0002000020000000000000000000000000000000000200000000000000020000,
                  0x0000000000000000000002000000000000000002000000000200020000000000,
                  0x0000000000000000000000000000000000002000000000000020000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000020000002000000000000000000000000000000,
                  0x0000000000000000000000000000002200000000000000000000000000020000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000202002,
                  0x0000000000000020000000000000000000000000000200000000000000000000,
                  0x0000000000000020000002000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000020000200000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000002000000202000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000200000000000000000000000000000000000002,
                  0x0200000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002000020000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000200000020000000000002000002000000000000000000,
                  0x0000000000000200020000000000000000000000000000000000000000000000,
                  0x0000000000200000000000200000000000000000000000000000000000000000
                ]))

/-- Chunk 20 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk20 : ℕ :=
  packedWordAppend 8844
          (packedWordAppend 4424
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000000000000002000000000000000000000000,
                  0x0000000000200000000000200000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000200,
                  0x0000000000000000002000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000200000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000002,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000020000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000200000000000000000000000002000,
                  0x0000000000000000000000000000000000000000000002000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000200020000200000000000000000000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000002000000200000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000,
                  0x0000000000000000000000200000000000002000000000000000000000000000,
                  0x0000000200000000000000000000000000000000002000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000020000000000000000000000000000020,
                  0x0002000000000000000000000000000000000000000000000000200000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4420
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000000000000002000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000200002000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  0x0000002000000000000000000000000000000000000000002000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000020000,
                  0x0000000002000000000000000000002000000000000000000002000000000000,
                  0x0000000200000000000000202000000000000000000000000000000000000020
                ]
              freelyPackedNat%[
                  0x20000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000002000020000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000020000000000020002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000002000000000000,
                  0x0200000000000000000000000000000000002000000200000000200000000000
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x20000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000020000000020020000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000200000000020000000000000002000,
                  0x0000000000000000000000000000000000000000000002000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000200000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000002000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000020000000000000000000000000000002000000000000,
                  0x0000000000000000000200000000000000002000000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000002000000000000
                ]))

/-- Chunk 21 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk21 : ℕ :=
  packedWordAppend 8844
          (packedWordAppend 4424
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002002,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x2000000000000020200000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000020000000000000000000000000000,
                  0x0000000000000002000000000000000000200000020000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000020000000000000000000000000000000000000000000002000000
                ])
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000200000000000002,
                  0x0000002000000000000000002000000000000000000200000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000020000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  0x0000000200000000000000020000000000000000000000000000000000200000
                ]
              freelyPackedNat%[
                  0x200000020000,
                  0x0000000000000000000000000000000000000200000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000200000000000000000000000000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000220000200000,
                  0x0000000000000000000000000000000200000020000000000000000000000200,
                  0x0000000000000000000000000000002000000000000000000000000000000000
                ]))
          (packedWordAppend 4420
            (packedWordAppend 2212
              freelyPackedNat%[
                  0x200002020000000000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000200000000000,
                  0x0000000000000000000002000000000000000000000000000002000000000000,
                  0x0000020000000000002000200000000000200000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000200020000000000000000200000,
                  0x0000000000000000000000000000000000000000000200020020000000000000,
                  0x0000000000000000000000000000000020000200000000000000020000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000020000000000000000000000000000000020000000020000200000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000200000000000000000000000000000000000000000200000000000000020,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x200000000000000000000000000000000200000,
                  0x0200000020000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000200,
                  0x0000000000000000000000000200000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000020000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))

/-- Chunk 22 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk22 : ℕ :=
  packedWordAppend 8896
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000200000000000000000000000000000000002200,
                  0x0000000000000020000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000002000000000000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x2000200200000000000000000200000000000000000000000000000000002000
                ]
              freelyPackedNat%[
                  0x20000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000200000000000,
                  0x0000000200000000000000000000000000000000000000000000000000002000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000200020000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000200000000020000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000020000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000200000,
                  0x0000000000000000000000000000000000000200000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0020000000002000000000000000000200000000000000000000000000000000
                ]))
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000020000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000220000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000020000000020000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000200000000000000000000000000000000002000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0020000000000000000020000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000000000000000000000000020000000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000002000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000020002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000020000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x202000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000200000000000000002000000000000000000
                ]))

/-- Chunk 23 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk23 : ℕ :=
  packedWordAppend 8896
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000002000000000000000000,
                  0x0020000000000000000000000020002000000000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000200000002000000000000000000,
                  0x0000000000002000000000000000000000000000000020000000002000200000,
                  0x0000000000000000000002200200000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000200000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x2000000000000000000000000000000200000000000000000200,
                  0x0000000000000000000000000000000020000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000200200000000000000000000000,
                  0x0000000000002000000000200000000002000000000200000000000002000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000200000,
                  0x0000000000000000200000000000000000000000000000000000000002000000
                ]
              freelyPackedNat%[
                  0x2002000000000020000200000000000000000002,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000200000000000000000000000000000020000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000200000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000,
                  0x0002000000000000000000000000000000200000000002000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000200200000,
                  0x0000000000000000000000000200000000000000000000000000000000000200,
                  0x0000000200000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000020000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000200000000000000000000000000000020000000,
                  0x0000000200000000000020000000000000200020000000000000000000020000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  0x0000000002000000000000020000000000200000000000000000000000000000,
                  0x0200000000002000000000000000000002200000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000020000000002000000000020000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000
                ]))

/-- Chunk 24 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk24 : ℕ :=
  packedWordAppend 8876
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000020000000000000000000000000020,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000002000,
                  0x0000000002000000000000020000000200000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000022000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000200000000000000000002000000000000000,
                  0x0000000000000000000020000000000000000000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000020000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000000000000000002000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000020000000000000000000002000000000000000000
                ]
              freelyPackedNat%[
                  0x20200000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000200000000000000000000000000000
                ]))
          (packedWordAppend 4436
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000220000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000,
                  0x0000000000000000020000000000000000000000000000000000200000200000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000200000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x2000000000000000000000000000000000002000000000000,
                  0x2000000200000000000000002000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000,
                  0x2000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000020000002000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000
                ]))

/-- Chunk 25 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk25 : ℕ :=
  packedWordAppend 8876
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000002000002000000002000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0200000020000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000020,
                  0x0000000000000000000020000020000000000000000000000000000000000200,
                  0x0000000000000000000000000200000020000000000000000000020000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20,
                  0x0000000000002000000000000000000000000000000000020000000000002000,
                  0x0000000000000000000000000000000020000002000000000000000000020000,
                  0x0000000000000000200000000000002000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000200000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4436
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000020000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000020000000000000000000000000,
                  0x0000000000000000020000002000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000020000000000000000,
                  0x0000000000000000000000000000000020000000000000000200000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0000000000200000000000002000000000000200000000000000000000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000000000000000000000000002000000,
                  0x0000000000000020000000000000000200200000000000000000000000000000,
                  0x0000000000002000000002000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  0x0000000000002000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000020000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000002,
                  0x0000000000000200000002000000000000000000000000002000000000000000
                ]))

/-- Chunk 26 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk26 : ℕ :=
  packedWordAppend 8872
          (packedWordAppend 4436
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x2000020000000000000000000020000000000000000,
                  0x0000000000000000000000002000000000000002000000000000000200000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000002000,
                  0x0000000220000000000000000000000000000020002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000200020000000000000000000000000000000000000,
                  0x0000000000000020000002000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20200000000000000000000000000000,
                  0x0000000002000000000000000000000002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000002000000000000200000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000020000000000000002000000000020000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000000020000000000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x20000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000002000000000020000000000000000000000,
                  0x0000000000000000000000000022020000000000000000020000000000000000,
                  0x0000000000000020000000000000000000000000000000020200000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000020200000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4436
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000002000000000000000002000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000200000020000000000000000000002000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  0x0000000000220000000000000000000020000000020000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000020000200000000000000020000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000020000000000000000000220000000000000000000200,
                  0x0000000000000000002000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000020000000000220000000000000,
                  0x0000000202000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000220000000000000000000020000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000
                ]))

/-- Chunk 27 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk27 : ℕ :=
  packedWordAppend 8868
          (packedWordAppend 4436
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000200000000000000000000000000000000200000000000,
                  0x0000000000000000020000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000002002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000200000000000000000000000000000020000000000000
                ]
              freelyPackedNat%[
                  0x2020000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000002000000000000000200,
                  0x0000000002000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x2000200000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x200000000000000000000200000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000020000000000020000000000000000000000000020000000,
                  0x0000000000000000000002000002000000000200000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000200000000,
                  0x0000000200020000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000000000000000000000000000000202000000000020000,
                  0x0000000000000000000000000000000000000000000000020000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000002000000000000000000002000000000000000000002,
                  0x0020000000000000000002000000000000000000000000000200000000000000,
                  0x0000000000000000000000000020000000000000000000020000000000000000,
                  0x0000000000000000000000000200000000000000000000000000002000000000,
                  0x0002002000000000000000000000000200000000000000000000020000000000,
                  0x0000000002000000000000000000000000000000000000000000200000000000,
                  0x0000000200000000000000000000000000000000000000000002000000000000
                ]))
          (packedWordAppend 4432
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x2000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000200000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000200002000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000020000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000002002000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000020000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000
                ])
            (packedWordAppend 2216
              freelyPackedNat%[
                  0x20000000000000000000000000002000000000,
                  0x0000000000002000000002000000000000000000002000000000000000000002,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000020002000000000002020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000202000000,
                  0x0000000000000000000200000000000000000000000000000000000000002200
                ]
              freelyPackedNat%[
                  0x200000000000000200000000000020000,
                  0x0000000000000000200000000000000000000000000000000000002000000000,
                  0x0000000000020000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000002020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000
                ]))

/-- Chunk 28 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk28 : List ShiftMaskRow :=
  [
   ⟨1,
    (packedWordAppend 17792 candidate27AlternativeMask686Via17794MasksChunk0
      candidate27AlternativeMask686Via17794MasksChunk1)⟩,
   ⟨2,
    (packedWordAppend 17764 candidate27AlternativeMask686Via17794MasksChunk2
      candidate27AlternativeMask686Via17794MasksChunk3)⟩,
   ⟨3,
    (packedWordAppend 17780 candidate27AlternativeMask686Via17794MasksChunk4
      candidate27AlternativeMask686Via17794MasksChunk5)⟩,
   ⟨4,
    (packedWordAppend 17792 candidate27AlternativeMask686Via17794MasksChunk6
      candidate27AlternativeMask686Via17794MasksChunk7)⟩,
   ⟨5,
    (packedWordAppend 17772 candidate27AlternativeMask686Via17794MasksChunk8
      candidate27AlternativeMask686Via17794MasksChunk9)⟩,
   ⟨6,
    (packedWordAppend 17752 candidate27AlternativeMask686Via17794MasksChunk10
      candidate27AlternativeMask686Via17794MasksChunk11)⟩,
   ⟨7,
    (packedWordAppend 17784 candidate27AlternativeMask686Via17794MasksChunk12
      candidate27AlternativeMask686Via17794MasksChunk13)⟩,
   ⟨8,
    (packedWordAppend 17768 candidate27AlternativeMask686Via17794MasksChunk14
      candidate27AlternativeMask686Via17794MasksChunk15)⟩,
   ⟨9,
    (packedWordAppend 17568 candidate27AlternativeMask686Via17794MasksChunk16
      candidate27AlternativeMask686Via17794MasksChunk17)⟩,
   ⟨10,
    (packedWordAppend 17788 candidate27AlternativeMask686Via17794MasksChunk18
      candidate27AlternativeMask686Via17794MasksChunk19)⟩,
   ⟨11,
    (packedWordAppend 17692 candidate27AlternativeMask686Via17794MasksChunk20
      candidate27AlternativeMask686Via17794MasksChunk21)⟩,
   ⟨12,
    (packedWordAppend 17792 candidate27AlternativeMask686Via17794MasksChunk22
      candidate27AlternativeMask686Via17794MasksChunk23)⟩,
   ⟨13,
    (packedWordAppend 17756 candidate27AlternativeMask686Via17794MasksChunk24
      candidate27AlternativeMask686Via17794MasksChunk25)⟩,
   ⟨14,
    (packedWordAppend 17740 candidate27AlternativeMask686Via17794MasksChunk26
      candidate27AlternativeMask686Via17794MasksChunk27)⟩]

/-- Chunk 29 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk29 : List ShiftMaskRow :=
  [⟨15,
      (packedWordAppend 17628
        (packedWordAppend 8812
          (packedWordAppend 4408
            (packedWordAppend 2204
              freelyPackedNat%[
                  0x200000200000020000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000200000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000200000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000002000000000000000000
                ])
            (packedWordAppend 2204
              freelyPackedNat%[
                  0x200000000000000000000000,
                  0x0000000000000000000000000200000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000000000000000020000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000020000002200,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000002000000
                ]))
          (packedWordAppend 4404
            (packedWordAppend 2204
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000002000000000,
                  0x0000000000000000000000000000000020000000000000000000000000002000
                ]
              freelyPackedNat%[
                  0x20000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000200000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000200,
                  0x0000020000000000000000000200000000000000000000000000000000000000
                ])
            (packedWordAppend 2200
              freelyPackedNat%[
                  0x2000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000020000000000000000000000000,
                  0x0000000020000000000000020000000000000000000000000002000000200000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000,
                  0x0002000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000002000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000200000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8812
          (packedWordAppend 4408
            (packedWordAppend 2204
              freelyPackedNat%[
                  0x2000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0020000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000220000000000002000000000000020000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2204
              freelyPackedNat%[
                  0x20000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000020000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000020000000200000020000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000
                ]))
          (packedWordAppend 4404
            (packedWordAppend 2204
              freelyPackedNat%[
                  0x2,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000200000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000
                ])
            (packedWordAppend 2200
              freelyPackedNat%[
                  0x200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000220000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000002000000002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 30 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk30 : List ShiftMaskRow :=
  [⟨16,
      (packedWordAppend 17788
        (packedWordAppend 8892
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000000000200000000000000000000000000020,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0020000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000000000000000000000000000000000000000000000000000002002,
                  0x0000000000000000000000000002000000000000000000000000000200200000,
                  0x0000000000000000000000000000000002000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000200000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000020000000000000000020000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000002000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000020000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200200000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000020000
                ])))
        (packedWordAppend 8892
          (packedWordAppend 4448
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000000000000000000200000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000002000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000002000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000020000000000,
                  0x0000000000000000000020000000000000000000000000000000200000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x200000000000000000000000000000000000002000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4444
            (packedWordAppend 2224
              freelyPackedNat%[
                  0x20000000000000000020000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 31 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk31 : List ShiftMaskRow :=
  [⟨17,
      (packedWordAppend 17480
        (packedWordAppend 8740
          (packedWordAppend 4372
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000
                ])
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x2020000000000000000002000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4368
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x20000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x2000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000200000000000000000000,
                  0x0000000000000000000000000000000000020000000000000000000000000000,
                  0x0000000000000000000000000200000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000
                ])))
        (packedWordAppend 8740
          (packedWordAppend 4368
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x200000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0000000000000000000002000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000002000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000202000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4368
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x200000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x202000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000002000000,
                  0x0000000000020000000000000000000000000200000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x0000200000000000000000000000000020000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000002000000000000000000
                ]
              freelyPackedNat%[
                  0x2000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 32 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk32 : List ShiftMaskRow :=
  [⟨18,
      (packedWordAppend 17760
        (packedWordAppend 8880
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000020000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000002000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000020000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000,
                  0x0000000002000000000000000000000000000000000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000200000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  0x0000000000000000020000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8880
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000020000000000000200000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000020000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4440
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x2000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x200000000000000000000000000000000000000000000000000000000)
            (packedWordAppend 2220
              freelyPackedNat%[
                  0x20000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000020000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000
                ]))))⟩]

/-- Chunk 33 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk33 : List ShiftMaskRow :=
  [⟨19,
      (packedWordAppend 17492
        (packedWordAppend 8748
          (packedWordAppend 4372
            (packedWordAppend 2188
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x20000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4372
            (packedWordAppend 2188
              freelyPackedNat%[
                  0x20000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x2,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000020000000000000000020000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000200000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8744
          (packedWordAppend 4372
            (packedWordAppend 2188
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  0x0000000000000002000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000002000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000000000000002000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000020000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2184 0x0
              freelyPackedNat%[
                  0x2000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000
                ]))
          (packedWordAppend 4372
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x2000000000000000000000000000)
            (packedWordAppend 2184
              freelyPackedNat%[
                  0x20000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000020000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 34 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk34 : List ShiftMaskRow :=
  [⟨20,
      (packedWordAppend 16328
        (packedWordAppend 8164
          (packedWordAppend 4080
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000000000000000000,
                0x0000000002000000000000020000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000020000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000200000000000000000000000,
                9 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000002000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x200000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000002000000000,
                3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000020000000000000000000,
                0x0000000000000000000002000000000000000000000000000000000000000000,
                3 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 4080
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000000000000000,
                8 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000020000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000002000000000000000000000000000200000000000000000000,
                0x0000000000000000000002000000000000000000000000000000000000000000,
                0x0000002000000000000000000000000000000000000000000000000000000000,
                0x0000000000002000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x20000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000200000000,
                9 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000200000000000,
                3 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]))
        (packedWordAppend 8164
          (packedWordAppend 4080
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000002000000000,
                0x0000000000000000000000000000000000000000200000000000000000000000,
                0x0000000000020000000000000000000000000000000000000000000000000000,
                7 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000020000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000002000000000000000000002000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x2200000000000020000000000000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000020000000000000000000200000000000000000000000000000,
                3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000002000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000002000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000020,
                0x0000002000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000200000000000
              ])
          (packedWordAppend 4080
            freelyPackedNat%[
                0x2000000000,
                3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000020000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000002000000000000000,
                6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000020000000000000000000000000000000000000000000,
                0x0000000000000000000200000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x200000000,
                9 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000200000000000000000000000000000000000000000000000000000,
                4 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])))⟩]

/-- Chunk 35 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk35 : List ShiftMaskRow :=
  [⟨21,
      (packedWordAppend 16724
        (packedWordAppend 8360
          (packedWordAppend 4180
            (packedWordAppend 2092
              freelyPackedNat%[
                  0x20000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000020000000000000,
                  0x0000000000200000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000002000000000000000000020000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000200000000000,
                  0x0020000000000000000000000000000000000000000000000000000020000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2088
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000200000000000000000000000000000000
                ]))
          (packedWordAppend 4180
            (packedWordAppend 2088
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000020000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000000200000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2088 0x0
              freelyPackedNat%[
                  0x200002,
                  0x0000002000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000020000,
                  0x0000000000000000000000000000000200000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8360
          (packedWordAppend 4180
            (packedWordAppend 2092
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0200000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000200000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000
                ])
            (packedWordAppend 2088
              freelyPackedNat%[
                  0x200000200000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000020000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  0x0000000020000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000002000000000000000000000
                ]))
          (packedWordAppend 4180
            (packedWordAppend 2088
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200,
                  0x2000000000000000000000000000000000020000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000
                ])
            (packedWordAppend 2088
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000020000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000020000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000002000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000002000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000020000000000000000000000
                ]))))⟩]

/-- Chunk 36 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk36 : List ShiftMaskRow :=
  [⟨22,
      (packedWordAppend 17336
        (packedWordAppend 8668
          (packedWordAppend 4332
            (packedWordAppend 2168
              freelyPackedNat%[
                  0x200000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000
                ]
              freelyPackedNat%[
                  0x2000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000002000000000000000000000000000000000000000,
                  0x0002000000200000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2164
              freelyPackedNat%[
                  0x20000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000020000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000020000000000000000000,
                  0x0000000000000000200000000000000000000000002000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4332
            (packedWordAppend 2168
              freelyPackedNat%[
                  0x200000000000020000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2164
              freelyPackedNat%[
                  0x20000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000200000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8668
          (packedWordAppend 4332
            (packedWordAppend 2168
              freelyPackedNat%[
                  0x200000000000000000,
                  0x0002000000000000000000000000000000000200000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000200000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000002000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2164
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4332
            (packedWordAppend 2168
              freelyPackedNat%[
                  0x2000000200000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000200000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000002000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000200000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2164
              freelyPackedNat%[
                  0x200000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000200000000000000000000000000002000000
                ]
              freelyPackedNat%[
                  0x200000020000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000200000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 37 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk37 : List ShiftMaskRow :=
  [⟨23,
      (packedWordAppend 17184
        (packedWordAppend 8592
          (packedWordAppend 4296
            (packedWordAppend 2148
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000020000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2148 0x0
              freelyPackedNat%[
                  0x20000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4296
            (packedWordAppend 2148
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000200000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2148
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000200,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)))
        (packedWordAppend 8592
          (packedWordAppend 4296
            (packedWordAppend 2148
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2148
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4296
            (packedWordAppend 2148
              freelyPackedNat%[
                  0x200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2148
              freelyPackedNat%[
                  0x2000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000020000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000002002000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩,
    ⟨24,
      (packedWordAppend 17664
        (packedWordAppend 8832
          (packedWordAppend 4416
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000000000000002000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000020000000000000000000000000000000000000000020,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x20000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0))
          (packedWordAppend 4416
            (packedWordAppend 2208 0x2000000000000000000000000000000000000
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000002000000000000000000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x20000000,
                  0x0000000000000000000000000000000000200000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)))
        (packedWordAppend 8832
          (packedWordAppend 4416
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x2000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000020000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000002000000000000000000000000000,
                  0x0000000000000000000000000000000000000000200000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4416
            (packedWordAppend 2208
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000002,
                  0x0000000000000000000000000000000000000000000000200000000000000000,
                  0x0000000000000000000000000000000000000000000000000000002000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000002000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2208 0x0
              freelyPackedNat%[
                  0x200000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩]

/-- Chunk 38 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk38 : List ShiftMaskRow :=
  [⟨25,
      (packedWordAppend 17312
        (packedWordAppend 8656
          (packedWordAppend 4328
            (packedWordAppend 2164
              freelyPackedNat%[
                  0x200000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000002000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000020,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2164 0x0 0x0))
          (packedWordAppend 4328
            (packedWordAppend 2164
              freelyPackedNat%[
                  0x20000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2164
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000200000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8656
          (packedWordAppend 4328
            (packedWordAppend 2164 0x0
              freelyPackedNat%[
                  0x20000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0002000000000000000000000000000000000000000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2164
              freelyPackedNat%[
                  0x200000000000002000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000002000000000000000000000000000000000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000200000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4328
            (packedWordAppend 2164
              freelyPackedNat%[
                  0x20000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000200000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2164 0x0
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩,
    ⟨26,
      (packedWordAppend 15196
        (packedWordAppend 7600
          (packedWordAppend 3800
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000000000000000,
                3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000020,
                7 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000020000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000002000,
                0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x20000000000000000,
                7 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3800 0x0 0x0))
        (packedWordAppend 7596
          (packedWordAppend 3800
            freelyPackedNat%[
                0x20000000000000,
                11 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x20000000000000000000000000000,
                5 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3796 0x0
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000
              ])))⟩,
    ⟨27,
      (packedWordAppend 15868
        (packedWordAppend 7932
          (packedWordAppend 3968
            freelyPackedNat%[
                0x20000000000000000000000000000000,
                15 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000,
                12 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3964
            freelyPackedNat%[
                0x2000000,
                0x0000000000000000000000000000000000000000000000000000000000200000,
                0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000200000000000000000000000000000,
                12 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x200000000000000000,
                13 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000020000000000000000000000000000000000000000000000000000
              ]))
        (packedWordAppend 7932
          (packedWordAppend 3968
            freelyPackedNat%[
                0x200,
                10 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000002000000000000000000000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x2000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000200000,
                8 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3964
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000,
                6 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x20000000000000000000000000,
                4 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])))⟩]

/-- Chunk 39 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk39 : List ShiftMaskRow :=
  [⟨28,
      (packedWordAppend 14612
        (packedWordAppend 7304
          (packedWordAppend 3652
            freelyPackedNat%[
                0x200000000000000000,
                4 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000020000000,
                0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000200000000000000000000000000000000000000000000,
                7 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x2000000,
                11 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000020000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3652
            freelyPackedNat%[
                0x200000000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x200000000000000000000000000000000,
                5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000200000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000002000000000000000000000000000000000020000000000000000000000,
                0x0000000020000000000000000000000000000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000002000000000
              ]))
        (packedWordAppend 7304
          (packedWordAppend 3652
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000000000000000,
                5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000020000000000000000000000000000000000,
                3 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x200000000000000000000000000000000000,
                3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000200000000000000000000000
              ])
          (packedWordAppend 3652
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000000,
                6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000002000000000000000000000000000000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000200000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000,
                10 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])))⟩,
    ⟨29,
      (packedWordAppend 16872
        (packedWordAppend 8436
          (packedWordAppend 4220
            (packedWordAppend 2108
              freelyPackedNat%[
                  0x2000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2108
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x200000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4216 (packedWordAppend 2108 0x0 0x0)
            (packedWordAppend 2108 0x0 0x0)))
        (packedWordAppend 8436
          (packedWordAppend 4216
            (packedWordAppend 2108 0x0
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2108 0x0
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4216
            (packedWordAppend 2108
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              freelyPackedNat%[
                  0x2000000000000000,
                  3 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2108 0x0
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))))⟩,
    ⟨30,
      (packedWordAppend 13392
        (packedWordAppend 6696
          (packedWordAppend 3348
            freelyPackedNat%[
                0x20000,
                13 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x2,
                5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000020000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3348
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000000,
                2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000200000000000000000000000000000000000000000000,
                9 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000002000000000000000000000000000000000000000,
                3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000200000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000200000000000000000000000000000000000000000000000000000000000,
                5 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]))
        (packedWordAppend 6696
          (packedWordAppend 3348
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000000000,
                6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0020000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 3348
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000002000000000,
                11 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x20000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000002000000000000000000,
                5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000200000000000000000
              ])))⟩]

/-- Chunk 40 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk40 : List ShiftMaskRow :=
  [⟨31,
      (packedWordAppend 14584
        (packedWordAppend 7292
          (packedWordAppend 3644
            freelyPackedNat%[
                0x2000000000000000,
                14 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000000000,
                11 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3644
            freelyPackedNat%[
                0x2000000000000000000000000000,
                5 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0))
        (packedWordAppend 7292
          (packedWordAppend 3644
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000000000000,
                3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000020000000000000000000000000000000000000000,
                9 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x20000000000000000000000,
                5 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000020000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3644
            freelyPackedNat%[
                0x2000000000,
                8 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)))⟩,
    ⟨32,
      (packedWordAppend 17620
        (packedWordAppend 8812
          (packedWordAppend 4404
            (packedWordAppend 2204
              freelyPackedNat%[
                  0x200000000000000000000000000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2200 0x0 0x0))
          (packedWordAppend 4404
            (packedWordAppend 2204 0x0
              freelyPackedNat%[
                  0x200000000000000000000000000,
                  2 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2200 0x0
              freelyPackedNat%[
                  0x2000,
                  6 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])))
        (packedWordAppend 8808
          (packedWordAppend 4404 (packedWordAppend 2204 0x0 0x0)
            (packedWordAppend 2200 0x0
              freelyPackedNat%[
                  0x2000000000000000000000,
                  7 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4404 (packedWordAppend 2200 0x0 0x0)
            (packedWordAppend 2200 0x0 0x0))))⟩,
    ⟨33,
      (packedWordAppend 14260
        (packedWordAppend 7128
          (packedWordAppend 3564
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000000000000000000000,
                13 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 3564 0x0 0x0))
        (packedWordAppend 7128
          (packedWordAppend 3564 0x0
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000000000000000,
                9 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3564 0x0
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000000,
                3 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])))⟩,
    ⟨34,
      (packedWordAppend 15320
        (packedWordAppend 7660
          (packedWordAppend 3828
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000000000000000000000,
                14 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 3828
            freelyPackedNat%[
                0x2000000000,
                14 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0))
        (packedWordAppend 7660 (packedWordAppend 3828 0x0 0x0)
          (packedWordAppend 3828 0x0 0x0)))⟩,
    ⟨35,
      (packedWordAppend 13296
        (packedWordAppend 6648
          (packedWordAppend 3324
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000000000000000000000000,
                6 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000000000000000002000,
                5 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 3324 0x0
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000000000000000000000,
                7 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]))
        (packedWordAppend 6648
          (packedWordAppend 3324
            freelyPackedNat%[
                0x2000000000,
                0x0000000000000000000000000000000000000200000000000000000000000000,
                3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
                0x0000000000000000000000000000000000000000000000200000000000000000,
                7 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x200000000000000000000000000000000000000000000,
                5 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3324
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000000000000,
                9 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x2000000000000000000000000000,
                12 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])))⟩,
    ⟨36,
      (packedWordAppend 17448
        (packedWordAppend 8724
          (packedWordAppend 4360
            (packedWordAppend 2180
              freelyPackedNat%[
                  0x2000000000000000000000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2180 0x2000000000000000000000000000000000000000 0x0))
          (packedWordAppend 4360 (packedWordAppend 2180 0x0 0x0)
            (packedWordAppend 2180 0x0 0x0)))
        (packedWordAppend 8724
          (packedWordAppend 4360 (packedWordAppend 2180 0x0 0x0)
            (packedWordAppend 2180 0x0 0x0))
          (packedWordAppend 4360 (packedWordAppend 2180 0x0 0x0)
            (packedWordAppend 2180 0x0 0x0))))⟩]

/-- Chunk 41 of the table `candidate27AlternativeMask686Via17794Masks`. -/
private def candidate27AlternativeMask686Via17794MasksChunk41 : List ShiftMaskRow :=
  [⟨38,
      (packedWordAppend 13608
        (packedWordAppend 6804
          (packedWordAppend 3400
            freelyPackedNat%[
                0x2000000000000000000,
                13 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 3400
            freelyPackedNat%[
                0x200000000000,
                13 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0))
        (packedWordAppend 6804 (packedWordAppend 3400 0x0 0x0)
          (packedWordAppend 3400 0x0 0x0)))⟩,
    ⟨39,
      (packedWordAppend 15016
        (packedWordAppend 7508
          (packedWordAppend 3756
            freelyPackedNat%[
                0x2000000000000000000000000000000000000000000,
                14 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000,
                10 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])
          (packedWordAppend 3752 0x0 0x0))
        (packedWordAppend 7508 (packedWordAppend 3752 0x0 0x0)
          (packedWordAppend 3752 0x0
            freelyPackedNat%[
                0x2000000000000,
                6 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ])))⟩,
    ⟨41,
      (packedWordAppend 8264
        (packedWordAppend 4132
          (packedWordAppend 2064
            freelyPackedNat%[
                0x20000,
                8 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 2064 0x0 0x0))
        (packedWordAppend 4132 (packedWordAppend 2064 0x0 0x0)
          (packedWordAppend 2064 0x0 0x0)))⟩,
    ⟨42,
      (packedWordAppend 16956
        (packedWordAppend 8480
          (packedWordAppend 4240
            (packedWordAppend 2120
              freelyPackedNat%[
                  0x200000000000000000,
                  8 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0)
            (packedWordAppend 2120 0x0
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000,
                  0x0000000000000000000000000000000000000000000000000000000000000000
                ]))
          (packedWordAppend 4240
            (packedWordAppend 2120 0x0
              freelyPackedNat%[
                  0x20000000000000000000000000000000000000000000000000000000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2120 0x0 0x0)))
        (packedWordAppend 8476
          (packedWordAppend 4240
            (packedWordAppend 2120 0x0
              freelyPackedNat%[
                  0x2000000000000000000000000000000000000000000000000000000,
                  5 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ])
            (packedWordAppend 2120 0x0 0x0))
          (packedWordAppend 4236 (packedWordAppend 2120 0x0 0x0)
            (packedWordAppend 2116
              freelyPackedNat%[
                  0x2000,
                  4 × 0x0000000000000000000000000000000000000000000000000000000000000000
                ]
              0x0))))⟩,
    ⟨43,
      (packedWordAppend 15080
        (packedWordAppend 7540
          (packedWordAppend 3772
            freelyPackedNat%[
                0x20000000000000000000000000000000000000000000000,
                14 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 3768 0x0 0x0))
        (packedWordAppend 7540 (packedWordAppend 3768 0x0 0x0)
          (packedWordAppend 3768 0x0 0x0)))⟩,
    ⟨44,
      (packedWordAppend 15716
        (packedWordAppend 7856
          (packedWordAppend 3928
            freelyPackedNat%[
                0x20000000000000000000000,
                15 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]
            0x0)
          (packedWordAppend 3928 0x0
            freelyPackedNat%[
                0x2000000000000000000000000000000000000,
                7 × 0x0000000000000000000000000000000000000000000000000000000000000000
              ]))
        (packedWordAppend 7856 (packedWordAppend 3928 0x0 0x0)
          (packedWordAppend 3928 0x0 0x0)))⟩,
    ⟨45,
      freelyPackedNat%[
          0x2000000000000000000000000000000000000000000000000000000,
          13 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨59,
      freelyPackedNat%[
          0x20000000000,
          36 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩]

private def candidate27AlternativeMask686Via17794Masks : List ShiftMaskRow :=
  candidate27AlternativeMask686Via17794MasksChunk28 ++
    candidate27AlternativeMask686Via17794MasksChunk29 ++
    candidate27AlternativeMask686Via17794MasksChunk30 ++
    candidate27AlternativeMask686Via17794MasksChunk31 ++
    candidate27AlternativeMask686Via17794MasksChunk32 ++
    candidate27AlternativeMask686Via17794MasksChunk33 ++
    candidate27AlternativeMask686Via17794MasksChunk34 ++
    candidate27AlternativeMask686Via17794MasksChunk35 ++
    candidate27AlternativeMask686Via17794MasksChunk36 ++
    candidate27AlternativeMask686Via17794MasksChunk37 ++
    candidate27AlternativeMask686Via17794MasksChunk38 ++
    candidate27AlternativeMask686Via17794MasksChunk39 ++
    candidate27AlternativeMask686Via17794MasksChunk40 ++
    candidate27AlternativeMask686Via17794MasksChunk41
private def candidate27AlternativeMask686Via17794Rows (r : Fin 35588) : Fin 1 × ℕ :=
  (0, ShiftMaskRow.select candidate27AlternativeMask686Via17794Masks r.val)
private def candidate27AlternativeMask686Via17794Tail :=
  periodicSquarefreeChoiceTail (P := 35588) (by decide)
    (fun _ : Fin 1 ↦ candidate27AlternativeMask686Via17794Option0)
    candidate27AlternativeMask686Via17794Rows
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
          candidate27RadicalWord35588D17794D4Criterion 795 29817 (by decide)
          candidate27RadicalWord35588D17794D4Values
          candidate27AlternativeMask686Via17794Masks (by decide +kernel)
          (by decide +kernel) (by decide +kernel) r hr
      simpa only [candidate27AlternativeMask686Via17794Rows,
        candidate27AlternativeMask686Via17794Option0, candidate27OrdinaryOption,
        DetSeventyFourLocalCriterion.radical, Bool.true_and, Nat.cast_one, mul_one,
        one_mul] using hg)

private def candidate27AlternativeMask686Via17794Quartic : SplitBinaryQuartic :=
  ⟨-1, -3, -1, -3, 5, 11, 29⟩
private def candidate27AlternativeMask686Via17794Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (2, 0), (-1, 1), (0, 1), (-2, 1), (1, 1), (-3, 1), (3, 0), (2, 1),
    (-4, 1), (4, 0), (-2, 2), (-1, 2), (-3, 2), (3, 1), (-5, 1), (0, 2), (5, 0), (1, 2),
    (-5, 2), (-6, 1)]

theorem candidate27AlternativeMask686Via17794_universal_of_comp {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 686).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 686) (B :=
        candidate27AlternativeMask686Via17794Quartic.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27AlternativeMask686Via17794Quartic
      candidate27AlternativeMask686Via17794Tail sharedBinaryWindowBasisR512 74795 15
      candidate27AlternativeMask686Via17794Pairs splitPrimeWindowExceptions _
      (fun e he _ ↦ splitPrimeWindowException_mem e he) (by decide +kernel) hc f he
  intro r
  exact
    ShiftMaskRow.selectedCost_le candidate27AlternativeMask686Via17794Masks
      (fun w ↦ (795 * w ^ 2 + 36) / 37) 74795 (by decide) (by decide +kernel) r.val

end Freely290
