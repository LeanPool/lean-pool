/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27OrdinaryCriterion004
public import LeanPool.Freely290.Candidate27RadicalWord820D410D4
public import LeanPool.Freely290.Candidate27UpgradeTargets
public import LeanPool.Freely290.CompactSquarefreeRows
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.DetSeventyFourRadicalShiftMasks
public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion410
public import LeanPool.Freely290.SharedBinaryWindowBasisR128Via512
public import LeanPool.Freely290.SharedBinaryWindowBasisR256Via512
public import LeanPool.Freely290.ShiftMaskWindowBound
public import LeanPool.Freely290.SplitPrimeBinaryWindow

/-! # Candidate 27 grouped radical masks 025

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

private def candidate27GroupedRadical582Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (6, 11, 18)
private def candidate27GroupedRadical582Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27GroupedRadical582Code) 820 :=
  candidate27OrdinaryOption candidate27RadicalWord820D410D4Criterion (by decide) 689
    (by
      intro t w y hy
      exact
        candidate27_represents_of_even_adjugate_coset candidate27GroupedRadical582Code
          (d := 689) (by decide +kernel) (by decide +kernel) w y hy)

private def candidate27GroupedRadical582Masks : List ShiftMaskRow :=
  [⟨1,
      freelyPackedNat%[
          0x26222a2622a22,
          0x2222622aa622aa2222e622a6222a66222a222aa222a62222e2222a222a6622ae,
          0x622aa622262222e2222a6222662226222aa6222a622ae22226622a6622a22222,
          0x2622a26222a222a22222e622226222e6222a22226222ae222a2222ae22222622
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x88c88088c8088,
          0xc888888008c800cc880888088c8088c8808880088808cc8808c880cc80888800,
          0x888008888888880c88808c888888888c800888808c8008c888888088c808c888,
          0x88c8088888088808c888088888888808c880cc8888c800c8808c88008c8888c8
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x4000000000,
          0x0000040000000000000000004000000000000004000000000000000000004000,
          0x0400000000400000400000000000000000004000000004000004000000000400,
          0x0000000000000000040000400004000000000000040000000000000000000000
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x40,
          0x0004000040000000000000000000000000000040000000000400000000000000,
          0x0000000000000000000400000000000000000000000000000000000000040000,
          0x0000000000400004000000000400000000000000000000000000000040004000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x40000400,
          0x0000004400040000440000000000000400004000000000440004400004000400,
          0x0040000040004400040000040000400040000440004400000000040000400000,
          0x0000000044000040004400000000400004000000000400000400040000040000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x4000004,
          0x0000000000000000000000000000000000400000000000000000040000000000,
          0x0000000000000000000000000000004000000004000000000000000000000000,
          0x4000040000000000000000000000000000040000000000000040000000000000
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x40000400000000000000000000000,
          0x0000000000040000000000000040000000000000000000000000000000000000,
          0x0000000400000000000000000000000000000000000000040000000000000000
        ]⟩,
    ⟨8,
      freelyPackedNat%[
          0x40000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000004000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨9,
      freelyPackedNat%[
          0x4000000000000000000000000000000,
          0x0000400000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨10,
      freelyPackedNat%[
          0x4000,
          0x0040000000000000000004000000000000000400040000000000000000000040,
          0x0000000400000000004000000000000000000000000000044000400000000040,
          0x0004000000000400000000004000040000000044000040000000004000000000
        ]⟩,
    ⟨11,
      freelyPackedNat%[
          0x400000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000400000000000000000000000000000,
          0x0000000000040000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨12, 0x400000000000⟩,
    ⟨13,
      freelyPackedNat%[
          0x4000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨15,
      freelyPackedNat%[
          0x4000000000000,
          0x0400000000000000000000400000000000000000004000000000000040000000,
          0x0000000000000000000000000000000004000000000000000000000004000000,
          0x0000000000000000000000040000000000400000000000000000000000400000
        ]⟩,
    ⟨20,
      freelyPackedNat%[
          0x400000000,
          0x0000000000000000000000000000000040000000000000000000000000000000,
          0x0000000000000000000000400000000000000000000000000000000000000004,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨25,
      freelyPackedNat%[
          0x4000000000000004000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000004000000000000004
        ]⟩,
    ⟨30,
      freelyPackedNat%[
          0x40000000000000000000000000000000000000,
          0x0004000000000000000000000004000000000000000000000000000000000000,
          0x0000400000000000000000000000000000000000000000000000000000000000
        ]⟩]
private def candidate27GroupedRadical582Rows (r : Fin 820) : Fin 1 × ℕ :=
  (0, ShiftMaskRow.select candidate27GroupedRadical582Masks r.val)
private def candidate27GroupedRadical582Tail :=
  periodicSquarefreeChoiceTail (P := 820) (by decide)
    (fun _ : Fin 1 ↦ candidate27GroupedRadical582Option0) candidate27GroupedRadical582Rows
    (by
      intro r hs
      have h2 : r.val % 4 ≠ 0 :=
        prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      have hr : candidate27RadicalWord820D410D4Required.testBit r.val = true :=
        by
        rw [candidate27RadicalWord820D410D4Guard r]
        simp only [decide_eq_true h2, Bool.and_self]
      have hg :=
        detSeventyFourRadicalShiftMasks (by decide)
          candidate27RadicalWord820D410D4Criterion 689 133 (by decide)
          candidate27RadicalWord820D410D4Values candidate27GroupedRadical582Masks
          (by decide +kernel) (by decide +kernel) (by decide +kernel) r hr
      simpa only [candidate27GroupedRadical582Rows, candidate27GroupedRadical582Option0,
        candidate27OrdinaryOption, DetSeventyFourLocalCriterion.radical, Bool.true_and,
        Nat.cast_one, mul_one, one_mul] using hg)

private def candidate27GroupedRadical582Quartic : SplitBinaryQuartic :=
  ⟨-1, -4, -1, -4, 5, -6, 29⟩
private def candidate27GroupedRadical582Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (2, 0), (1, 1), (0, 1), (2, 1), (-1, 1), (3, 1), (3, 0), (-2, 1),
    (4, 1), (4, 0), (2, 2), (1, 2), (3, 2), (0, 2), (-3, 1), (5, 2)]

theorem candidate27GroupedRadical582_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 582).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 582) (B :=
        candidate27GroupedRadical582Quartic.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27GroupedRadical582Quartic candidate27GroupedRadical582Tail
      sharedBinaryWindowBasisR256Via512 16760 13 candidate27GroupedRadical582Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      (by decide +kernel) hc f he
  intro r
  exact
    ShiftMaskRow.selectedCost_le candidate27GroupedRadical582Masks
      (fun w ↦ (689 * w ^ 2 + 36) / 37) 16760 (by decide) (by decide +kernel) r.val

private def candidate27GroupedRadical711Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (6, 11, 23)
private def candidate27GroupedRadical711Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27GroupedRadical711Code) 820 :=
  candidate27OrdinaryOption candidate27RadicalWord820D410D4Criterion (by decide) 819
    (by
      intro t w y hy
      exact
        candidate27_represents_of_even_adjugate_coset candidate27GroupedRadical711Code
          (d := 819) (by decide +kernel) (by decide +kernel) w y hy)

private def candidate27GroupedRadical711Masks : List ShiftMaskRow :=
  [⟨1,
      freelyPackedNat%[
          0xcceeccceecccc,
          0xecccecccceccccceccceeccceccccceccccecccecccceeccceeccccccccceccc,
          0xceccccccccccccceecccceccceeccccccccecccceccccccccceccccceccceccc,
          0xcceccccccccceccccecccccccceecccecccceecccccccccccccecccceccccccc
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x200002000,
          0x0000002000020000000000000220000200002000000000000000000000000000,
          0x0020002000002000000000200002000000002200020000220000000000000200,
          0x0000000000000200002000020000000020000020002200020000020000200020
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x200000000200000000002000000000000000000200000000002000220000200,
          0x0000000000000000020000000000000020000000002000000000000002000020,
          0x0000000000000000000000200000000000000000000000000000000002000002
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x20000000000000000000200000000000000000000000020000,
          0x0000000000020000000000000000002000000000000000000000000200000000,
          0x0200002200000000200002000000000000000000000000000000000000000200
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x2000002000220,
          0x0020000020000200020000220002200000000020000200000000000002200002,
          0x0002200000000200002000000000200000200020000020000000002000020000,
          0x0000220002000022000000000000020000200000000022000220000200020000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x20000000000000000000000020000000000000000000000000000000000,
          0x2000000000200000000020000000000000000000000002000002000000000000,
          0x0000000000020000000000000000000000000000020000000000200000000000
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x200000000000000000000000020000200000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000200002000000000000002000000000000000
        ]⟩,
    ⟨8, freelyPackedNat%[
        0x200000000000,
        0x0002000000000000000000000000000000000000000000000000000000000000
      ]⟩,
    ⟨9,
      freelyPackedNat%[
          0x2,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000200000000000000000
        ]⟩,
    ⟨10,
      freelyPackedNat%[
          0x200000000000,
          0x0002000000002000000000000000000000000200002000000000220000000000,
          0x0000000020000020000200020000020000000000000200002200000000000000,
          0x2000000000000000000020002200000000000002000000000000000000000000
        ]⟩,
    ⟨11,
      freelyPackedNat%[
          0x2000000000,
          0x0000020000000000000000000000000200000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨12, 0x20000000000000000000000000000000000000000000000000000000⟩,
    ⟨13,
      freelyPackedNat%[
          0x200000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨15,
      freelyPackedNat%[
          0x2000000000000000000000000000020000000000000020,
          0x0000000000000000000000002000000000000002000000000000020000000000,
          0x0000000000000000000200000000002000000000000000000000002000002000
        ]⟩,
    ⟨20,
      freelyPackedNat%[
          0x20000000000000000000000000000000,
          0x0000000002000000000000000000000002000000000000000000000000000000,
          0x0000000000200000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨25,
      freelyPackedNat%[
          0x20000000,
          0x0000000000000000000000000000000002000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000200000,
          0x0000000000000000000000000000000000020000000000000000000000000000
        ]⟩,
    ⟨30,
      freelyPackedNat%[
          0x200000000000000000000000000000000000000002000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000002,
          0x0000000000000000000000000000000000000000200000000000000000000000
        ]⟩]
private def candidate27GroupedRadical711Rows (r : Fin 820) : Fin 1 × ℕ :=
  (0, ShiftMaskRow.select candidate27GroupedRadical711Masks r.val)
private def candidate27GroupedRadical711Tail :=
  periodicSquarefreeChoiceTail (P := 820) (by decide)
    (fun _ : Fin 1 ↦ candidate27GroupedRadical711Option0) candidate27GroupedRadical711Rows
    (by
      intro r hs
      have h2 : r.val % 4 ≠ 0 :=
        prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      have hr : candidate27RadicalWord820D410D4Required.testBit r.val = true :=
        by
        rw [candidate27RadicalWord820D410D4Guard r]
        simp only [decide_eq_true h2, Bool.and_self]
      have hg :=
        detSeventyFourRadicalShiftMasks (by decide)
          candidate27RadicalWord820D410D4Criterion 819 133 (by decide)
          candidate27RadicalWord820D410D4Values candidate27GroupedRadical711Masks
          (by decide +kernel) (by decide +kernel) (by decide +kernel) r hr
      simpa only [candidate27GroupedRadical711Rows, candidate27GroupedRadical711Option0,
        candidate27OrdinaryOption, DetSeventyFourLocalCriterion.radical, Bool.true_and,
        Nat.cast_one, mul_one, one_mul] using hg)

private def candidate27GroupedRadical711Quartic : SplitBinaryQuartic :=
  ⟨-1, -4, -1, -4, 5, -1, 29⟩
private def candidate27GroupedRadical711Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (-1, 1), (2, 1), (3, 0), (-2, 1), (3, 1),
    (4, 0), (-3, 1), (4, 1), (1, 2), (0, 2), (-1, 2), (3, 2), (-4, 1), (5, 1)]

theorem candidate27GroupedRadical711_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 711).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 711) (B :=
        candidate27GroupedRadical711Quartic.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27GroupedRadical711Quartic candidate27GroupedRadical711Tail
      sharedBinaryWindowBasisR256Via512 19922 13 candidate27GroupedRadical711Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      (by decide +kernel) hc f he
  intro r
  exact
    ShiftMaskRow.selectedCost_le candidate27GroupedRadical711Masks
      (fun w ↦ (819 * w ^ 2 + 36) / 37) 19922 (by decide) (by decide +kernel) r.val

private def candidate27GroupedRadical504Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (6, 7, 25)
private def candidate27GroupedRadical504Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27GroupedRadical504Code) 820 :=
  candidate27OrdinaryOption candidate27RadicalWord820D410D4Criterion (by decide) 611
    (by
      intro t w y hy
      exact
        candidate27_represents_of_even_adjugate_coset candidate27GroupedRadical504Code
          (d := 611) (by decide +kernel) (by decide +kernel) w y hy)

private def candidate27GroupedRadical504Masks : List ShiftMaskRow :=
  [⟨1,
      freelyPackedNat%[
          0xccceeccceeccc,
          0xccccccecccceccccccccccccceecccceccceeccccccccecccceccccccccceccc,
          0xcceccceccccceccccccccceccccecccccccceecccecccceecccccccccccccecc,
          0xcceccccccccceeccceeccccecccecccceccccceccceeccceccccceccccecccec
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x2000000000000022000020002000000000200002000000000200000200020000,
          0x0200000000020000200000000220002000020000000000000020000200000000,
          0x0200002200000000200002000000000200002000000000000002000022000200
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x20000200000,
          0x0000220002000000000000000000022000000000000000000000000000000000,
          0x2000000000200000000020000000000000000000000002000002000000000000,
          0x0000000000020000000000200000000000000000020000000000200000000000
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x2000000000000000000000000200000000020000000,
          0x0000000000000000000002000000000020000000000000000000200020000020,
          0x0002000000000000000000000000200002000000000000002000000000000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x200000000020,
          0x0002000000002200020000220000000000000200002000000000220002200002,
          0x0002000020000020002200020000020000200020000220002200000000020000,
          0x2000000000000022000020002200000000200002000000000200000200020000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x200000200000000000000000000000220000000002000000000000,
          0x0000000000000000020000000000000200000000002000000000000002000000,
          0x0000000020000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x2,
          0x0000000000000000000200000000000000000000000000000000002000000000,
          0x0000000000000002000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000020000000000000000000200000000000000000
        ]⟩,
    ⟨8,
      freelyPackedNat%[
          0x20000000000000000000,
          0x0000000000000000000000000000000000000000200000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨9,
      freelyPackedNat%[
          0x200000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000002
        ]⟩,
    ⟨10,
      freelyPackedNat%[
          0x2000002000200,
          0x0020000020000000000000000000200020000020000200000000000000000000,
          0x0000000002000000000000000000200002000000000000000000020000000000,
          0x0000020000200000000200000000022000000000000020000000000000002000
        ]⟩,
    ⟨11,
      freelyPackedNat%[
          0x200000000000000000000000000000000000000000000000000000000000200,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000200000000000000000000000000
        ]⟩,
    ⟨12, 0x20000000000000000000000000000000000000000000000000000000000000000000⟩,
    ⟨13,
      freelyPackedNat%[
          0x20000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨15,
      freelyPackedNat%[
          0x20000000,
          0x0000000200000000000000000000000002000000000000002000000000000020,
          0x0000000000000000000000000000000000000002000000000000000000000002,
          0x0000000002000000000000000000000000000000200000000020000000000000
        ]⟩,
    ⟨20,
      freelyPackedNat%[
          0x200000000000000000000000000000000000000002000000000,
          0x0000200000000000000000000000000000000000000002000000000000000000
        ]⟩,
    ⟨25,
      freelyPackedNat%[
          0x2000000000000000000000000000000000000,
          0x0000200000000000000000000000000000000000000000000000000000200000,
          0x0000000000000000000000000000000000020000000000000000000000000000
        ]⟩,
    ⟨30,
      freelyPackedNat%[
          0x2000000000000000000000000000020000000000000000,
          0x0000000000000000000000002000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000002000000000
        ]⟩]
private def candidate27GroupedRadical504Rows (r : Fin 820) : Fin 1 × ℕ :=
  (0, ShiftMaskRow.select candidate27GroupedRadical504Masks r.val)
private def candidate27GroupedRadical504Tail :=
  periodicSquarefreeChoiceTail (P := 820) (by decide)
    (fun _ : Fin 1 ↦ candidate27GroupedRadical504Option0) candidate27GroupedRadical504Rows
    (by
      intro r hs
      have h2 : r.val % 4 ≠ 0 :=
        prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      have hr : candidate27RadicalWord820D410D4Required.testBit r.val = true :=
        by
        rw [candidate27RadicalWord820D410D4Guard r]
        simp only [decide_eq_true h2, Bool.and_self]
      have hg :=
        detSeventyFourRadicalShiftMasks (by decide)
          candidate27RadicalWord820D410D4Criterion 611 133 (by decide)
          candidate27RadicalWord820D410D4Values candidate27GroupedRadical504Masks
          (by decide +kernel) (by decide +kernel) (by decide +kernel) r hr
      simpa only [candidate27GroupedRadical504Rows, candidate27GroupedRadical504Option0,
        candidate27OrdinaryOption, DetSeventyFourLocalCriterion.radical, Bool.true_and,
        Nat.cast_one, mul_one, one_mul] using hg)

private def candidate27GroupedRadical504Quartic : SplitBinaryQuartic :=
  ⟨-1, -4, -1, -8, 5, 1, 29⟩
private def candidate27GroupedRadical504Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (-1, 1), (2, 1), (-2, 1), (3, 0), (3, 1),
    (1, 2), (0, 2), (-3, 1), (4, 0), (3, 2), (-4, 1), (5, 0)]

theorem candidate27GroupedRadical504_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 504).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 504) (B :=
        candidate27GroupedRadical504Quartic.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27GroupedRadical504Quartic candidate27GroupedRadical504Tail
      sharedBinaryWindowBasisR128Via512 14863 12 candidate27GroupedRadical504Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      (by decide +kernel) hc f he
  intro r
  exact
    ShiftMaskRow.selectedCost_le candidate27GroupedRadical504Masks
      (fun w ↦ (611 * w ^ 2 + 36) / 37) 14863 (by decide) (by decide +kernel) r.val

private def candidate27GroupedRadical242Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (3, 10, 20)
private def candidate27GroupedRadical242Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27GroupedRadical242Code) 820 :=
  candidate27OrdinaryOption candidate27RadicalWord820D410D4Criterion (by decide) 351
    (by
      intro t w y hy
      exact
        candidate27_represents_of_even_adjugate_coset candidate27GroupedRadical242Code
          (d := 351) (by decide +kernel) (by decide +kernel) w y hy)

private def candidate27GroupedRadical242Masks : List ShiftMaskRow :=
  [⟨1,
      freelyPackedNat%[
          0xccceccccceccc,
          0xeeccceccccceccccecccecccceeccceecccccccccecccceccccccccccccceecc,
          0xcceccceeccccccccecccceccccccccceccccceccceccccceccccccccceccccec,
          0xccccccceecccecccceecccccccccccccecccceccccccccceeccceeccccecccec
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x200000,
          0x0000000000200002000000002000020000220000000000000200002000000000,
          0x2200020000020002000020000020002000020000000000200020000220002200,
          0x0000000000000000000000000022000000002000000000200002000000000200
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x20000000000,
          0x0000200000000020000000000000000000000000000022000000000200000000,
          0x0000000000200000000000000200000000000000200000000002000000000000,
          0x0020002000020000200000000000000000000000000000000000000022000000
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x200020000,
          0x0000000000000000000000000000000000002000000000000020000020000000,
          0x0000000000002000000000200002000000000000002000000000000000000000,
          0x0002000000000000000000000000000002000000000200000000000000000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x22000020,
          0x0022000000002000020000000002000002000200000200000000020000200000,
          0x0002200020000220000000000000200002000000000220002200002000200002,
          0x0000020002200020000020000200020000220002200000000020000200000000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x2000000000000000000000000000000000200000000000000000000000,
          0x0000000000000000020000000000000000002000000000000000200000000000,
          0x0000000000000200000000020000200000000020002000000000000000000000
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x2,
          0x0000000002000000000000000000000000000002000000000000000000020000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0200000000000000000002000000000000000000000000000000000000000000
        ]⟩,
    ⟨8,
      freelyPackedNat%[
          0x200000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000200000000000000000000000000000000
        ]⟩,
    ⟨9,
      freelyPackedNat%[
          0x2000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000020000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨10,
      freelyPackedNat%[
          0x2000000000200,
          0x0000000020000000000000020000200020000020000000020000200002000000,
          0x0000000002000000000000022000020000200000000000000000000000000000,
          0x2000200000000000000000000000000000000000000022000000000000020000
        ]⟩,
    ⟨11,
      freelyPackedNat%[
          0x2000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000200000000000000000000000000000000000000002
        ]⟩,
    ⟨12,
      freelyPackedNat%[
          0x2000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨13, 0x20000000000000000000000⟩,
    ⟨15,
      freelyPackedNat%[
          0x200000200000000000000000000000000000000002000000000000000,
          0x0000000000000000000000000000000000000020000000000000020000000000,
          0x0000000000000002000200000000002000000000000000000200000000002000
        ]⟩,
    ⟨20,
      freelyPackedNat%[
          0x200000000000000000000000000000000000000002,
          0x0000000000000000002000000000000000000000000000000000000000020000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨25,
      freelyPackedNat%[
          0x2000000000000000000000000000000000000000000020,
          0x0000000000000000000000000000000000000002000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000002000000000
        ]⟩,
    ⟨30,
      freelyPackedNat%[
          0x200000000000,
          0x0000000000000000000000000000000000000000002000000000000000000000,
          0x0000000000000000000200000000000000000000000000000000000000000000,
          0x0000000000000000000000002000000000000000000000000000000000000000
        ]⟩]
private def candidate27GroupedRadical242Rows (r : Fin 820) : Fin 1 × ℕ :=
  (0, ShiftMaskRow.select candidate27GroupedRadical242Masks r.val)
private def candidate27GroupedRadical242Tail :=
  periodicSquarefreeChoiceTail (P := 820) (by decide)
    (fun _ : Fin 1 ↦ candidate27GroupedRadical242Option0) candidate27GroupedRadical242Rows
    (by
      intro r hs
      have h2 : r.val % 4 ≠ 0 :=
        prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      have hr : candidate27RadicalWord820D410D4Required.testBit r.val = true :=
        by
        rw [candidate27RadicalWord820D410D4Guard r]
        simp only [decide_eq_true h2, Bool.and_self]
      have hg :=
        detSeventyFourRadicalShiftMasks (by decide)
          candidate27RadicalWord820D410D4Criterion 351 133 (by decide)
          candidate27RadicalWord820D410D4Values candidate27GroupedRadical242Masks
          (by decide +kernel) (by decide +kernel) (by decide +kernel) r hr
      simpa only [candidate27GroupedRadical242Rows, candidate27GroupedRadical242Option0,
        candidate27OrdinaryOption, DetSeventyFourLocalCriterion.radical, Bool.true_and,
        Nat.cast_one, mul_one, one_mul] using hg)

private def candidate27GroupedRadical242Quartic : SplitBinaryQuartic :=
  ⟨-1, -7, -1, -5, 5, -4, 29⟩
private def candidate27GroupedRadical242Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (-1, 1), (3, 1), (2, 2), (1, 2),
    (3, 2), (-2, 1), (4, 1), (0, 2), (4, 0), (5, 2)]

theorem candidate27GroupedRadical242_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 242).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 242) (B :=
        candidate27GroupedRadical242Quartic.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27GroupedRadical242Quartic candidate27GroupedRadical242Tail
      sharedBinaryWindowBasisR128Via512 8538 12 candidate27GroupedRadical242Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      (by decide +kernel) hc f he
  intro r
  exact
    ShiftMaskRow.selectedCost_le candidate27GroupedRadical242Masks
      (fun w ↦ (351 * w ^ 2 + 36) / 37) 8538 (by decide) (by decide +kernel) r.val

end Freely290
