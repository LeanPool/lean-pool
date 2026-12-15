/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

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
public import LeanPool.Freely290.SharedBinaryWindowBasisR512
public import LeanPool.Freely290.ShiftMaskWindowBound
public import LeanPool.Freely290.SplitPrimeBinaryWindow

/-! # Candidate 27 grouped radical masks 024

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

private def candidate27GroupedRadical650Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (5, 15, 20)
private def candidate27GroupedRadical650Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27GroupedRadical650Code) 820 :=
  candidate27OrdinaryOption candidate27RadicalWord820D410D4Criterion (by decide) 3029
    (by
      intro t w y hy
      apply candidate27_represents_of_prime_coset candidate27GroupedRadical650Code w y
      rw [show
          oneTwoFiveNeighborTwentySevenUpgradeDelta candidate27GroupedRadical650Code =
            3029
          by decide +kernel]
      exact hy)

private def candidate27GroupedRadical650Masks : List ShiftMaskRow :=
  [⟨1,
      freelyPackedNat%[
          0xaa6222a622ae2,
          0x2226622a6622a222222622a26222a222a22222e622226222e6222a22226222ae,
          0x222a2222ae2222262226222a2622a222222622aa622aa2222e622a6222a66222,
          0xa222aa222a62222e2222a222a6622ae622aa622262222e2222a6222662226222
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x888808c8008,
          0xc8888880888808cc8888c8088c88088808c88808888888880888808c888c8800,
          0x8c808888008c8888c888888088c808c88888c800888008888088808c88088888,
          0x0cc800cc8088c880c8880c88088c8008c800888888c8808c880888888c888cc8
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x4,
          0x0000000000000000000000000000000000040000400000000040004000004000,
          0x0000000000400000000000000000000400000000000004000004000040000000,
          0x0000000000040000040000400000000000000400000000000000400000000000
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x4000000,
          0x0000000000000000004000040000000004000000000000000000040000000000,
          0x4000400000000000000000004000040000000000000000000000000000000000,
          0x0000040000000000000040000000000000000000000000400000000000000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x4000440004000,
          0x0040000400040000440004400000000040000400000000000004400004000440,
          0x0000000400004000000000400000400040000040000000004000040000000044,
          0x0004000044000000000000040000400000000044000440000400040000400000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x400000000000,
          0x0000000000000000000000000000040000000000000400000000000000000000,
          0x0000000000000040000040000000000000400000000040000000000000000000,
          0x4000000000000000000000000000000000000000040000000040000000000000
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x40000000000000000000000004000000000000004000000000000000000,
          0x0000004000000000000000000000000000000000040000000000000000000400,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨8,
      freelyPackedNat%[
          0x400000000000000000000000000000000000000000000000000000,
          0x0000000000000000000004000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨9,
      freelyPackedNat%[
          0x400000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000040000000000000000000000000000
        ]⟩,
    ⟨10,
      freelyPackedNat%[
          0x4000000000000000000040000400004000000000040000000000000000,
          0x0044000040000400000000000004000000000400000400040000000000000000,
          0x0000400000000440004000004000000000000000000000000000004000040000
        ]⟩,
    ⟨11,
      freelyPackedNat%[
          0x400000000000000000000000000000000000,
          0x0000040000000000000000000000000000000004000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨12,
      freelyPackedNat%[
          0x400000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨13,
      freelyPackedNat%[
          0x4000000000,
          3 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨15,
      freelyPackedNat%[
          0x400000000004000000000000004000000000000004000000000000040000000,
          0x0000000000000000000000000000000004000000000000000000400000000000,
          0x0000000000000000000000000000040000000000000000004000000000000004
        ]⟩,
    ⟨20,
      freelyPackedNat%[
          0x400,
          0x0000000000000000000000000000000000000000040000000000000000000000,
          0x0000000000000000004000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000004000000000000000000000000000000
        ]⟩,
    ⟨25,
      freelyPackedNat%[
          0x400000000000000000,
          0x0000000000000000040000040000000000000000000000000000000000400000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨30,
      freelyPackedNat%[
          0x4000000000000004000000,
          0x0000000000000000000400000000000000400000000000000000000000000000
        ]⟩]
private def candidate27GroupedRadical650Rows (r : Fin 820) : Fin 1 × ℕ :=
  (0, ShiftMaskRow.select candidate27GroupedRadical650Masks r.val)
private def candidate27GroupedRadical650Tail :=
  periodicSquarefreeChoiceTail (P := 820) (by decide)
    (fun _ : Fin 1 ↦ candidate27GroupedRadical650Option0) candidate27GroupedRadical650Rows
    (by
      intro r hs
      have h2 : r.val % 4 ≠ 0 :=
        prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      have hr : candidate27RadicalWord820D410D4Required.testBit r.val = true :=
        by
        rw [candidate27RadicalWord820D410D4Guard r]
        simp only [decide_eq_true h2]
      have hg :=
        detSeventyFourRadicalShiftMasks (by decide)
          candidate27RadicalWord820D410D4Criterion 3029 133 (by decide)
          candidate27RadicalWord820D410D4Values candidate27GroupedRadical650Masks
          (by decide +kernel) (by decide +kernel) (by decide +kernel) r hr
      simpa only [candidate27GroupedRadical650Rows, candidate27GroupedRadical650Option0,
        candidate27OrdinaryOption, DetSeventyFourLocalCriterion.radical, Bool.true_and,
        Nat.cast_one, mul_one, one_mul] using hg)

private def candidate27GroupedRadical650Quartic : SplitBinaryQuartic :=
  ⟨-1, -5, -1, 0, 5, -4, 29⟩
private def candidate27GroupedRadical650Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (2, 0), (1, 1), (0, 1), (2, 1), (-1, 1), (3, 0), (3, 1), (-2, 1),
    (4, 1), (4, 0), (1, 2), (-3, 1), (2, 2), (0, 2), (3, 2), (5, 1), (-1, 2), (4, 2),
    (5, 0), (5, 2), (-5, 1), (-3, 2)]

theorem candidate27GroupedRadical650_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 650).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 650) (B :=
        candidate27GroupedRadical650Quartic.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27GroupedRadical650Quartic candidate27GroupedRadical650Tail
      sharedBinaryWindowBasisR512 73679 15 candidate27GroupedRadical650Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      (by decide +kernel) hc f he
  intro r
  exact
    ShiftMaskRow.selectedCost_le candidate27GroupedRadical650Masks
      (fun w ↦ (3029 * w ^ 2 + 36) / 37) 73679 (by decide) (by decide +kernel) r.val

private def candidate27GroupedRadical519Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (8, 11, 13)
private def candidate27GroupedRadical519Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27GroupedRadical519Code) 820 :=
  candidate27OrdinaryOption candidate27RadicalWord820D410D4Criterion (by decide) 624
    (by
      intro t w y hy
      exact
        candidate27_represents_of_even_adjugate_coset candidate27GroupedRadical519Code
          (d := 624) (by decide +kernel) (by decide +kernel) w y hy)

private def candidate27GroupedRadical519Masks : List ShiftMaskRow :=
  [⟨1,
      freelyPackedNat%[
          0x88ca888aa888a,
          0x888cca888ca88ce8888aa88caa88c888888a88c8a888c888c88888ea8888a888,
          0xea888c8888a888ce888c8888ce88888a888a888c8a88c888888a88cca88cc888,
          0x8ea88ca888caa888c888cc888ca8888e8888c888caa88cea88cca888a8888e88
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x4200440000,
          0x6200000000020004000440004000006000040004020006200442000000004000,
          0x0420002200020000420004200060000020042200400000020040200040000000,
          0x0042000020004200040000200046000000000600000200000000020040000002
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x4,
          0x0000040000400002000000000400040200402000400000000020000420000200,
          0x0000004000042000200002000002004000000000002000400000000002000020,
          0x0000000400000000020000000000000002000000040000000000000004200040
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x20004000040,
          0x0000000040000000004000000000000000200000000020000200040000460000,
          0x0000020004000000000000000000040000000000200002200000000000002000,
          0x0000004000000004200000000000000000000000000000000000000002004000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x2200020004420,
          0x0042004600002200422004000000200402000400040000062000020006200040,
          0x0002000460004000046000002000200040200400000020044200440000620042,
          0x0004220004000440004200006000040004220046200442000200006000042000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x200002000000000000000000020004000000000000000000000000000004,
          0x0000400000400000000020000000000000400000000004000020000200000200,
          0x0000000000040000000002000000004020040000000000000000000400000020
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x2000,
          0x0000002000000000000002000020000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000040000000004000000000000,
          0x0000000000000000000000400000200040000020000000040000400000000000
        ]⟩,
    ⟨8,
      freelyPackedNat%[
          0x200000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000004000000000000000000000000000,
          0x0000000000000000000000020000000000000000004000000000000000000000
        ]⟩,
    ⟨9,
      freelyPackedNat%[
          0x400000000000,
          0x0000000000000000000000000000000000000002000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x4000000000000000000000000000000000000000000000000002000000000000
        ]⟩,
    ⟨10,
      freelyPackedNat%[
          0x4000440000200,
          0x0020000000040000040000420002000060000020002200000004400000000420,
          0x0000200002000000000200400000400000000062000000002000000000000004,
          0x0000000042000002000000040200400000000000000000000420040000420000
        ]⟩,
    ⟨11,
      freelyPackedNat%[
          0x400000000000000000000,
          0x0000000000000000000040000000002000000000000000000400000000000000,
          0x0000000200000000000000000000000000002000000000000000000000000000
        ]⟩,
    ⟨12, 0x4000000000000000000000000000000000000000000000000002000000000000000⟩,
    ⟨13,
      freelyPackedNat%[
          0x400000000000000000000000000000000,
          0x0000000000000000002000000000000000000000000000000000000000000000
        ]⟩,
    ⟨15,
      freelyPackedNat%[
          0x2000000,
          0x0000000020004000000000200040000000000000000000000000000000000002,
          0x0004000000000200000000000004000000000000004000000000002004000000,
          0x0000400000000020000400000000020000400000000020004000000200000000
        ]⟩,
    ⟨20,
      freelyPackedNat%[
          0x4000000000000000000000000000,
          0x0040000000000400000000020000000000000000000400000000020000000000,
          0x2000000000000000000000000000002000000000000000000000000000000000
        ]⟩,
    ⟨25,
      freelyPackedNat%[
          0x4000000000200000000400000000000000000,
          0x0000000000000020000000040000000002000000000000000000000000000000,
          0x0000000000200000000000000000000000000000000000000000000000000004
        ]⟩,
    ⟨30,
      freelyPackedNat%[
          0x400000000000000000000000000000000000000004000000000200040000000,
          0x0000000000000000000000000000020004000000000200000000000000000000,
          0x0000000000000000000020000000000000000000000000000000000000000000
        ]⟩]
private def candidate27GroupedRadical519Rows (r : Fin 820) : Fin 1 × ℕ :=
  (0, ShiftMaskRow.select candidate27GroupedRadical519Masks r.val)
private def candidate27GroupedRadical519Tail :=
  periodicSquarefreeChoiceTail (P := 820) (by decide)
    (fun _ : Fin 1 ↦ candidate27GroupedRadical519Option0) candidate27GroupedRadical519Rows
    (by
      intro r hs
      have h2 : r.val % 4 ≠ 0 :=
        prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      have hr : candidate27RadicalWord820D410D4Required.testBit r.val = true :=
        by
        rw [candidate27RadicalWord820D410D4Guard r]
        simp only [decide_eq_true h2]
      have hg :=
        detSeventyFourRadicalShiftMasks (by decide)
          candidate27RadicalWord820D410D4Criterion 624 133 (by decide)
          candidate27RadicalWord820D410D4Values candidate27GroupedRadical519Masks
          (by decide +kernel) (by decide +kernel) (by decide +kernel) r hr
      simpa only [candidate27GroupedRadical519Rows, candidate27GroupedRadical519Option0,
        candidate27OrdinaryOption, DetSeventyFourLocalCriterion.radical, Bool.true_and,
        Nat.cast_one, mul_one, one_mul] using hg)

private def candidate27GroupedRadical519Quartic : SplitBinaryQuartic :=
  ⟨-1, -2, -1, -4, 5, -11, 29⟩
private def candidate27GroupedRadical519Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (1, 1), (2, 0), (0, 1), (3, 1), (3, 0), (-1, 1), (4, 1), (3, 2),
    (-2, 1), (4, 0), (5, 1), (1, 2), (5, 2)]

theorem candidate27GroupedRadical519_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 519).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 519) (B :=
        candidate27GroupedRadical519Quartic.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27GroupedRadical519Quartic candidate27GroupedRadical519Tail
      sharedBinaryWindowBasisR128Via512 15179 12 candidate27GroupedRadical519Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      (by decide +kernel) hc f he
  intro r
  exact
    ShiftMaskRow.selectedCost_le candidate27GroupedRadical519Masks
      (fun w ↦ (624 * w ^ 2 + 36) / 37) 15179 (by decide) (by decide +kernel) r.val

private def candidate27GroupedRadical337Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (3, 9, 27)
private def candidate27GroupedRadical337Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27GroupedRadical337Code) 820 :=
  candidate27OrdinaryOption candidate27RadicalWord820D410D4Criterion (by decide) 1781
    (by
      intro t w y hy
      apply candidate27_represents_of_prime_coset candidate27GroupedRadical337Code w y
      rw [show
          oneTwoFiveNeighborTwentySevenUpgradeDelta candidate27GroupedRadical337Code =
            1781
          by decide +kernel]
      exact hy)

private def candidate27GroupedRadical337Masks : List ShiftMaskRow :=
  [⟨1,
      freelyPackedNat%[
          0x2aa2222e622a6,
          0x222a66222a222aa222a62222e2222a222a6622ae622aa622262222e2222a6222,
          0x662226222aa6222a622ae22226622a6622a222222622a26222a222a22222e622,
          0x226222e6222a22226222ae222a2222ae2222262226222a2622a222222622aa62
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x804888c088808,
          0x88808888848880488808888c0888c0888488880088800888c8888c088880888c,
          0x8888c888804888c0888408888888848888488888c8880c888c08884c888c0888,
          0x88888808888488888888008884c88800888cc888888884888848888888884088
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x4000040000400000000000000000000000000000440000000000000400000,
          0x0000000004000000000000000000000000040004000000000040000000000000,
          0x0000040000000004000000000000004000000000400000400000000040000000
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x4000000000000004000040000000044000000000000000000040000000000000,
          0x0000004000000000000000000000000000000000000000000004000000000000,
          0x0000000000004000000000400000000000000000000000000004400000000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x4000400000400,
          0x0000000400004000000004400040000440000000000000400004000000000440,
          0x0044000040004000040000040004400040000040000400040000440004400000,
          0x0000400004000000000000044000040004400000000400004000000000400000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x4000000000,
          0x0000000000000000000000000400000000000000000000000000000000040000,
          0x0000000000000000000000000000000000004000000000000000000000000000,
          0x0400000000000000040000000004000040000000004000000000000000000400
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x40,
          0x0000000000000000004000000000000000000000000000000000000000000000,
          0x0000000000000000000000004000000000000000000040000000000000000000,
          0x0000000000400000000040000000000000000000000000000000000000000000
        ]⟩,
    ⟨8,
      freelyPackedNat%[
          0x400000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x4000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨9,
      freelyPackedNat%[
          0x400000000000000000000000000000000000000000000000000000,
          0x0000000000000000000004000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨10,
      freelyPackedNat%[
          0x40004000,
          0x0400000000000000400000000004000000000400004000000000000044000000,
          0x0000000000000000000000000000000004000400000000000000000000000000,
          0x0004000040000440000000000000400000000000000040000400004000000004
        ]⟩,
    ⟨11,
      freelyPackedNat%[
          0x400000000,
          0x0000000000000004000000000000000000000000000000000000000040000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨12,
      freelyPackedNat%[
          0x40000000000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨13, 0x400000000⟩,
    ⟨15,
      freelyPackedNat%[
          0x40000040000000000000000000000040000000000400000000000,
          0x0000000400000000004000400000000000000000000000004000000000000004,
          0x0000000000000000000000000000000000000000000000000000040000000000
        ]⟩,
    ⟨20,
      freelyPackedNat%[
          0x40000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000004000000000000000000000,
          0x0000000000000000000400000000000000000040000000000000000000000000
        ]⟩,
    ⟨25,
      freelyPackedNat%[
          0x4000000000000000000000000000000000000000040000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000040,
          0x0000000000000000000000000000000000000004000000000000000000000000
        ]⟩,
    ⟨30,
      freelyPackedNat%[
          0x4000000000000000000000000000,
          0x0000000000000400000000000000000000000000000000000000000000000000,
          0x0000000000000000004000000000000000000000000000000000000000040000
        ]⟩]
private def candidate27GroupedRadical337Rows (r : Fin 820) : Fin 1 × ℕ :=
  (0, ShiftMaskRow.select candidate27GroupedRadical337Masks r.val)
private def candidate27GroupedRadical337Tail :=
  periodicSquarefreeChoiceTail (P := 820) (by decide)
    (fun _ : Fin 1 ↦ candidate27GroupedRadical337Option0) candidate27GroupedRadical337Rows
    (by
      intro r hs
      have h2 : r.val % 4 ≠ 0 :=
        prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      have hr : candidate27RadicalWord820D410D4Required.testBit r.val = true :=
        by
        rw [candidate27RadicalWord820D410D4Guard r]
        simp only [decide_eq_true h2]
      have hg :=
        detSeventyFourRadicalShiftMasks (by decide)
          candidate27RadicalWord820D410D4Criterion 1781 133 (by decide)
          candidate27RadicalWord820D410D4Values candidate27GroupedRadical337Masks
          (by decide +kernel) (by decide +kernel) (by decide +kernel) r hr
      simpa only [candidate27GroupedRadical337Rows, candidate27GroupedRadical337Option0,
        candidate27OrdinaryOption, DetSeventyFourLocalCriterion.radical, Bool.true_and,
        Nat.cast_one, mul_one, one_mul] using hg)

private def candidate27GroupedRadical337Quartic : SplitBinaryQuartic :=
  ⟨-1, -7, -1, -6, 5, 3, 29⟩
private def candidate27GroupedRadical337Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (0, 1), (1, 1), (-1, 1), (2, 0), (2, 1), (-2, 1), (3, 0), (3, 1),
    (0, 2), (1, 2), (-1, 2), (-3, 1), (2, 2), (4, 0), (3, 2), (-3, 2), (4, 2), (1, 3),
    (5, 0), (-1, 3)]

theorem candidate27GroupedRadical337_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 337).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 337) (B :=
        candidate27GroupedRadical337Quartic.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27GroupedRadical337Quartic candidate27GroupedRadical337Tail
      sharedBinaryWindowBasisR256Via512 43322 14 candidate27GroupedRadical337Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      (by decide +kernel) hc f he
  intro r
  exact
    ShiftMaskRow.selectedCost_le candidate27GroupedRadical337Masks
      (fun w ↦ (1781 * w ^ 2 + 36) / 37) 43322 (by decide) (by decide +kernel) r.val

end Freely290
