/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27OrdinaryCriterion004
public import LeanPool.Freely290.Candidate27RadicalWord1092D546D4
public import LeanPool.Freely290.Candidate27UpgradeTargets
public import LeanPool.Freely290.CompactSquarefreeRows
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.DetSeventyFourRadicalShiftMasks
public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion546
public import LeanPool.Freely290.SharedBinaryWindowBasisR1024
public import LeanPool.Freely290.SharedBinaryWindowBasisR512
public import LeanPool.Freely290.ShiftMaskWindowBound
public import LeanPool.Freely290.SplitPrimeBinaryWindow

/-! # Candidate 27 grouped radical masks 031

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

private def candidate27GroupedRadical691Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (5, 12, 27)
private def candidate27GroupedRadical691Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27GroupedRadical691Code)
      1092 :=
  candidate27OrdinaryOption candidate27RadicalWord1092D546D4Criterion (by decide) 800
    (by
      intro t w y hy
      exact
        candidate27_represents_of_even_adjugate_coset candidate27GroupedRadical691Code
          (d := 800) (by decide +kernel) (by decide +kernel) w y hy)

private def candidate27GroupedRadical691Masks : List ShiftMaskRow :=
  [⟨1,
      freelyPackedNat%[
          0xe8ca888accea8a8c8,
          0xc88ac8ea8e88aca8c88e8ac88a8888ccaa8e8ca888eccaaae88aca8cc8caae8c,
          0x8ca8acc8a8a8ca888acce88a88ac88c8ccaac88aca8c8caaa888ac88ac8aa8e8,
          0x8aca8e8ccaac8888a8ccccaaa8c8c88ecca8aa88ac88e8ce8ac8c8c88a8cca8c,
          0x88ac88ec8e8aa88ac88cc8eaae8c88a8e8caaac888888ec8e8ae88aca8eccc8a
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x2042000200400200,
          0x2400000420400242040020200024002000206002420204400400002004040020,
          0x4040020400020024002006004040400200400400240060040220024000404206,
          0x0400206000024000000200400600242020440060420002006002040400200420,
          0x6002420000600400200004000060420006040026002420040400604042020000
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x4000224000020400,
          0x0224040000244000204000024440020004000044200000000004200000200000,
          0x0200400242040442240000200400222000000244002200000040400240000000,
          0x0000000024002406022002000000020000000000002200000004002024002000,
          0x0440000040000244020200040000040000004000004000000000040200000200
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x200000000040020,
          0x0000000000000000020004002002000000400200000000040020040000004002,
          0x0000000004400000000000040200000000000020000000004006000002000000,
          0x2004000000400220400000044002000000000400000000000000200200000040,
          0x0000000200040020000020000002204000000400420000000040000000000004
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x4000000000000,
          0x0000000040020000000000000000000000000000000000000040000200000000,
          0x0000000000002000000000000000000000040000000000000000002000000000,
          0x0000000000000040000000000004000000004002000000000000000000000000,
          0x0000000000000000002000004000000200000000200000000000000000000000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x400000000006,
          0x0000200000000000000040000000200000000000000000000200000020000000,
          0x0002000000000000000000402000000000000000000000400000000000040400,
          0x0000000000000000000000000020000000000000004000000420000000000002,
          0x0200000000004000040000000000000000000000040000200000020000000040
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x40040000000000000000000000000000000,
          0x0000000000000000000000000000000002002000000000000400000000000000,
          0x0000000000000000000000000000000000000000000000000000020000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨8,
      freelyPackedNat%[
          0x4000000000000000000000000000000000000004000000000000000000000000,
          0x0000200000000000000000000000000000000000000200000000000000000000
        ]⟩,
    ⟨9,
      freelyPackedNat%[
          0x4000,
          0x0000000000000000000000000000000000000000000000000000000000000040,
          0x2000000000000000000000000000000000000000000000000000000000000000,
          0x0020000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨11,
      freelyPackedNat%[
          0x400000000000000000000000000000000,
          0x0000000000000000000000000000000000020000000004000000000000400000,
          0x0000000000000000000000000000000000000000000000000200000000000020
        ]⟩,
    ⟨13,
      freelyPackedNat%[
          0x20000000000002000040000400000000000000000000000004000000000,
          0x0000000000000000000000000002040020000000000000000000000000200000,
          0x0000400000000000040000000000000002000000000000000000000040000000,
          0x0000000020000000004002000000000400000000000000000000000000002000
        ]⟩,
    ⟨26,
      freelyPackedNat%[
          0x40000000000,
          0x0000000000000004000000000000000000000000000000000000000002000000,
          0x0000000000000000000200000000000000000000004000000000000000000000,
          0x0000000000000000000000000000000000000000000400200000000000000000,
          0x0000000000000000000000000000000000000000000000020000000000000000
        ]⟩,
    ⟨39,
      freelyPackedNat%[
          0x200000000000020000000000000000000,
          0x0000000000000000400000000000000000000000000000000000000400000000,
          0x0000000000000000000020000000004000000000000000000000000000020000,
          0x0000000000000000000000000000000000200000000040000000000004000000
        ]⟩,
    ⟨52,
      freelyPackedNat%[
          0x4000000000000000000000000000000000000000000000000000000000000,
          0x0000000200000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨78,
      freelyPackedNat%[
          0x40000000000000000000000000000000000000040000000000000000000000,
          0x0000002000000000000000000000000000000000000002000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨117,
      freelyPackedNat%[
          0x20000000,
          3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000040000000000000000000000000000000000000000000000000000000000
        ]⟩]
private def candidate27GroupedRadical691Rows (r : Fin 1092) : Fin 1 × ℕ :=
  (0, ShiftMaskRow.select candidate27GroupedRadical691Masks r.val)
private def candidate27GroupedRadical691Tail :=
  periodicSquarefreeChoiceTail (P := 1092) (by decide)
    (fun _ : Fin 1 ↦ candidate27GroupedRadical691Option0) candidate27GroupedRadical691Rows
    (by
      intro r hs
      have h2 : r.val % 4 ≠ 0 :=
        prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      have hr : candidate27RadicalWord1092D546D4Required.testBit r.val = true :=
        by
        rw [candidate27RadicalWord1092D546D4Guard r]
        simp only [decide_eq_true h2, Bool.and_self]
      have hg :=
        detSeventyFourRadicalShiftMasks (by decide)
          candidate27RadicalWord1092D546D4Criterion 800 1033 (by decide)
          candidate27RadicalWord1092D546D4Values candidate27GroupedRadical691Masks
          (by decide +kernel) (by decide +kernel) (by decide +kernel) r hr
      simpa only [candidate27GroupedRadical691Rows, candidate27GroupedRadical691Option0,
        candidate27OrdinaryOption, DetSeventyFourLocalCriterion.radical, Bool.true_and,
        Nat.cast_one, mul_one, one_mul] using hg)

private def candidate27GroupedRadical691Quartic : SplitBinaryQuartic :=
  ⟨-1, -5, -1, -3, 5, 3, 29⟩
private def candidate27GroupedRadical691Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (-1, 1), (2, 1), (-2, 1), (3, 0), (3, 1),
    (-3, 1), (4, 0), (0, 2), (1, 2), (-1, 2), (4, 1), (-4, 1), (2, 2), (-2, 2), (5, 0),
    (3, 2), (-3, 2), (5, 1), (6, 1), (-6, 1), (0, 3), (-1, 3), (5, 2), (-2, 3), (3, 3),
    (-6, 2)]

theorem candidate27GroupedRadical691_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 691).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 691) (B :=
        candidate27GroupedRadical691Quartic.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27GroupedRadical691Quartic candidate27GroupedRadical691Tail
      sharedBinaryWindowBasisR1024 295979 17 candidate27GroupedRadical691Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      (by decide +kernel) hc f he
  intro r
  exact
    ShiftMaskRow.selectedCost_le candidate27GroupedRadical691Masks
      (fun w ↦ (800 * w ^ 2 + 36) / 37) 295979 (by decide) (by decide +kernel) r.val

private def candidate27GroupedRadical794Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (8, 13, 18)
private def candidate27GroupedRadical794Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27GroupedRadical794Code)
      1092 :=
  candidate27OrdinaryOption candidate27RadicalWord1092D546D4Criterion (by decide) 905
    (by
      intro t w y hy
      exact
        candidate27_represents_of_even_adjugate_coset candidate27GroupedRadical794Code
          (d := 905) (by decide +kernel) (by decide +kernel) w y hy)

private def candidate27GroupedRadical794Masks : List ShiftMaskRow :=
  [⟨1,
      freelyPackedNat%[
          0x6262a62226aae2262,
          0x26a22a2aa66a226a62a2a6662226a226a2662e226a62e2aa66a222262aaaa666,
          0x2a2a22eaa6266226a22e2ae26a2a2a2262aa62a226a22ea2e266226a22aa2e66,
          0xe2a2262e2a666a222222ea2e26e226a62eaaa26e2a62226aae6262a2a226a2e6,
          0x2e226a62a22e26a2262222aa662e2a6222eaa666e226a62aa2a66e2a2a626aa2
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x888c4888880008888,
          0xc808c0c048808c808c080888cc880888088880c8808c0c008848c888c0000888,
          0xc0c08c0008888cc808c0c00880c4c0888c04880c8808c008088888808c008088,
          0x0c4888c0c08884cc888c0080880c8808c0404880c488888400888c4c08880808,
          0x808c808c08808848c88888008880c0888c00088808c808c0080880c4c088840c
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x4404004000,
          0x0004040000040000004400000040004040000004000000000000000004000000,
          0x0000400000400000040000040400000400000040000000400000040040440000,
          0x0000000000000000000000004000400000000400000044000000000004400000,
          0x0000000044004000000004400000040040040000000000004000000000000000
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x4000000000000400,
          0x0000000400004000000000000000000004000000000000400000000000000000,
          0x0000000000000000000004000000004000400000000000000000400000004000,
          0x0000000004000000000000400000000000040000000000000004000000000400,
          0x4040000000400004000400040000000000004000000000000400000000000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x400000,
          0x0000000000000000000000000000040000000000000000000000000000440000,
          0x0000000400000000000000000000000000000000000000040400000000000000,
          0x0000000000000000000000000000000000000000000000004000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x4,
          0x0000000000000000000040000000000000004000000000000004000000000000,
          0x0000000040000000000000000000000000000000000000000000000000000000,
          0x0004000000000000400004000000000000000000000000000000000000004000,
          0x0000000000000000000040000000000000000000040000000000000000040040
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x40000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000040000000000000000000040000000000000000
        ]⟩,
    ⟨8,
      freelyPackedNat%[
          0x400000000000000000000,
          0x0000000000000000004000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨9,
      freelyPackedNat%[
          0x400400000000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨11,
      freelyPackedNat%[
          0x40000000000004000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000040000000000000
        ]⟩,
    ⟨13,
      freelyPackedNat%[
          0x400000000000000000000000004000000000,
          0x0400000000000000000000000000040000000000000000000000000000000000,
          0x0000400000000000040000000000000000000000000000000000000040000000,
          0x0000000000000000004000000000000400000000000000000000000000000000
        ]⟩,
    ⟨26,
      freelyPackedNat%[
          0x40000000000,
          0x0000000000000004000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000004000000000000000000000,
          0x0000000000000000000000000000000000000000000400000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨39,
      freelyPackedNat%[
          0x400000000000000000000000000000000000000400000000,
          0x0000000000000000000000000000004000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000040000000000004000000
        ]⟩,
    ⟨52,
      freelyPackedNat%[
          0x4000000000000000000000000000000000000000000000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨78,
      freelyPackedNat%[
          0x40000000000000000000000000000000000000040000000000000000000000,
          3 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨117, 0x40000000000000000000000000000000000000000000000000000000000⟩]
private def candidate27GroupedRadical794Rows (r : Fin 1092) : Fin 1 × ℕ :=
  (0, ShiftMaskRow.select candidate27GroupedRadical794Masks r.val)
private def candidate27GroupedRadical794Tail :=
  periodicSquarefreeChoiceTail (P := 1092) (by decide)
    (fun _ : Fin 1 ↦ candidate27GroupedRadical794Option0) candidate27GroupedRadical794Rows
    (by
      intro r hs
      have h2 : r.val % 4 ≠ 0 :=
        prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      have hr : candidate27RadicalWord1092D546D4Required.testBit r.val = true :=
        by
        rw [candidate27RadicalWord1092D546D4Guard r]
        simp only [decide_eq_true h2, Bool.and_self]
      have hg :=
        detSeventyFourRadicalShiftMasks (by decide)
          candidate27RadicalWord1092D546D4Criterion 905 1033 (by decide)
          candidate27RadicalWord1092D546D4Values candidate27GroupedRadical794Masks
          (by decide +kernel) (by decide +kernel) (by decide +kernel) r hr
      simpa only [candidate27GroupedRadical794Rows, candidate27GroupedRadical794Option0,
        candidate27OrdinaryOption, DetSeventyFourLocalCriterion.radical, Bool.true_and,
        Nat.cast_one, mul_one, one_mul] using hg)

private def candidate27GroupedRadical794Quartic : SplitBinaryQuartic :=
  ⟨-1, -2, -1, -2, 5, -6, 29⟩
private def candidate27GroupedRadical794Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (2, 0), (1, 1), (0, 1), (2, 1), (-1, 1), (3, 0), (3, 1), (-2, 1),
    (4, 1), (4, 0), (-3, 1), (2, 2), (1, 2), (5, 1), (3, 2), (0, 2), (5, 0), (4, 2),
    (-1, 2), (-4, 1), (6, 1), (5, 2), (6, 0), (-5, 1), (-3, 2), (7, 1), (1, 3), (-4, 2)]

theorem candidate27GroupedRadical794_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 794).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 794) (B :=
        candidate27GroupedRadical794Quartic.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27GroupedRadical794Quartic candidate27GroupedRadical794Tail
      sharedBinaryWindowBasisR1024 334826 17 candidate27GroupedRadical794Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      (by decide +kernel) hc f he
  intro r
  exact
    ShiftMaskRow.selectedCost_le candidate27GroupedRadical794Masks
      (fun w ↦ (905 * w ^ 2 + 36) / 37) 334826 (by decide) (by decide +kernel) r.val

private def candidate27GroupedRadical676Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (5, 12, 30)
private def candidate27GroupedRadical676Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27GroupedRadical676Code)
      1092 :=
  candidate27OrdinaryOption candidate27RadicalWord1092D546D4Criterion (by decide) 785
    (by
      intro t w y hy
      exact
        candidate27_represents_of_even_adjugate_coset candidate27GroupedRadical676Code
          (d := 785) (by decide +kernel) (by decide +kernel) w y hy)

private def candidate27GroupedRadical676Masks : List ShiftMaskRow :=
  [⟨1,
      freelyPackedNat%[
          0x6226a22aa2e66e2a2,
          0x262e2a666a222222ea2e26e226a62eaaa26e2a62226aae6262a2a226a2e62e22,
          0x6a62a22e26a2262222aa662e2a6222eaa666e226a62aa2a66e2a2a626aa26262,
          0xa62226aae226226a22a2aa66a226a62a2a6662226a226a2662e226a62e2aa66a,
          0x222262aaaa6662a2a22eaa6266226a22e2ae26a2a2a2262aa62a226a22ea2e26
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x888808844c0880848,
          0xc880c48880888c8800c08808c84880044880808c88840088880848884808808c,
          0x808848c0884888888c408880808c8804488808c808804c4880848488840c8888,
          0x08c8880008888880880c408848c80884c4888c88848884888808c84880c40880,
          0x8c88880444888808488004888888848808408808084888c0088488848800c088
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x400400000000004,
          0x0000000000004040000000000000004000000400000000040004000000004000,
          0x0400040000004044000000400400000000000000400000000000000000000400,
          0x4004000000400400400004000000400000000004004000000400000000004000,
          0x0044000000000004040040000004004004000000040000004000040000040000
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x400000000040040000000004000000400040000400000000000040,
          0x0000000040040000000400004000000000000000000000000040000000000004,
          0x0000000400004000000000000400000000000040000000400000000000000000,
          0x0000000000000400000000000000000000000004000400000000400000000040
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x4000000000000400,
          0x0000000000040000000000000000000000000000000000000000040000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000004000000000000,
          0x4000000000000000000000000000000000000000400000000040000000000000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x4000000000000,
          0x0000000000000000000000000000000000004000000000000040000004000000,
          0x0000000000000000000000000000000000000400000000000000000000400000,
          0x0000000000000004004000000000000000000000000000000000000000000000,
          0x0000004000000040000000000040000000004000000000040000000000000000
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x400000000400000000000,
          0x0000000004000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨8,
      freelyPackedNat%[
          0x400000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000040000000
        ]⟩,
    ⟨9,
      freelyPackedNat%[
          0x40000000000000000000000000000000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000040000000000000000000000000000000000000000
        ]⟩,
    ⟨11,
      freelyPackedNat%[
          0x4000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000004,
          0x0000000000000000000000000000000000000040000000000000000000000000
        ]⟩,
    ⟨13,
      freelyPackedNat%[
          0x40000000000,
          0x0000000000000004000000000000400000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000004000000000000000000000,
          0x0000404000000000000000000000000000000000000400000000000000000000,
          0x0000000000000000004000000000000400000000000000000000000000000000
        ]⟩,
    ⟨26,
      freelyPackedNat%[
          0x4000000000,
          0x0004000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000040000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000004000000
        ]⟩,
    ⟨39,
      freelyPackedNat%[
          0x40000000000000000000000000000000000000040000000000000000000000,
          0x0000000000000000000000000000040000000000000000000000000400000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000040000000000000000000
        ]⟩,
    ⟨52, 0x400000000000000000000000000000000000000000000000000000000000000000000000⟩,
    ⟨78,
      freelyPackedNat%[
          0x400000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000040000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨117,
      freelyPackedNat%[
          0x4000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩]
private def candidate27GroupedRadical676Rows (r : Fin 1092) : Fin 1 × ℕ :=
  (0, ShiftMaskRow.select candidate27GroupedRadical676Masks r.val)
private def candidate27GroupedRadical676Tail :=
  periodicSquarefreeChoiceTail (P := 1092) (by decide)
    (fun _ : Fin 1 ↦ candidate27GroupedRadical676Option0) candidate27GroupedRadical676Rows
    (by
      intro r hs
      have h2 : r.val % 4 ≠ 0 :=
        prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      have hr : candidate27RadicalWord1092D546D4Required.testBit r.val = true :=
        by
        rw [candidate27RadicalWord1092D546D4Guard r]
        simp only [decide_eq_true h2, Bool.and_self]
      have hg :=
        detSeventyFourRadicalShiftMasks (by decide)
          candidate27RadicalWord1092D546D4Criterion 785 1033 (by decide)
          candidate27RadicalWord1092D546D4Values candidate27GroupedRadical676Masks
          (by decide +kernel) (by decide +kernel) (by decide +kernel) r hr
      simpa only [candidate27GroupedRadical676Rows, candidate27GroupedRadical676Option0,
        candidate27OrdinaryOption, DetSeventyFourLocalCriterion.radical, Bool.true_and,
        Nat.cast_one, mul_one, one_mul] using hg)

private def candidate27GroupedRadical676Quartic : SplitBinaryQuartic :=
  ⟨-1, -5, -1, -3, 5, 6, 29⟩
private def candidate27GroupedRadical676Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (2, 0), (0, 1), (-1, 1), (1, 1), (-2, 1), (3, 0), (2, 1), (-3, 1),
    (3, 1), (4, 0), (-4, 1), (-1, 2), (0, 2), (-2, 2), (1, 2), (4, 1), (-3, 2), (2, 2),
    (5, 0), (-5, 1), (3, 2), (5, 1), (-5, 2), (-1, 3), (7, 0)]

theorem candidate27GroupedRadical676_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 676).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 676) (B :=
        candidate27GroupedRadical676Quartic.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27GroupedRadical676Quartic candidate27GroupedRadical676Tail
      sharedBinaryWindowBasisR1024 290429 17 candidate27GroupedRadical676Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      (by decide +kernel) hc f he
  intro r
  exact
    ShiftMaskRow.selectedCost_le candidate27GroupedRadical676Masks
      (fun w ↦ (785 * w ^ 2 + 36) / 37) 290429 (by decide) (by decide +kernel) r.val

private def candidate27GroupedRadical589Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (5, 12, 20)
private def candidate27GroupedRadical589Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27GroupedRadical589Code)
      1092 :=
  candidate27OrdinaryOption candidate27RadicalWord1092D546D4Criterion (by decide) 695
    (by
      intro t w y hy
      exact
        candidate27_represents_of_even_adjugate_coset candidate27GroupedRadical589Code
          (d := 695) (by decide +kernel) (by decide +kernel) w y hy)

private def candidate27GroupedRadical589Masks : List ShiftMaskRow :=
  [⟨1,
      freelyPackedNat%[
          0xccecceceeccececec,
          0xccceeccecccecceececcccccecceececcececcccececccecccccceececceccce,
          0xcceeeeccececcccceeeccccececccececcecccecceccecceccccccceecccecec,
          0xccceeecccecccecceececcecececcceeccccceccccceeeccccccecceceeccecc,
          0xceccececcccccceccceccccecccecceceeccecccccceeeeccccececceeeccccc
        ]⟩,
    ⟨2,
      freelyPackedNat%[
          0x2002000000000200,
          0x2200002020000200000200000020020020002002020002020000000200002020,
          0x0000000200020020000020000000200002020000202000200020022000020202,
          0x0000000000200000002000000200200000200020020000000002000000002000,
          0x2002020002000000220200002020020200000002002000002020200000000200
        ]⟩,
    ⟨3,
      freelyPackedNat%[
          0x20000020000,
          0x0020000002200000000020220000000000000000000200000000200000000200,
          0x0200000002000000000002200000000000002200000000000200000002000000,
          0x0000002000002002000000000000000000022000000000002220002020000022,
          0x0000000200020200000020000000000000000220000000000200000200020022
        ]⟩,
    ⟨4,
      freelyPackedNat%[
          0x2000000000000000000000000220000000002022000000200000,
          0x0000000000000000000000000020000000000002000000000002000000000000,
          0x2200000020000020000002000002000000000000200000000000000000000000,
          0x0020000000002002000000000000200000020000020000000000002000000000
        ]⟩,
    ⟨5,
      freelyPackedNat%[
          0x2,
          0x0000000000000000000002000000000000200000000000000000000000000000,
          0x2000000000000000000000000000000000000000000000000000200000000000,
          0x0000000000020000000000000000000000000000000000000000020000000000,
          0x0000000000200000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨6,
      freelyPackedNat%[
          0x20000002000000,
          0x0000000000000000000000000200000000000000000000000000000000000000,
          0x0000000000000200000000000002000000000000000000002000000000000000,
          0x0020000000000000000000020000020000000002002000020000000000000000,
          0x0000000000000000000000200000000000000000000000000000000000000000
        ]⟩,
    ⟨7,
      freelyPackedNat%[
          0x2002000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000020000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨8,
      freelyPackedNat%[
          0x20000000000000000,
          3 × 0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000200000000000000000000000000000000000000
        ]⟩,
    ⟨9,
      freelyPackedNat%[
          0x2000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000200000000000000000000000
        ]⟩,
    ⟨11,
      freelyPackedNat%[
          0x200000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000002000000000000200000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨13,
      freelyPackedNat%[
          0x20000000000002000000000000000000000000000000200000000000000,
          0x0000000000000000000000000000000020000000000000000000000000200000,
          0x0000000000000000000000000000000002000000000000000000000000000000,
          0x0000000020000000000002000000000000000000000000000000000000002000
        ]⟩,
    ⟨26,
      freelyPackedNat%[
          0x2000000,
          0x0000000000000000000200000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000200000000000000000,
          0x0000000000000000000000000000000000000000000000020000000000000000
        ]⟩,
    ⟨39,
      freelyPackedNat%[
          0x200000000000020000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000020000000000000000000000000000000000000020000,
          0x0000000000000000000000000000000000200000000000000000000000000000
        ]⟩,
    ⟨52,
      freelyPackedNat%[
          0x200000000000000000000000000000000000000000000000000000000,
          0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨78,
      freelyPackedNat%[
          0x2000000000000000000000000000000000000002000000000000000000,
          2 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩,
    ⟨117,
      freelyPackedNat%[
          0x20000000,
          4 × 0x0000000000000000000000000000000000000000000000000000000000000000
        ]⟩]
private def candidate27GroupedRadical589Rows (r : Fin 1092) : Fin 1 × ℕ :=
  (0, ShiftMaskRow.select candidate27GroupedRadical589Masks r.val)
private def candidate27GroupedRadical589Tail :=
  periodicSquarefreeChoiceTail (P := 1092) (by decide)
    (fun _ : Fin 1 ↦ candidate27GroupedRadical589Option0) candidate27GroupedRadical589Rows
    (by
      intro r hs
      have h2 : r.val % 4 ≠ 0 :=
        prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      have hr : candidate27RadicalWord1092D546D4Required.testBit r.val = true :=
        by
        rw [candidate27RadicalWord1092D546D4Guard r]
        simp only [decide_eq_true h2, Bool.and_self]
      have hg :=
        detSeventyFourRadicalShiftMasks (by decide)
          candidate27RadicalWord1092D546D4Criterion 695 1033 (by decide)
          candidate27RadicalWord1092D546D4Values candidate27GroupedRadical589Masks
          (by decide +kernel) (by decide +kernel) (by decide +kernel) r hr
      simpa only [candidate27GroupedRadical589Rows, candidate27GroupedRadical589Option0,
        candidate27OrdinaryOption, DetSeventyFourLocalCriterion.radical, Bool.true_and,
        Nat.cast_one, mul_one, one_mul] using hg)

private def candidate27GroupedRadical589Quartic : SplitBinaryQuartic :=
  ⟨-1, -5, -1, -3, 5, -4, 29⟩
private def candidate27GroupedRadical589Pairs : List (ℤ × ℤ) :=
  [(0, 0), (1, 0), (1, 1), (2, 0), (0, 1), (2, 1), (-1, 1), (3, 1), (3, 0), (-2, 1),
    (4, 1), (4, 0), (2, 2), (1, 2), (-3, 1), (3, 2), (0, 2), (5, 1), (4, 2), (-1, 2),
    (5, 0), (-4, 1), (5, 2), (-2, 2), (6, 1), (6, 2), (2, 3), (-5, 1), (7, 2)]

theorem candidate27GroupedRadical589_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 589).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 589) (B :=
        candidate27GroupedRadical589Quartic.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27GroupedRadical589Quartic candidate27GroupedRadical589Tail
      sharedBinaryWindowBasisR512 257132 16 candidate27GroupedRadical589Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      (by decide +kernel) hc f he
  intro r
  exact
    ShiftMaskRow.selectedCost_le candidate27GroupedRadical589Masks
      (fun w ↦ (695 * w ^ 2 + 36) / 37) 257132 (by decide) (by decide +kernel) r.val

end Freely290
