/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27BinaryInitialR128From540
public import LeanPool.Freely290.Candidate27BinaryInitialR512From495
public import LeanPool.Freely290.Candidate27OrdinaryCriterion004
public import LeanPool.Freely290.Candidate27UpgradeTargets
public import LeanPool.Freely290.CompactSquarefreeRows
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion130

/-! # Candidate 27 short binary from 523

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

private def candidate27ShortBinary523Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (5, 12, 18)
private def candidate27ShortBinary523Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary523Code) 260 :=
  (packedCandidate27OrdinaryCriterion130.union candidate27OrdinaryCriterion004 (P := 260)
        (by decide) (by decide)).naturalPair
    128 17 ![![1, 0, 0, 3], ![0, 1, 0, 1], ![0, 0, 1, 1], ![0, 0, 0, 1]]
    (by decide +kernel)

private def candidate27ShortBinary523RowCodePacked : Array ℕ :=
  #[freelyPackedNat%[0x20830830000026b408300000208508,
      0x200000100208300000120600100000208208300000238c001000002001082000],
    freelyPackedNat%[0x208408200000200700100000208e08,
      0x200000200108300000238800100000228608300000218700100000130b001000],
    freelyPackedNat%[0x130b00100000208308300000110300,
      0x1000002205082000002041083000001086001000002002083000001107083000],
    freelyPackedNat%[0x110700100000200408300000110500,
      0x1000001084082000002001083000002188082000002001082000002005001000],
    freelyPackedNat%[0x200308300000108b08200000200408,
      0x300000210300100000208608200000100200100000208408300000269a083000],
    freelyPackedNat%[0x200208300000218808200000204108,
      0x3000001105001000001209083000002104083000001103082000002001082000],
    freelyPackedNat%[0x220508300000110a08300000208400,
      0x1000002001083000001108082000002004083000001185001000002084001000],
    freelyPackedNat%[0x220600100000210308300000218700,
      0x1000002006083000002185083000002d27083000002082083000001103083000],
    68753567744]
private def candidate27ShortBinary523RowCode (r : Fin 260) : ℕ :=
  ((candidate27ShortBinary523RowCodePacked.getD (r.val / 32) 0) >>> (12 * (r.val % 32))) %
    4096

private def candidate27ShortBinary523Options :
    Fin 1 →
      PeriodicSquarefreeOption
        (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary523Code) 260 :=
  fun _ ↦ candidate27ShortBinary523Option0
private def candidate27ShortBinary523Rows (r : Fin 260) : Fin 1 × ℕ :=
  (0, candidate27ShortBinary523RowCode r)
private def candidate27ShortBinary523T (r : Fin 260) : Bool :=
  decide (r.val % (2 ^ 2) = 0) ||
    (candidate27ShortBinary523Options (candidate27ShortBinary523Rows r).1).good
      (candidate27ShortBinary523Rows r).2 (r.val : ℤ)
private theorem candidate27ShortBinary523TailValid :
    ∀ r : Fin 260, candidate27ShortBinary523T r = true :=
  forall_fin_of_balanced_check (depth := 9) (by decide) _ (by decide +kernel)

private def candidate27ShortBinary523Tail :=
  periodicSquarefreeChoiceTail (P := 260) (by decide) candidate27ShortBinary523Options
    candidate27ShortBinary523Rows
    (by
      intro r hs
      have h2 := prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      simpa only [candidate27ShortBinary523T, decide_eq_false h2, Bool.false_or] using
        candidate27ShortBinary523TailValid r)

theorem candidate27ShortBinary523_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 523).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 523) (B :=
        candidate27BinaryInitial523C.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27BinaryInitial523C candidate27ShortBinary523Tail
      sharedBinaryWindowBasisR512 71825 15 candidate27BinaryInitial523Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      candidate27BinaryInitial523Checked hc f he
  change
    ∀ r : Fin 260,
      (candidate27ShortBinary523Options (candidate27ShortBinary523Rows r).1).cost
          (candidate27ShortBinary523Rows r).2 ≤
        71825
  decide +kernel

private def candidate27ShortBinary597Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (7, 10, 36)
private def candidate27ShortBinary597Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary597Code) 260 :=
  (packedCandidate27OrdinaryCriterion130.union candidate27OrdinaryCriterion004 (P := 260)
        (by decide) (by decide)).naturalPair
    32 19 ![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, -1], ![0, 0, 0, 1]]
    (by decide +kernel)

private def candidate27ShortBinary597RowCodePacked : Array ℕ :=
  #[freelyPackedNat%[0x88c880,
      0x00088972000088c46000080454000088c04000088c8600008880a00008044c00],
    freelyPackedNat%[0x88c860,
      0x00080408000088d4e0000804c8000088c1e000088d8e000088c02000088c0600],
    freelyPackedNat%[0x888060,
      0x00088c44000088c14000088c88000080448000088806000080444000088d5400],
    freelyPackedNat%[0x888140,
      0x00080444000088c02000088c86000080490000088d680000804c800008040200],
    freelyPackedNat%[0x8044a0,
      0x000888ce00008048c00008880a000088c4800008040800008888e000088c4800],
    freelyPackedNat%[0x804c80,
      0x00088be8000080448000088802000088886000088c44000088d5400008048800],
    freelyPackedNat%[0x88c440,
      0x00088d5400008880400008044c000088ea800008044400008880a000088c0400],
    freelyPackedNat%[0x88c040,
      0x00088ccc000088c320000804c800008890c000088950000088c46000088a9e00],
    134548480]
private def candidate27ShortBinary597RowCode (r : Fin 260) : ℕ :=
  ((candidate27ShortBinary597RowCodePacked.getD (r.val / 32) 0) >>> (9 * (r.val % 32))) %
    512

private def candidate27ShortBinary597Options :
    Fin 1 →
      PeriodicSquarefreeOption
        (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary597Code) 260 :=
  fun _ ↦ candidate27ShortBinary597Option0
private def candidate27ShortBinary597Rows (r : Fin 260) : Fin 1 × ℕ :=
  (0, candidate27ShortBinary597RowCode r)
private def candidate27ShortBinary597T (r : Fin 260) : Bool :=
  decide (r.val % (2 ^ 2) = 0) ||
    (candidate27ShortBinary597Options (candidate27ShortBinary597Rows r).1).good
      (candidate27ShortBinary597Rows r).2 (r.val : ℤ)
private theorem candidate27ShortBinary597TailValid :
    ∀ r : Fin 260, candidate27ShortBinary597T r = true :=
  forall_fin_of_balanced_check (depth := 9) (by decide) _ (by decide +kernel)

private def candidate27ShortBinary597Tail :=
  periodicSquarefreeChoiceTail (P := 260) (by decide) candidate27ShortBinary597Options
    candidate27ShortBinary597Rows
    (by
      intro r hs
      have h2 := prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      simpa only [candidate27ShortBinary597T, decide_eq_false h2, Bool.false_or] using
        candidate27ShortBinary597TailValid r)

theorem candidate27ShortBinary597_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 597).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 597) (B :=
        candidate27BinaryInitial597C.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27BinaryInitial597C candidate27ShortBinary597Tail
      sharedBinaryWindowBasisR128Via512 11875 12 candidate27BinaryInitial597Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      candidate27BinaryInitial597Checked hc f he
  change
    ∀ r : Fin 260,
      (candidate27ShortBinary597Options (candidate27ShortBinary597Rows r).1).cost
          (candidate27ShortBinary597Rows r).2 ≤
        11875
  decide +kernel

end Freely290
