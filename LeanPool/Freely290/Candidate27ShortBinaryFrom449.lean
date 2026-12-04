/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27BinaryInitialR128From400
public import LeanPool.Freely290.Candidate27OrdinaryCriterion004
public import LeanPool.Freely290.Candidate27UpgradeTargets
public import LeanPool.Freely290.CompactSquarefreeRows
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion182

/-! # Candidate 27 short binary from 449

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

private def candidate27ShortBinary449Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (5, 10, 37)
private def candidate27ShortBinary449Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary449Code) 364 :=
  (packedCandidate27OrdinaryCriterion182.union candidate27OrdinaryCriterion004 (P := 364)
        (by decide) (by decide)).naturalPair
    32 15 ![![1, 0, 0, 2], ![0, 1, 0, 1], ![0, 0, 1, -1], ![0, 0, 0, 1]]
    (by decide +kernel)

private def candidate27ShortBinary449RowCodePacked : Array ℕ :=
  #[freelyPackedNat%[0x4231a800004233,
      0x50000042309000004232a4000042209800004222b0000040101c000042222c00],
    freelyPackedNat%[0x4233b800004229,
      0x7c000040133c00004230880000423008000042201800004234c0000040100c00],
    freelyPackedNat%[0x42214c00004230,
      0x0c00004231a8000042343c0000423190000042302400004230a0000042211400],
    freelyPackedNat%[0x42300400004012,
      0xa400004231900000422964000040132000004231100000423130000042302000],
    freelyPackedNat%[0x42311c00004230,
      0xb80000401114000042301c000042319000004010b4000042310c00004233a400],
    freelyPackedNat%[0x42308c00004231,
      0x14000042231c00004234b0000040123800004221900000423098000042329800],
    freelyPackedNat%[0x42309800004230,
      0x940000423014000042231c0000401130000040102c00004225e000004236d800],
    freelyPackedNat%[0x4235c800004233,
      0x3400004231900000423030000042343c00004224c00000423010000042324400],
    freelyPackedNat%[0x42319000004232,
      0x4400004010a00000423088000042329c0000422018000040112400004011a800],
    freelyPackedNat%[0x4012cc00004012,
      0x1c00004231a80000401434000042311800004230240000423004000042311400],
    freelyPackedNat%[0x42303400004016,
      0x4000004231a8000042219000004230b400004230900000423114000042209800],
    1299400048417002570967514377881600]
private def candidate27ShortBinary449RowCode (r : Fin 364) : ℕ :=
  ((candidate27ShortBinary449RowCodePacked.getD (r.val / 32) 0) >>> (10 * (r.val % 32))) %
    1024

private def candidate27ShortBinary449Options :
    Fin 1 →
      PeriodicSquarefreeOption
        (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary449Code) 364 :=
  fun _ ↦ candidate27ShortBinary449Option0
private def candidate27ShortBinary449Rows (r : Fin 364) : Fin 1 × ℕ :=
  (0, candidate27ShortBinary449RowCode r)
private def candidate27ShortBinary449T (r : Fin 364) : Bool :=
  decide (r.val % (2 ^ 2) = 0) ||
    (candidate27ShortBinary449Options (candidate27ShortBinary449Rows r).1).good
      (candidate27ShortBinary449Rows r).2 (r.val : ℤ)
private theorem candidate27ShortBinary449TailValid :
    ∀ r : Fin 364, candidate27ShortBinary449T r = true :=
  forall_fin_of_balanced_check (depth := 9) (by decide) _ (by decide +kernel)

private def candidate27ShortBinary449Tail :=
  periodicSquarefreeChoiceTail (P := 364) (by decide) candidate27ShortBinary449Options
    candidate27ShortBinary449Rows
    (by
      intro r hs
      have h2 := prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      simpa only [candidate27ShortBinary449T, decide_eq_false h2, Bool.false_or] using
        candidate27ShortBinary449TailValid r)

theorem candidate27ShortBinary449_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 449).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 449) (B :=
        candidate27BinaryInitial449C.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27BinaryInitial449C candidate27ShortBinary449Tail
      sharedBinaryWindowBasisR128Via512 14415 12 candidate27BinaryInitial449Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      candidate27BinaryInitial449Checked hc f he
  change
    ∀ r : Fin 364,
      (candidate27ShortBinary449Options (candidate27ShortBinary449Rows r).1).cost
          (candidate27ShortBinary449Rows r).2 ≤
        14415
  decide +kernel

end Freely290
