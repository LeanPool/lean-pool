/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27BinaryInitialR128From278
public import LeanPool.Freely290.Candidate27BinaryInitialR256From161
public import LeanPool.Freely290.Candidate27OrdinaryCriterion004
public import LeanPool.Freely290.Candidate27UpgradeTargets
public import LeanPool.Freely290.CompactSquarefreeRows
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion130

/-! # Candidate 27 short binary from 270

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

private def candidate27ShortBinary270Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (5, 5, 29)
private def candidate27ShortBinary270Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary270Code) 260 :=
  (packedCandidate27OrdinaryCriterion130.union candidate27OrdinaryCriterion004 (P := 260)
        (by decide) (by decide)).naturalPair
    32 41 ![![1, 0, 0, 5], ![0, 1, 0, 5], ![0, 0, 1, 0], ![0, 0, 0, 2]]
    (by decide +kernel)

private def candidate27ShortBinary270RowCodePacked : Array ℕ :=
  #[freelyPackedNat%[0x12e4440,
      0x001088460000a9c44000101446000111002000153c4600011200200010084400],
    freelyPackedNat%[0x110c460,
      0x00081002000108846000102844000108c02000090c440000a180200010900200],
    freelyPackedNat%[0x110c020,
      0x000d504600010880200012a04400010044600010980200010144600011104600],
    freelyPackedNat%[0x1098020,
      0x00100c460000a1802000108846000081446000111846000100c4400008040200],
    freelyPackedNat%[0x1004440,
      0x00119046000082844000110c02000099c4600008040200010904600012a84600],
    freelyPackedNat%[0x864460,
      0x00109046000100846000089402000131c4600017d04400010884600008084600],
    freelyPackedNat%[0x91c440,
      0x0010a846000111002000103c44000119046000080c440000aa80200011900200],
    freelyPackedNat%[0x108c020,
      0x000aa8440001190020000808460001090440001088460000ad04600011984600],
    269501440]
private def candidate27ShortBinary270RowCode (r : Fin 260) : ℕ :=
  ((candidate27ShortBinary270RowCodePacked.getD (r.val / 32) 0) >>> (9 * (r.val % 32))) %
    512

private def candidate27ShortBinary270Options :
    Fin 1 →
      PeriodicSquarefreeOption
        (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary270Code) 260 :=
  fun _ ↦ candidate27ShortBinary270Option0
private def candidate27ShortBinary270Rows (r : Fin 260) : Fin 1 × ℕ :=
  (0, candidate27ShortBinary270RowCode r)
private def candidate27ShortBinary270T (r : Fin 260) : Bool :=
  decide (r.val % (2 ^ 2) = 0) ||
    (candidate27ShortBinary270Options (candidate27ShortBinary270Rows r).1).good
      (candidate27ShortBinary270Rows r).2 (r.val : ℤ)
private theorem candidate27ShortBinary270TailValid :
    ∀ r : Fin 260, candidate27ShortBinary270T r = true :=
  forall_fin_of_balanced_check (depth := 9) (by decide) _ (by decide +kernel)

private def candidate27ShortBinary270Tail :=
  periodicSquarefreeChoiceTail (P := 260) (by decide) candidate27ShortBinary270Options
    candidate27ShortBinary270Rows
    (by
      intro r hs
      have h2 := prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      simpa only [candidate27ShortBinary270T, decide_eq_false h2, Bool.false_or] using
        candidate27ShortBinary270TailValid r)

theorem candidate27ShortBinary270_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 270).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 270) (B :=
        candidate27BinaryInitial270C.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27BinaryInitial270C candidate27ShortBinary270Tail
      sharedBinaryWindowBasisR256Via512 25625 13 candidate27BinaryInitial270Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      candidate27BinaryInitial270Checked hc f he
  change
    ∀ r : Fin 260,
      (candidate27ShortBinary270Options (candidate27ShortBinary270Rows r).1).cost
          (candidate27ShortBinary270Rows r).2 ≤
        25625
  decide +kernel

private def candidate27ShortBinary299Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (2, 11, 29)
private def candidate27ShortBinary299Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary299Code) 260 :=
  (packedCandidate27OrdinaryCriterion130.union candidate27OrdinaryCriterion004 (P := 260)
        (by decide) (by decide)).naturalPair
    32 11 ![![1, 0, 0, 4], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]
    (by decide +kernel)

private def candidate27ShortBinary299RowCodePacked : Array ℕ :=
  #[freelyPackedNat%[0x88c440,
      0x00088be8000088ccc00008054e000088c02000088c48000088c320000804c800],
    freelyPackedNat%[0x888480,
      0x00080404000088d0c0000804860000888140000888c8000088c04000088c0800],
    freelyPackedNat%[0x888080,
      0x00088c44000088c0a000088c4400008048e000088c0a00008044c000088d5400],
    freelyPackedNat%[0x88c0a0,
      0x0008044c000088c04000088848000080448000088ea800008048600008040600],
    freelyPackedNat%[0x804ce0,
      0x0008895400008044600008881400008888c000080404000088c54000088c8800],
    freelyPackedNat%[0x804880,
      0x00088e9e000080488000088c06000088c4a000088c4400008897200008044400],
    freelyPackedNat%[0x88c440,
      0x00088d50000088c020000804c8000088954000080446000088c0600008880200],
    freelyPackedNat%[0x888020,
      0x00088cc800008881e000080490000088c8600008890c000088d8e00008896800],
    134514176]
private def candidate27ShortBinary299RowCode (r : Fin 260) : ℕ :=
  ((candidate27ShortBinary299RowCodePacked.getD (r.val / 32) 0) >>> (9 * (r.val % 32))) %
    512

private def candidate27ShortBinary299Options :
    Fin 1 →
      PeriodicSquarefreeOption
        (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary299Code) 260 :=
  fun _ ↦ candidate27ShortBinary299Option0
private def candidate27ShortBinary299Rows (r : Fin 260) : Fin 1 × ℕ :=
  (0, candidate27ShortBinary299RowCode r)
private def candidate27ShortBinary299T (r : Fin 260) : Bool :=
  decide (r.val % (2 ^ 2) = 0) ||
    (candidate27ShortBinary299Options (candidate27ShortBinary299Rows r).1).good
      (candidate27ShortBinary299Rows r).2 (r.val : ℤ)
private theorem candidate27ShortBinary299TailValid :
    ∀ r : Fin 260, candidate27ShortBinary299T r = true :=
  forall_fin_of_balanced_check (depth := 9) (by decide) _ (by decide +kernel)

private def candidate27ShortBinary299Tail :=
  periodicSquarefreeChoiceTail (P := 260) (by decide) candidate27ShortBinary299Options
    candidate27ShortBinary299Rows
    (by
      intro r hs
      have h2 := prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      simpa only [candidate27ShortBinary299T, decide_eq_false h2, Bool.false_or] using
        candidate27ShortBinary299TailValid r)

theorem candidate27ShortBinary299_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 299).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 299) (B :=
        candidate27BinaryInitial299C.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27BinaryInitial299C candidate27ShortBinary299Tail
      sharedBinaryWindowBasisR128Via512 6875 11 candidate27BinaryInitial299Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      candidate27BinaryInitial299Checked hc f he
  change
    ∀ r : Fin 260,
      (candidate27ShortBinary299Options (candidate27ShortBinary299Rows r).1).cost
          (candidate27ShortBinary299Rows r).2 ≤
        6875
  decide +kernel

end Freely290
