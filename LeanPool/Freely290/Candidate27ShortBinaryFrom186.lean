/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27BinaryInitialR128From055
public import LeanPool.Freely290.Candidate27BinaryInitialR64From093
public import LeanPool.Freely290.Candidate27OrdinaryCriterion004
public import LeanPool.Freely290.Candidate27UpgradeTargets
public import LeanPool.Freely290.CompactSquarefreeRows
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion130

/-! # Candidate 27 short binary from 186

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

private def candidate27ShortBinary186Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (5, 6, 38)
private def candidate27ShortBinary186Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary186Code) 260 :=
  (packedCandidate27OrdinaryCriterion130.union candidate27OrdinaryCriterion004 (P := 260)
        (by decide) (by decide)).naturalPair
    32 8 ![![1, 0, 0, 2], ![0, 1, 0, 2], ![0, 0, 1, -1], ![0, 0, 0, 1]]
    (by decide +kernel)

private def candidate27ShortBinary186RowCodePacked : Array ℕ :=
  #[freelyPackedNat%[0x912180,
      0x00089086000099c4c00008108e000090c020000894ce000089006000080c5600],
    freelyPackedNat%[0xa9d0c0,
      0x00080406000099c540000809d00000b40020000aa04c0000aa804000091c0a00],
    freelyPackedNat%[0xc30020,
      0x00090c90000089806000091c48000080486000099c0c000080c8e00008ac4400],
    freelyPackedNat%[0xa18020,
      0x00080d0c00008a8040000ba10c0000804d000008984400008084c00008141800],
    freelyPackedNat%[0x804860,
      0x0009204a000080c98000089002000090d1200008180a000091c4800008888600],
    freelyPackedNat%[0x804ce0,
      0x000a1848000080ae00000a180400009a10c0000888860000898c800008311200],
    freelyPackedNat%[0x90c480,
      0x000894ce0000930080000804860000a244a000081448000089006000090c0a00],
    freelyPackedNat%[0x99c020,
      0x000890ce0000dc0040000809a00000a1950000090d5400009908e0000a248800],
    135613952]
private def candidate27ShortBinary186RowCode (r : Fin 260) : ℕ :=
  ((candidate27ShortBinary186RowCodePacked.getD (r.val / 32) 0) >>> (9 * (r.val % 32))) %
    512

private def candidate27ShortBinary186Options :
    Fin 1 →
      PeriodicSquarefreeOption
        (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary186Code) 260 :=
  fun _ ↦ candidate27ShortBinary186Option0
private def candidate27ShortBinary186Rows (r : Fin 260) : Fin 1 × ℕ :=
  (0, candidate27ShortBinary186RowCode r)
private def candidate27ShortBinary186T (r : Fin 260) : Bool :=
  decide (r.val % (2 ^ 2) = 0) ||
    (candidate27ShortBinary186Options (candidate27ShortBinary186Rows r).1).good
      (candidate27ShortBinary186Rows r).2 (r.val : ℤ)
private theorem candidate27ShortBinary186TailValid :
    ∀ r : Fin 260, candidate27ShortBinary186T r = true :=
  forall_fin_of_balanced_check (depth := 9) (by decide) _ (by decide +kernel)

private def candidate27ShortBinary186Tail :=
  periodicSquarefreeChoiceTail (P := 260) (by decide) candidate27ShortBinary186Options
    candidate27ShortBinary186Rows
    (by
      intro r hs
      have h2 := prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      simpa only [candidate27ShortBinary186T, decide_eq_false h2, Bool.false_or] using
        candidate27ShortBinary186TailValid r)

theorem candidate27ShortBinary186_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 186).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 186) (B :=
        candidate27BinaryInitial186C.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27BinaryInitial186C candidate27ShortBinary186Tail
      sharedBinaryWindowBasisR64 2048 10 candidate27BinaryInitial186Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      candidate27BinaryInitial186Checked hc f he
  change
    ∀ r : Fin 260,
      (candidate27ShortBinary186Options (candidate27ShortBinary186Rows r).1).cost
          (candidate27ShortBinary186Rows r).2 ≤
        2048
  decide +kernel

private def candidate27ShortBinary195Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (1, 13, 29)
private def candidate27ShortBinary195Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary195Code) 260 :=
  (packedCandidate27OrdinaryCriterion130.union candidate27OrdinaryCriterion004 (P := 260)
        (by decide) (by decide)).naturalPair
    32 33 ![![1, 0, 0, 9], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 2]]
    (by decide +kernel)

private def candidate27ShortBinary195RowCodePacked : Array ℕ :=
  #[freelyPackedNat%[0x90c460,
      0x00109046000110c460001004440000c300200011104400012240200010304600],
    freelyPackedNat%[0x111c460,
      0x00101002000113046000080c44000109802000119c4600010940200009200200],
    freelyPackedNat%[0x119c020,
      0x00089446000122402000090c46000100446000110c0200010044400010904400],
    freelyPackedNat%[0x10ac020,
      0x00100c46000109002000111c46000080c4600010904600008144600010180200],
    freelyPackedNat%[0x1004460,
      0x00099c460001004460001218020000a9c46000101402000090c4600008884600],
    freelyPackedNat%[0x808440,
      0x0015c04600008084600010a802000119c46000089044000121844000100c4600],
    freelyPackedNat%[0xaa0460,
      0x0012184400009a0020001004460001340440001008460001218020000ba00200],
    freelyPackedNat%[0x111c020,
      0x0011904400010980200008084600012a846000090c4600010884400010984400],
    269763584]
private def candidate27ShortBinary195RowCode (r : Fin 260) : ℕ :=
  ((candidate27ShortBinary195RowCodePacked.getD (r.val / 32) 0) >>> (9 * (r.val % 32))) %
    512

private def candidate27ShortBinary195Options :
    Fin 1 →
      PeriodicSquarefreeOption
        (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary195Code) 260 :=
  fun _ ↦ candidate27ShortBinary195Option0
private def candidate27ShortBinary195Rows (r : Fin 260) : Fin 1 × ℕ :=
  (0, candidate27ShortBinary195RowCode r)
private def candidate27ShortBinary195T (r : Fin 260) : Bool :=
  decide (r.val % (2 ^ 2) = 0) ||
    (candidate27ShortBinary195Options (candidate27ShortBinary195Rows r).1).good
      (candidate27ShortBinary195Rows r).2 (r.val : ℤ)
private theorem candidate27ShortBinary195TailValid :
    ∀ r : Fin 260, candidate27ShortBinary195T r = true :=
  forall_fin_of_balanced_check (depth := 9) (by decide) _ (by decide +kernel)

private def candidate27ShortBinary195Tail :=
  periodicSquarefreeChoiceTail (P := 260) (by decide) candidate27ShortBinary195Options
    candidate27ShortBinary195Rows
    (by
      intro r hs
      have h2 := prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      simpa only [candidate27ShortBinary195T, decide_eq_false h2, Bool.false_or] using
        candidate27ShortBinary195TailValid r)

theorem candidate27ShortBinary195_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 195).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 195) (B :=
        candidate27BinaryInitial195C.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27BinaryInitial195C candidate27ShortBinary195Tail
      sharedBinaryWindowBasisR128Via512 8448 12 candidate27BinaryInitial195Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      candidate27BinaryInitial195Checked hc f he
  change
    ∀ r : Fin 260,
      (candidate27ShortBinary195Options (candidate27ShortBinary195Rows r).1).cost
          (candidate27ShortBinary195Rows r).2 ≤
        8448
  decide +kernel

end Freely290
