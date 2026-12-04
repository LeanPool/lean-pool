/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27BinaryInitialR128From400
public import LeanPool.Freely290.Candidate27BinaryInitialR256From293
public import LeanPool.Freely290.Candidate27OrdinaryCriterion004
public import LeanPool.Freely290.Candidate27UpgradeTargets
public import LeanPool.Freely290.CompactSquarefreeRows
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion130

/-! # Candidate 27 short binary from 336

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

private def candidate27ShortBinary336Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (3, 14, 37)
private def candidate27ShortBinary336Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary336Code) 260 :=
  (packedCandidate27OrdinaryCriterion130.union candidate27OrdinaryCriterion004 (P := 260)
        (by decide) (by decide)).naturalPair
    128 12 ![![1, 0, 0, 3], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 1]]
    (by decide +kernel)

private def candidate27ShortBinary336RowCodePacked : Array ℕ :=
  #[freelyPackedNat%[0x10822060000016b408300000128638,
      0x800000100708400000108604100000108330b000001188001000001004107000],
    freelyPackedNat%[0x108610300000100300100000120910,
      0x5000001002084000001108001000001205103000001185006000001206002000],
    freelyPackedNat%[0x120600200000108330b00000138800,
      0x100000108410700000104120500000130b00500000100108400000110769a000],
    freelyPackedNat%[0x110300400000100110300000110504,
      0x1000001084185000001001084000001103082000001006187000001002001000],
    freelyPackedNat%[0x100208500000130b18700000100108,
      0xe00000110700200000120510300000100500100000108410500000169a084000],
    freelyPackedNat%[0x100408b00000110310400000104118,
      0x800000118500400000108410a000001082d2700000118710300000100138c000],
    freelyPackedNat%[0x10856b400000118728600000108e00,
      0x7000001002086000001103083000001001188000001105004000001084002000],
    freelyPackedNat%[0x108b00300000110420900000118800,
      0x200000100410800000110a205000001d2718500000110320600000138c082000],
    68753580032]
private def candidate27ShortBinary336RowCode (r : Fin 260) : ℕ :=
  ((candidate27ShortBinary336RowCodePacked.getD (r.val / 32) 0) >>> (12 * (r.val % 32))) %
    4096

private def candidate27ShortBinary336Options :
    Fin 1 →
      PeriodicSquarefreeOption
        (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary336Code) 260 :=
  fun _ ↦ candidate27ShortBinary336Option0
private def candidate27ShortBinary336Rows (r : Fin 260) : Fin 1 × ℕ :=
  (0, candidate27ShortBinary336RowCode r)
private def candidate27ShortBinary336T (r : Fin 260) : Bool :=
  decide (r.val % (2 ^ 2) = 0) ||
    (candidate27ShortBinary336Options (candidate27ShortBinary336Rows r).1).good
      (candidate27ShortBinary336Rows r).2 (r.val : ℤ)
private theorem candidate27ShortBinary336TailValid :
    ∀ r : Fin 260, candidate27ShortBinary336T r = true :=
  forall_fin_of_balanced_check (depth := 9) (by decide) _ (by decide +kernel)

private def candidate27ShortBinary336Tail :=
  periodicSquarefreeChoiceTail (P := 260) (by decide) candidate27ShortBinary336Options
    candidate27ShortBinary336Rows
    (by
      intro r hs
      have h2 := prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      simpa only [candidate27ShortBinary336T, decide_eq_false h2, Bool.false_or] using
        candidate27ShortBinary336TailValid r)

theorem candidate27ShortBinary336_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 336).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 336) (B :=
        candidate27BinaryInitial336C.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27BinaryInitial336C candidate27ShortBinary336Tail
      sharedBinaryWindowBasisR256Via512 50700 14 candidate27BinaryInitial336Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      candidate27BinaryInitial336Checked hc f he
  change
    ∀ r : Fin 260,
      (candidate27ShortBinary336Options (candidate27ShortBinary336Rows r).1).cost
          (candidate27ShortBinary336Rows r).2 ≤
        50700
  decide +kernel

private def candidate27ShortBinary420Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (4, 12, 37)
private def candidate27ShortBinary420Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary420Code) 260 :=
  (packedCandidate27OrdinaryCriterion130.union candidate27OrdinaryCriterion004 (P := 260)
        (by decide) (by decide)).naturalPair
    32 57 ![![1, 0, 0, 5], ![0, 1, 0, 1], ![0, 0, 1, -2], ![0, 0, 0, 2]]
    (by decide +kernel)

private def candidate27ShortBinary420RowCodePacked : Array ℕ :=
  #[freelyPackedNat%[0x1190460,
      0x00110c4400012184600010084600015c002000109046000099c0200010144400],
    freelyPackedNat%[0x1090440,
      0x000814020000a2444000100446000113002000109444000090c0200012240200],
    freelyPackedNat%[0x1098020,
      0x0010884600011a0020001218460001008460000a1802000100446000110c4400],
    freelyPackedNat%[0x91c020,
      0x00101846000110c02000089044000100c4600009204400010044600010300200],
    freelyPackedNat%[0x808460,
      0x0008984600010044600013a00200010a846000100c020000a184600010884600],
    freelyPackedNat%[0x100c460,
      0x00119c46000100444000091c02000109846000110c460000c304400010144400],
    freelyPackedNat%[0x12a8440,
      0x000aa0460000b4002000100846000099c46000100446000129c0200008ac0200],
    freelyPackedNat%[0x1090020,
      0x00109446000090c02000101044000099c46000109044000111046000111c4600],
    135022080]
private def candidate27ShortBinary420RowCode (r : Fin 260) : ℕ :=
  ((candidate27ShortBinary420RowCodePacked.getD (r.val / 32) 0) >>> (9 * (r.val % 32))) %
    512

private def candidate27ShortBinary420Options :
    Fin 1 →
      PeriodicSquarefreeOption
        (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary420Code) 260 :=
  fun _ ↦ candidate27ShortBinary420Option0
private def candidate27ShortBinary420Rows (r : Fin 260) : Fin 1 × ℕ :=
  (0, candidate27ShortBinary420RowCode r)
private def candidate27ShortBinary420T (r : Fin 260) : Bool :=
  decide (r.val % (2 ^ 2) = 0) ||
    (candidate27ShortBinary420Options (candidate27ShortBinary420Rows r).1).good
      (candidate27ShortBinary420Rows r).2 (r.val : ℤ)
private theorem candidate27ShortBinary420TailValid :
    ∀ r : Fin 260, candidate27ShortBinary420T r = true :=
  forall_fin_of_balanced_check (depth := 9) (by decide) _ (by decide +kernel)

private def candidate27ShortBinary420Tail :=
  periodicSquarefreeChoiceTail (P := 260) (by decide) candidate27ShortBinary420Options
    candidate27ShortBinary420Rows
    (by
      intro r hs
      have h2 := prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      simpa only [candidate27ShortBinary420T, decide_eq_false h2, Bool.false_or] using
        candidate27ShortBinary420TailValid r)

theorem candidate27ShortBinary420_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 420).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 420) (B :=
        candidate27BinaryInitial420C.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27BinaryInitial420C candidate27ShortBinary420Tail
      sharedBinaryWindowBasisR128Via512 14592 12 candidate27BinaryInitial420Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      candidate27BinaryInitial420Checked hc f he
  change
    ∀ r : Fin 260,
      (candidate27ShortBinary420Options (candidate27ShortBinary420Rows r).1).cost
          (candidate27ShortBinary420Rows r).2 ≤
        14592
  decide +kernel

end Freely290
