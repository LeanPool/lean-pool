/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27BinaryInitialR128From664
public import LeanPool.Freely290.Candidate27BinaryInitialR256From665
public import LeanPool.Freely290.Candidate27OrdinaryCriterion004
public import LeanPool.Freely290.Candidate27UpgradeTargets
public import LeanPool.Freely290.CompactSquarefreeRows
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion130

/-! # Candidate 27 short binary from 668

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

private def candidate27ShortBinary668Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (7, 12, 17)
private def candidate27ShortBinary668Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary668Code) 260 :=
  (packedCandidate27OrdinaryCriterion130.union candidate27OrdinaryCriterion004 (P := 260)
        (by decide) (by decide)).naturalPair
    32 21 ![![1, 0, 0, 2], ![0, 1, 0, 1], ![0, 0, 1, 1], ![0, 0, 0, 1]]
    (by decide +kernel)

private def candidate27ShortBinary668RowCodePacked : Array ℕ :=
  #[freelyPackedNat%[0x17d0460,
      0x00108846000099c4400008104400010880200012d046000108802000080c4400],
    freelyPackedNat%[0x129c460,
      0x00100402000108c4600010144600011980200012a0460000aa80200010880200],
    freelyPackedNat%[0x1090020,
      0x000aa844000111802000111c4600008044400011900200008284400010884600],
    freelyPackedNat%[0x1190020,
      0x00080c4400008a802000109846000106446000108c4600010084600008140200],
    freelyPackedNat%[0x804440,
      0x00111046000101446000109002000090c440001004020001110460000aa84400],
    freelyPackedNat%[0x103c460,
      0x001110460000808440000a18020001190460000d3c4400010984600010084600],
    freelyPackedNat%[0x90c440,
      0x00109446000109002000082844000112046000080c44000109002000110c0200],
    freelyPackedNat%[0x131c020,
      0x0012e446000110c020001008460001218460001088460000d504400011904600],
    269501952]
private def candidate27ShortBinary668RowCode (r : Fin 260) : ℕ :=
  ((candidate27ShortBinary668RowCodePacked.getD (r.val / 32) 0) >>> (9 * (r.val % 32))) %
    512

private def candidate27ShortBinary668Options :
    Fin 1 →
      PeriodicSquarefreeOption
        (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary668Code) 260 :=
  fun _ ↦ candidate27ShortBinary668Option0
private def candidate27ShortBinary668Rows (r : Fin 260) : Fin 1 × ℕ :=
  (0, candidate27ShortBinary668RowCode r)
private def candidate27ShortBinary668T (r : Fin 260) : Bool :=
  decide (r.val % (2 ^ 2) = 0) ||
    (candidate27ShortBinary668Options (candidate27ShortBinary668Rows r).1).good
      (candidate27ShortBinary668Rows r).2 (r.val : ℤ)
private theorem candidate27ShortBinary668TailValid :
    ∀ r : Fin 260, candidate27ShortBinary668T r = true :=
  forall_fin_of_balanced_check (depth := 9) (by decide) _ (by decide +kernel)

private def candidate27ShortBinary668Tail :=
  periodicSquarefreeChoiceTail (P := 260) (by decide) candidate27ShortBinary668Options
    candidate27ShortBinary668Rows
    (by
      intro r hs
      have h2 := prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      simpa only [candidate27ShortBinary668T, decide_eq_false h2, Bool.false_or] using
        candidate27ShortBinary668TailValid r)

theorem candidate27ShortBinary668_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 668).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 668) (B :=
        candidate27BinaryInitial668C.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27BinaryInitial668C candidate27ShortBinary668Tail
      sharedBinaryWindowBasisR128Via512 13125 12 candidate27BinaryInitial668Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      candidate27BinaryInitial668Checked hc f he
  change
    ∀ r : Fin 260,
      (candidate27ShortBinary668Options (candidate27ShortBinary668Rows r).1).cost
          (candidate27ShortBinary668Rows r).2 ≤
        13125
  decide +kernel

private def candidate27ShortBinary714Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (5, 13, 27)
private def candidate27ShortBinary714Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary714Code) 260 :=
  (packedCandidate27OrdinaryCriterion130.union candidate27OrdinaryCriterion004 (P := 260)
        (by decide) (by decide)).naturalPair
    32 89 ![![1, 0, 0, 5], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 2]]
    (by decide +kernel)

private def candidate27ShortBinary714RowCodePacked : Array ℕ :=
  #[freelyPackedNat%[0xad0440,
      0x001088460001090460000808460001190020000aa846000108c0200010104600],
    freelyPackedNat%[0x12a8460,
      0x00100c02000119046000103c4400011100200010a846000091c0200011980200],
    freelyPackedNat%[0x1088020,
      0x000fd0440000b1c0200010944400010084600010900200008644600011904600],
    freelyPackedNat%[0x1090020,
      0x00100446000119c02000110c4600010284400009904600010044400010080200],
    freelyPackedNat%[0x80c460,
      0x00111844000101446000088802000121844000080c0200010984400012a84400],
    freelyPackedNat%[0x814440,
      0x0008984600010044400012a002000108846000155044000090c4600010044600],
    freelyPackedNat%[0x1218440,
      0x00110c46000108c02000082846000108846000101046000090c0200011100200],
    freelyPackedNat%[0x1120020,
      0x000d3c460000910020001014440000a9c4600010884400012e44600008904600],
    268977664]
private def candidate27ShortBinary714RowCode (r : Fin 260) : ℕ :=
  ((candidate27ShortBinary714RowCodePacked.getD (r.val / 32) 0) >>> (9 * (r.val % 32))) %
    512

private def candidate27ShortBinary714Options :
    Fin 1 →
      PeriodicSquarefreeOption
        (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary714Code) 260 :=
  fun _ ↦ candidate27ShortBinary714Option0
private def candidate27ShortBinary714Rows (r : Fin 260) : Fin 1 × ℕ :=
  (0, candidate27ShortBinary714RowCode r)
private def candidate27ShortBinary714T (r : Fin 260) : Bool :=
  decide (r.val % (2 ^ 2) = 0) ||
    (candidate27ShortBinary714Options (candidate27ShortBinary714Rows r).1).good
      (candidate27ShortBinary714Rows r).2 (r.val : ℤ)
private theorem candidate27ShortBinary714TailValid :
    ∀ r : Fin 260, candidate27ShortBinary714T r = true :=
  forall_fin_of_balanced_check (depth := 9) (by decide) _ (by decide +kernel)

private def candidate27ShortBinary714Tail :=
  periodicSquarefreeChoiceTail (P := 260) (by decide) candidate27ShortBinary714Options
    candidate27ShortBinary714Rows
    (by
      intro r hs
      have h2 := prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      simpa only [candidate27ShortBinary714T, decide_eq_false h2, Bool.false_or] using
        candidate27ShortBinary714TailValid r)

theorem candidate27ShortBinary714_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 714).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 714) (B :=
        candidate27BinaryInitial714C.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27BinaryInitial714C candidate27ShortBinary714Tail
      sharedBinaryWindowBasisR256Via512 55625 14 candidate27BinaryInitial714Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      candidate27BinaryInitial714Checked hc f he
  change
    ∀ r : Fin 260,
      (candidate27ShortBinary714Options (candidate27ShortBinary714Rows r).1).cost
          (candidate27ShortBinary714Rows r).2 ≤
        55625
  decide +kernel

end Freely290
