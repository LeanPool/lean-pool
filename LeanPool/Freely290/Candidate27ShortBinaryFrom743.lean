/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27BinaryInitialR128From724
public import LeanPool.Freely290.Candidate27BinaryInitialR512From595
public import LeanPool.Freely290.Candidate27OrdinaryCriterion004
public import LeanPool.Freely290.Candidate27UpgradeTargets
public import LeanPool.Freely290.CompactSquarefreeRows
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion130

/-! # Candidate 27 short binary from 743

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

private def candidate27ShortBinary743Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (6, 11, 27)
private def candidate27ShortBinary743Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary743Code) 260 :=
  (packedCandidate27OrdinaryCriterion130.union candidate27OrdinaryCriterion004 (P := 260)
        (by decide) (by decide)).naturalPair
    128 23 ![![1, 0, 0, 2], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]
    (by decide +kernel)

private def candidate27ShortBinary743RowCodePacked : Array ℕ :=
  #[freelyPackedNat%[0x108310700000108308200000108208,
      0xb00000100118700000108204100000108310700000108300100000100130b000],
    freelyPackedNat%[0x108320600000100100300000108328,
      0x6000001001188000001083002000001082084000001083005000001082006000],
    freelyPackedNat%[0x108200100000108238800000108300,
      0x200000108308600000100110a00000108200100000100118700000108369a000],
    freelyPackedNat%[0x108300100000100108400000108304,
      0x1000001083205000001001188000001083103000001001084000001001002000],
    freelyPackedNat%[0x100118500000108320500000100110,
      0x3000001083001000001082206000001001002000001083085000001083103000],
    freelyPackedNat%[0x100110300000108308200000100108,
      0x40000010830020000010830860000010826b400000108310400000100108e000],
    freelyPackedNat%[0x1083d2700000108310500000108200,
      0x1000001001103000001083083000001001209000001083007000001082004000],
    freelyPackedNat%[0x108200400000108238c00000108300,
      0x400000100130b000001083105000001083084000001082108000001083083000],
    68737847296]
private def candidate27ShortBinary743RowCode (r : Fin 260) : ℕ :=
  ((candidate27ShortBinary743RowCodePacked.getD (r.val / 32) 0) >>> (12 * (r.val % 32))) %
    4096

private def candidate27ShortBinary743Options :
    Fin 1 →
      PeriodicSquarefreeOption
        (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary743Code) 260 :=
  fun _ ↦ candidate27ShortBinary743Option0
private def candidate27ShortBinary743Rows (r : Fin 260) : Fin 1 × ℕ :=
  (0, candidate27ShortBinary743RowCode r)
private def candidate27ShortBinary743T (r : Fin 260) : Bool :=
  decide (r.val % (2 ^ 2) = 0) ||
    (candidate27ShortBinary743Options (candidate27ShortBinary743Rows r).1).good
      (candidate27ShortBinary743Rows r).2 (r.val : ℤ)
private theorem candidate27ShortBinary743TailValid :
    ∀ r : Fin 260, candidate27ShortBinary743T r = true :=
  forall_fin_of_balanced_check (depth := 9) (by decide) _ (by decide +kernel)

private def candidate27ShortBinary743Tail :=
  periodicSquarefreeChoiceTail (P := 260) (by decide) candidate27ShortBinary743Options
    candidate27ShortBinary743Rows
    (by
      intro r hs
      have h2 := prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      simpa only [candidate27ShortBinary743T, decide_eq_false h2, Bool.false_or] using
        candidate27ShortBinary743TailValid r)

theorem candidate27ShortBinary743_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 743).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 743) (B :=
        candidate27BinaryInitial743C.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27BinaryInitial743C candidate27ShortBinary743Tail
      sharedBinaryWindowBasisR512 97175 15 candidate27BinaryInitial743Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      candidate27BinaryInitial743Checked hc f he
  change
    ∀ r : Fin 260,
      (candidate27ShortBinary743Options (candidate27ShortBinary743Rows r).1).cost
          (candidate27ShortBinary743Rows r).2 ≤
        97175
  decide +kernel

private def candidate27ShortBinary779Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (9, 14, 34)
private def candidate27ShortBinary779Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary779Code) 260 :=
  (packedCandidate27OrdinaryCriterion130.union candidate27OrdinaryCriterion004 (P := 260)
        (by decide) (by decide)).naturalPair
    32 24 ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 1]]
    (by decide +kernel)

private def candidate27ShortBinary779RowCodePacked : Array ℕ :=
  #[freelyPackedNat%[0xad0440,
      0x00088be800008918e00008084a0000990040000aa848000088c320000810c800],
    freelyPackedNat%[0xaa8480,
      0x00080c020000990ce000083c8600009101400008a8c8000091c0200009980400],
    freelyPackedNat%[0x888060,
      0x000fd08c0000b1c0a00008944400008090c00008900600008644c00009915400],
    freelyPackedNat%[0x8900a0,
      0x0008044c000099c02000090d500000828440000992a800008048600008080200],
    freelyPackedNat%[0x80d0c0,
      0x000918860000814460000888140000a1844000080c080000898860000aa88800],
    freelyPackedNat%[0x814900,
      0x00089a9e0000804880000aa00a00008894e0000d5044000090d7200008044800],
    freelyPackedNat%[0xa18440,
      0x00090c48000088c040000828c8000088954000081046000090c0800009100400],
    freelyPackedNat%[0x920060,
      0x000d3cc800009101e0000814880000a9c5400008888e0000ae4cc00008916800],
    134829056]
private def candidate27ShortBinary779RowCode (r : Fin 260) : ℕ :=
  ((candidate27ShortBinary779RowCodePacked.getD (r.val / 32) 0) >>> (9 * (r.val % 32))) %
    512

private def candidate27ShortBinary779Options :
    Fin 1 →
      PeriodicSquarefreeOption
        (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary779Code) 260 :=
  fun _ ↦ candidate27ShortBinary779Option0
private def candidate27ShortBinary779Rows (r : Fin 260) : Fin 1 × ℕ :=
  (0, candidate27ShortBinary779RowCode r)
private def candidate27ShortBinary779T (r : Fin 260) : Bool :=
  decide (r.val % (2 ^ 2) = 0) ||
    (candidate27ShortBinary779Options (candidate27ShortBinary779Rows r).1).good
      (candidate27ShortBinary779Rows r).2 (r.val : ℤ)
private theorem candidate27ShortBinary779TailValid :
    ∀ r : Fin 260, candidate27ShortBinary779T r = true :=
  forall_fin_of_balanced_check (depth := 9) (by decide) _ (by decide +kernel)

private def candidate27ShortBinary779Tail :=
  periodicSquarefreeChoiceTail (P := 260) (by decide) candidate27ShortBinary779Options
    candidate27ShortBinary779Rows
    (by
      intro r hs
      have h2 := prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      simpa only [candidate27ShortBinary779T, decide_eq_false h2, Bool.false_or] using
        candidate27ShortBinary779TailValid r)

theorem candidate27ShortBinary779_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 779).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 779) (B :=
        candidate27BinaryInitial779C.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27BinaryInitial779C candidate27ShortBinary779Tail
      sharedBinaryWindowBasisR128Via512 15000 12 candidate27BinaryInitial779Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      candidate27BinaryInitial779Checked hc f he
  change
    ∀ r : Fin 260,
      (candidate27ShortBinary779Options (candidate27ShortBinary779Rows r).1).cost
          (candidate27ShortBinary779Rows r).2 ≤
        15000
  decide +kernel

end Freely290
