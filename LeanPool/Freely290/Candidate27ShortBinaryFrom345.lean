/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27BinaryInitialR512From177
public import LeanPool.Freely290.Candidate27OrdinaryCriterion004
public import LeanPool.Freely290.Candidate27UpgradeTargets
public import LeanPool.Freely290.CompactSquarefreeRows
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion702

/-! # Candidate 27 short binary from 345

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

private def candidate27ShortBinary345Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (3, 9, 29)
private def candidate27ShortBinary345Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary345Code) 468 :=
  (packedCandidate27OrdinaryCriterion702.union candidate27OrdinaryCriterion004 (P := 468)
        (by decide) (by decide)).naturalPair
    64 49 ![![1, 0, 0, 7], ![0, 1, 0, 3], ![0, 0, 1, 0], ![0, 0, 0, 2]]
    (by decide +kernel)

private def candidate27ShortBinary345RowCodePacked : Array ℕ :=
  #[freelyPackedNat%[0x44410c00000271,
      0x080000848108000080010c00004c610c00009050000000884004000040610c00],
    freelyPackedNat%[0xc910800008481,
      0x0c000080010c000040610c0000905000000084200400008c910c000088710800],
    freelyPackedNat%[0x84810c00008000,
      0x04000080c10c00009050000000b5a10c000058910c000088710c000048500400],
    freelyPackedNat%[0x80000400008031,
      0x0c0000905000000084410c000080310c0000887108000050510c000000310800],
    freelyPackedNat%[0x40610c00009050,
      0x000000887004000058c10c000088710c000044200400000c6108000084810800],
    freelyPackedNat%[0x90500000008441,
      0x0c000082710c0000887108000044510c00000c61080000848108000080000400],
    freelyPackedNat%[0x88500400008c91,
      0x0c000088710c000044410c00000061080000848108000080000400008c910c00],
    freelyPackedNat%[0x40310c00008871,
      0x0c0000442004000000c1080000848108000080010c000058910c000090500000],
    freelyPackedNat%[0x88710800004840,
      0x040000003108000084810c000080010c000080310c0000905000000090510c00],
    freelyPackedNat%[0x48400400000061,
      0x08000084810c0000800004000058c10c0000905000000084200400004c610c00],
    freelyPackedNat%[0xc910800008481,
      0x08000080010c000082710c0000905000000084510c00004c610c000088710800],
    freelyPackedNat%[0x84810c00008000,
      0x0400008c910c0000905000000084410c000040610c0000887108000044200400],
    freelyPackedNat%[0x80010c00004031,
      0x0c00009050000000842004000080c10c0000887108000075a10c000018910800],
    freelyPackedNat%[0x4c610c00009050,
      0x000000884004000080310c000088710c000044410c0000003108000084810800],
    3345538036416184787975132210447038529446940569260607407104]
private def candidate27ShortBinary345RowCode (r : Fin 468) : ℕ :=
  ((candidate27ShortBinary345RowCodePacked.getD (r.val / 32) 0) >>> (10 * (r.val % 32))) %
    1024

private def candidate27ShortBinary345Options :
    Fin 1 →
      PeriodicSquarefreeOption
        (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary345Code) 468 :=
  fun _ ↦ candidate27ShortBinary345Option0
private def candidate27ShortBinary345Rows (r : Fin 468) : Fin 1 × ℕ :=
  (0, candidate27ShortBinary345RowCode r)
private def candidate27ShortBinary345T (r : Fin 468) : Bool :=
  decide (r.val % (2 ^ 2) = 0) || decide (r.val % (3 ^ 2) = 0) ||
    (candidate27ShortBinary345Options (candidate27ShortBinary345Rows r).1).good
      (candidate27ShortBinary345Rows r).2 (r.val : ℤ)
private theorem candidate27ShortBinary345TailValid :
    ∀ r : Fin 468, candidate27ShortBinary345T r = true :=
  forall_fin_of_balanced_check (depth := 9) (by decide) _ (by decide +kernel)

private def candidate27ShortBinary345Tail :=
  periodicSquarefreeChoiceTail (P := 468) (by decide) candidate27ShortBinary345Options
    candidate27ShortBinary345Rows
    (by
      intro r hs
      have h2 := prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      have h3 := prime_square_not_dvd_row (p := 3) (by decide) (by decide) hs
      simpa only [candidate27ShortBinary345T, decide_eq_false h2, decide_eq_false h3,
        Bool.false_or] using candidate27ShortBinary345TailValid r)

theorem candidate27ShortBinary345_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 345).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 345) (B :=
        candidate27BinaryInitial345C.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27BinaryInitial345C candidate27ShortBinary345Tail
      sharedBinaryWindowBasisR512 74529 15 candidate27BinaryInitial345Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      candidate27BinaryInitial345Checked hc f he
  change
    ∀ r : Fin 468,
      (candidate27ShortBinary345Options (candidate27ShortBinary345Rows r).1).cost
          (candidate27ShortBinary345Rows r).2 ≤
        74529
  decide +kernel

private def candidate27ShortBinary458Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (4, 14, 18)
private def candidate27ShortBinary458Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary458Code) 468 :=
  (packedCandidate27OrdinaryCriterion702.union candidate27OrdinaryCriterion004 (P := 468)
        (by decide) (by decide)).naturalPair
    64 61 ![![1, 0, 0, 7], ![0, 1, 0, 1], ![0, 0, 1, 2], ![0, 0, 0, 2]]
    (by decide +kernel)

private def candidate27ShortBinary458RowCodePacked : Array ℕ :=
  #[freelyPackedNat%[0x84210c00000271,
      0x0c0000905108000080010c00004c610c00008870000000505004000040c10800],
    freelyPackedNat%[0xc610c00009051,
      0x08000080010c000080310c000088700000004420040000989108000084810c00],
    freelyPackedNat%[0x90510800008000,
      0x04000040310c0000887000000075a10c00008c91080000848108000084400400],
    freelyPackedNat%[0x80000400008031,
      0x0c0000887000000048510c0000406108000084810c000084510c000000610c00],
    freelyPackedNat%[0x40c10c00008870,
      0x00000044400400004c9108000084810c0000884004000018c10c000090510800],
    freelyPackedNat%[0x88700000004421,
      0x0c00004271080000848108000088710c00000c610c000090510c000080000400],
    freelyPackedNat%[0x44400400004c61,
      0x080000848108000084210c000000310c000090510c0000800004000098910c00],
    freelyPackedNat%[0x80610800008481,
      0x080000884004000000310c0000905108000080010c00008c910c000088700000],
    freelyPackedNat%[0x84810800008440,
      0x04000000310c000090510c000080010c000040610c0000887000000044510c00],
    freelyPackedNat%[0x905004000000c1,
      0x0c0000905108000080000400004c910c00008870000000484004000098c10800],
    freelyPackedNat%[0x18910c00009051,
      0x0c000080010c000042710c0000887000000048710c00004c6108000084810c00],
    freelyPackedNat%[0x90510800008000,
      0x0400004c610c0000887000000044210c0000803108000084810c000084200400],
    freelyPackedNat%[0x80010c00008061,
      0x0c00008870000000484004000040310800008481080000b5a10c00000c910c00],
    freelyPackedNat%[0x98c10c00008870,
      0x0000004440040000803108000084810c000088510c000000610c000090510c00],
    3248989320765291026376154972869324350306784909799161070592]
private def candidate27ShortBinary458RowCode (r : Fin 468) : ℕ :=
  ((candidate27ShortBinary458RowCodePacked.getD (r.val / 32) 0) >>> (10 * (r.val % 32))) %
    1024

private def candidate27ShortBinary458Options :
    Fin 1 →
      PeriodicSquarefreeOption
        (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary458Code) 468 :=
  fun _ ↦ candidate27ShortBinary458Option0
private def candidate27ShortBinary458Rows (r : Fin 468) : Fin 1 × ℕ :=
  (0, candidate27ShortBinary458RowCode r)
private def candidate27ShortBinary458T (r : Fin 468) : Bool :=
  decide (r.val % (2 ^ 2) = 0) || decide (r.val % (3 ^ 2) = 0) ||
    (candidate27ShortBinary458Options (candidate27ShortBinary458Rows r).1).good
      (candidate27ShortBinary458Rows r).2 (r.val : ℤ)
private theorem candidate27ShortBinary458TailValid :
    ∀ r : Fin 468, candidate27ShortBinary458T r = true :=
  forall_fin_of_balanced_check (depth := 9) (by decide) _ (by decide +kernel)

private def candidate27ShortBinary458Tail :=
  periodicSquarefreeChoiceTail (P := 468) (by decide) candidate27ShortBinary458Options
    candidate27ShortBinary458Rows
    (by
      intro r hs
      have h2 := prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      have h3 := prime_square_not_dvd_row (p := 3) (by decide) (by decide) hs
      simpa only [candidate27ShortBinary458T, decide_eq_false h2, decide_eq_false h3,
        Bool.false_or] using candidate27ShortBinary458TailValid r)

theorem candidate27ShortBinary458_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 458).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 458) (B :=
        candidate27BinaryInitial458C.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27BinaryInitial458C candidate27ShortBinary458Tail
      sharedBinaryWindowBasisR512 92781 15 candidate27BinaryInitial458Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      candidate27BinaryInitial458Checked hc f he
  change
    ∀ r : Fin 468,
      (candidate27ShortBinary458Options (candidate27ShortBinary458Rows r).1).cost
          (candidate27ShortBinary458Rows r).2 ≤
        92781
  decide +kernel

end Freely290
