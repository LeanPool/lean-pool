/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27BinaryInitialR256From448
public import LeanPool.Freely290.Candidate27BinaryInitialR256From747
public import LeanPool.Freely290.Candidate27OrdinaryCriterion004
public import LeanPool.Freely290.Candidate27UpgradeTargets
public import LeanPool.Freely290.CompactSquarefreeRows
public import LeanPool.Freely290.DetSeventyFourNaturalPair
public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion702

/-! # Candidate 27 short binary from 485

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

private def candidate27ShortBinary485Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (7, 8, 18)
private def candidate27ShortBinary485Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary485Code) 468 :=
  (packedCandidate27OrdinaryCriterion702.union candidate27OrdinaryCriterion004 (P := 468)
        (by decide) (by decide)).naturalPair
    64 16 ![![1, 0, 0, 2], ![0, 1, 0, 2], ![0, 0, 1, 1], ![0, 0, 0, 1]]
    (by decide +kernel)

private def candidate27ShortBinary485RowCodePacked : Array ℕ :=
  #[freelyPackedNat%[0x48432400000271,
      0x200000505114000040062400004c941400004870000000487030000040621c00],
    freelyPackedNat%[0x18c12000005051,
      0x08000040032400004064140000487000000044401800004c621c000044821000],
    freelyPackedNat%[0x50541400004000,
      0x1800004034140000487000000075a31800004c621c0000448210000044209c00],
    freelyPackedNat%[0x40000c000040c4,
      0x1400004870000000442318000040321c00004481080000444630000000312000],
    freelyPackedNat%[0x40641400004870,
      0x00000048400c00004c921c0000448110000044500c0000189120000050521400],
    freelyPackedNat%[0x48700000004843,
      0x24000042721c0000448114000044262400000c91200000505110000040003000],
    freelyPackedNat%[0x44209c000058c2,
      0x1c000044810800005053240000006120000050521c000040001800004c641400],
    freelyPackedNat%[0x40321c00004484,
      0x14000048501800000031200000505110000040031800004c6414000048700000],
    freelyPackedNat%[0x44821400004440,
      0x0c000000c1200000505d68000040031800004034140000487000000044463000],
    freelyPackedNat%[0x48703000000061,
      0x200000505108000040000c00004c94140000487000000044500c000058921c00],
    freelyPackedNat%[0xc612000005052,
      0x10000040032400004274140000487000000044262400004c921c000044811000],
    freelyPackedNat%[0x50521000004000,
      0x9c000058c41400004870000000505324000040621c000044821c000044401800],
    freelyPackedNat%[0x40063000004034,
      0x1400004870000000485018000040321c0000448110000075a31800000c612000],
    freelyPackedNat%[0x58941400004870,
      0x00000044400c000040c21c0000448d6800004423180000003120000050510800],
    1679713886917282793427554715052613009907670413002856729600]
private def candidate27ShortBinary485RowCode (r : Fin 468) : ℕ :=
  ((candidate27ShortBinary485RowCodePacked.getD (r.val / 32) 0) >>> (10 * (r.val % 32))) %
    1024

private def candidate27ShortBinary485Options :
    Fin 1 →
      PeriodicSquarefreeOption
        (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary485Code) 468 :=
  fun _ ↦ candidate27ShortBinary485Option0
private def candidate27ShortBinary485Rows (r : Fin 468) : Fin 1 × ℕ :=
  (0, candidate27ShortBinary485RowCode r)
private def candidate27ShortBinary485T (r : Fin 468) : Bool :=
  decide (r.val % (2 ^ 2) = 0) || decide (r.val % (3 ^ 2) = 0) ||
    (candidate27ShortBinary485Options (candidate27ShortBinary485Rows r).1).good
      (candidate27ShortBinary485Rows r).2 (r.val : ℤ)
private theorem candidate27ShortBinary485TailValid :
    ∀ r : Fin 468, candidate27ShortBinary485T r = true :=
  forall_fin_of_balanced_check (depth := 9) (by decide) _ (by decide +kernel)

private def candidate27ShortBinary485Tail :=
  periodicSquarefreeChoiceTail (P := 468) (by decide) candidate27ShortBinary485Options
    candidate27ShortBinary485Rows
    (by
      intro r hs
      have h2 := prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      have h3 := prime_square_not_dvd_row (p := 3) (by decide) (by decide) hs
      simpa only [candidate27ShortBinary485T, decide_eq_false h2, decide_eq_false h3,
        Bool.false_or] using candidate27ShortBinary485TailValid r)

theorem candidate27ShortBinary485_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 485).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 485) (B :=
        candidate27BinaryInitial485C.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27BinaryInitial485C candidate27ShortBinary485Tail
      sharedBinaryWindowBasisR256Via512 24336 13 candidate27BinaryInitial485Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      candidate27BinaryInitial485Checked hc f he
  change
    ∀ r : Fin 468,
      (candidate27ShortBinary485Options (candidate27ShortBinary485Rows r).1).cost
          (candidate27ShortBinary485Rows r).2 ≤
        24336
  decide +kernel

private def candidate27ShortBinary816Code : OneTwoFiveNeighborTwentySevenUpgradeCode :=
  (6, 15, 26)
private def candidate27ShortBinary816Option0 :
    PeriodicSquarefreeOption
      (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary816Code) 468 :=
  (packedCandidate27OrdinaryCriterion702.union candidate27OrdinaryCriterion004 (P := 468)
        (by decide) (by decide)).naturalPair
    64 25 ![![1, 0, 0, 2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
    (by decide +kernel)

private def candidate27ShortBinary816RowCodePacked : Array ℕ :=
  #[freelyPackedNat%[0x84210c00000271,
      0x0c000090510c000080010c000098c10c00008870000000445004000080310800],
    freelyPackedNat%[0xc610c00009051,
      0x0c000080010c000040310c0000887000000048400400008c9108000084810800],
    freelyPackedNat%[0x90510800008000,
      0x04000080610c0000887000000075a10c00004c61080000848108000084200400],
    freelyPackedNat%[0x80000400004061,
      0x0c0000887000000044410c00004031080000848108000088710c000000c10c00],
    freelyPackedNat%[0x80310c00008870,
      0x00000044200400005891080000848108000090500400000c910c000090510c00],
    freelyPackedNat%[0x88700000004421,
      0x0c0000427108000084810c000084410c000018c10c0000905108000080000400],
    freelyPackedNat%[0x44200400008c61,
      0x08000084810c000088410c000000310c000090510c000080000400008c910c00],
    freelyPackedNat%[0x80c10800008481,
      0x080000844004000000610c0000905108000080010c00004c610c000088700000],
    freelyPackedNat%[0x84810c00008850,
      0x04000000610c000090510c000080010c000040310c0000887000000048710c00],
    freelyPackedNat%[0x84500400000031,
      0x0c000090510c0000800004000058910c0000887000000050500400004c910800],
    freelyPackedNat%[0xc910c00009051,
      0x08000080010c000042710c0000887000000044410c000098c108000084810800],
    freelyPackedNat%[0x90510800008000,
      0x0400008c610c0000887000000048410c0000403108000084810c000088400400],
    freelyPackedNat%[0x80010c000080c1,
      0x0c00008870000000444004000080610800008481080000b5a10c00000c610c00],
    freelyPackedNat%[0x4c910c00008870,
      0x0000004850040000406108000084810c000084410c000000310c000090510800],
    3248990817342964865627593640503615603635856917896005420032]
private def candidate27ShortBinary816RowCode (r : Fin 468) : ℕ :=
  ((candidate27ShortBinary816RowCodePacked.getD (r.val / 32) 0) >>> (10 * (r.val % 32))) %
    1024

private def candidate27ShortBinary816Options :
    Fin 1 →
      PeriodicSquarefreeOption
        (oneTwoFiveNeighborTwentySevenUpgradeMatrix candidate27ShortBinary816Code) 468 :=
  fun _ ↦ candidate27ShortBinary816Option0
private def candidate27ShortBinary816Rows (r : Fin 468) : Fin 1 × ℕ :=
  (0, candidate27ShortBinary816RowCode r)
private def candidate27ShortBinary816T (r : Fin 468) : Bool :=
  decide (r.val % (2 ^ 2) = 0) || decide (r.val % (3 ^ 2) = 0) ||
    (candidate27ShortBinary816Options (candidate27ShortBinary816Rows r).1).good
      (candidate27ShortBinary816Rows r).2 (r.val : ℤ)
private theorem candidate27ShortBinary816TailValid :
    ∀ r : Fin 468, candidate27ShortBinary816T r = true :=
  forall_fin_of_balanced_check (depth := 9) (by decide) _ (by decide +kernel)

private def candidate27ShortBinary816Tail :=
  periodicSquarefreeChoiceTail (P := 468) (by decide) candidate27ShortBinary816Options
    candidate27ShortBinary816Rows
    (by
      intro r hs
      have h2 := prime_square_not_dvd_row (p := 2) (by decide) (by decide) hs
      have h3 := prime_square_not_dvd_row (p := 3) (by decide) (by decide) hs
      simpa only [candidate27ShortBinary816T, decide_eq_false h2, decide_eq_false h3,
        Bool.false_or] using candidate27ShortBinary816TailValid r)

theorem candidate27ShortBinary816_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hc : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f = (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 816).toQuadraticForm') :
    Universal Q :=
  by
  have he :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A :=
        oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 816) (B :=
        candidate27BinaryInitial816C.matrix) (by decide +kernel))
  apply
    PeriodicShiftTailRepresentation.universal_of_shared_binary_window
      candidate27BinaryInitial816C candidate27ShortBinary816Tail
      sharedBinaryWindowBasisR256Via512 38025 14 candidate27BinaryInitial816Pairs
      splitPrimeWindowExceptions _ (fun e he _ ↦ splitPrimeWindowException_mem e he)
      candidate27BinaryInitial816Checked hc f he
  change
    ∀ r : Fin 468,
      (candidate27ShortBinary816Options (candidate27ShortBinary816Rows r).1).cost
          (candidate27ShortBinary816Rows r).2 ≤
        38025
  decide +kernel

end Freely290
