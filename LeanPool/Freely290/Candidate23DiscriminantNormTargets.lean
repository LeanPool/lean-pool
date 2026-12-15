/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate23DiscriminantSquareMask

/-! # Candidate 23 discriminant norm targets

Finite checks and representation data for escalation candidate 23.
-/

@[expose] public section
namespace Freely290

private def candidate23DiscriminantIndex (k : ℕ) : Fin 963 :=
  ⟨k % 963, Nat.mod_lt _ (by decide)⟩
private def candidate23DiscriminantTargetKey (k : ℕ) :=
  (2 *
      candidate23DiscriminantShearNorm
        (candidate23FullUpgradeQuadTargetCross (candidate23DiscriminantIndex k))).toNat

private def candidate23DiscriminantBlocks (k : ℕ) : ℕ :=
  (#[freelyPackedNat%[
      0x1404041004000400101014041404100404001414140000000000000000000,
      29 × 0x0000000000000000000000000000000000000000000000000000000000000000
    ],
          freelyPackedNat%[
              0x1000141000141010000,
              0x0140404100400040010101404140410000000000000000000000000000000000,
              28 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x40400141410100014100014101000001,
              0x4040410040004001010000000000000000000000000000000000000000000000,
              27 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x140414041004040014141410001410001410100000100,
              27 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x40,
              0x4041004000400101014041404100404001414141000000000000000000000000,
              26 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x141000141010000014040,
              0x4100400040010101404140410040000000000000000000000000000000000000,
              25 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x400141414100010100014101000001404041,
              0x0040004001010100000000000000000000000000000000000000000000000000,
              24 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x40414041004040014141410001410001410100000140000000,
              24 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x404100,
              0x4000400101014041404100404001414141000100000000000000000000000000,
              23 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x41000141010000014040410040,
              0x0040010101404140410040400000000000000000000000000000000000000000,
              22 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x141410100014100014101000001404041004000,
              0x4001010140000000000000000000000000000000000000000000000000000000,
              21 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x414041004040014141410001410001410100000140400000000000,
              21 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x4100400040,
              0x0101014041404100404001414141000140000000000000000000000000000000,
              20 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x1000141010000014040410040004001,
              0x0101404140410040400100000000000000000000000000000000000000000000,
              19 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x41014100014100014101000001404041004000400101,
              0x0140400000000000000000000000000000000000000000000000000000000000,
              18 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x14041004040014141410001410001410100000140404000000000000000,
              18 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x100400040010101,
              0x4041404100404001414141000141000000000000000000000000000000000000,
              17 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x141010000014040410040004001010140,
              0x4140410040400140000000000000000000000000000000000000000000000000,
              16 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x1414100014100014101000001404041004000400101014040,
              16 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x1,
              0x4041004040014141410001410001410100000140404000000000000000000000,
              15 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x100400040010101404140,
              0x4100404001414101000141000100000000000000000000000000000000000000,
              14 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x41010000014000410040004001010140414041,
              0x0040400141400000000000000000000000000000000000000000000000000000,
              13 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x14100014100014101000001404041004000400101014041400000,
              13 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x4100,
              0x4040014141410001410001410100000140404100400000000000000000000000,
              12 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x40010101400140410040,
              0x4001414141000141000141000000000000000000000000000000000000000000,
              11 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x10000014040410040004001010100414041004000,
              0x0141414100000000000000000000000000000000000000000000000000000000,
              10 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x14100014101000001404041004000400101014041404100400000,
              10 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x4001,
              0x4141410001410001410100000140404100400040010100000000000000000000,
              9 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x1404140410040400141,
              0x4141000141000141010000010000000000000000000000000000000000000000,
              8 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x4040410040004001010140414041004040014141,
              0x4100000000000000000000000000000000000000000000000000000000000000,
              7 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x4100014101000001404041004000400101014041404100404000000000,
              7 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x1414141,
              0x0001410001410100000140404100400040010101000000000000000000000000,
              6 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x404140410040400141414100,
              0x0101000141010000014040000000000000000000000000000000000000000000,
              5 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x10040004001010140414041004040014141410001,
              0x4100000000000000000000000000000000000000000000000000000000000000,
              4 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x10101000001400041004000400101014041400100004001414140000000,
              4 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x1000141,
              0x0001410100000140404100400040010101404140410000000000000000000000,
              3 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x40400141410100014100,
              0x0141010000014040410040004001010000000000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x140404041004040014141410001410001,
              0x4101000001004000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x41000000400101014041004100404001014101000141000141,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          0x100000140404100400040010101400140410040400140014100010000000000,
          freelyPackedNat%[
              0x1404041004000400101014041404100404001410000000000000000000000,
              28 × 0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000100010001
            ]] :
        Array ℕ).getD
    k 0

private theorem candidate23DiscriminantAllBlocks :
    discriminantMaskRange candidate23DiscriminantBlocks 41 0 =
      candidate23DiscriminantMask :=
  by decide +kernel

private theorem candidate23DiscriminantBlock00 :
    candidate23DiscriminantBlocks 0 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 0) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock01 :
    candidate23DiscriminantBlocks 1 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 1) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock02 :
    candidate23DiscriminantBlocks 2 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 2) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock03 :
    candidate23DiscriminantBlocks 3 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 3) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock04 :
    candidate23DiscriminantBlocks 4 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 4) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock05 :
    candidate23DiscriminantBlocks 5 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 5) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock06 :
    candidate23DiscriminantBlocks 6 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 6) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock07 :
    candidate23DiscriminantBlocks 7 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 7) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock08 :
    candidate23DiscriminantBlocks 8 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 8) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock09 :
    candidate23DiscriminantBlocks 9 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 9) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock10 :
    candidate23DiscriminantBlocks 10 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 10) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock11 :
    candidate23DiscriminantBlocks 11 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 11) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock12 :
    candidate23DiscriminantBlocks 12 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 12) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock13 :
    candidate23DiscriminantBlocks 13 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 13) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock14 :
    candidate23DiscriminantBlocks 14 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 14) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock15 :
    candidate23DiscriminantBlocks 15 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 15) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock16 :
    candidate23DiscriminantBlocks 16 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 16) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock17 :
    candidate23DiscriminantBlocks 17 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 17) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock18 :
    candidate23DiscriminantBlocks 18 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 18) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock19 :
    candidate23DiscriminantBlocks 19 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 19) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock20 :
    candidate23DiscriminantBlocks 20 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 20) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock21 :
    candidate23DiscriminantBlocks 21 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 21) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock22 :
    candidate23DiscriminantBlocks 22 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 22) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock23 :
    candidate23DiscriminantBlocks 23 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 23) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock24 :
    candidate23DiscriminantBlocks 24 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 24) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock25 :
    candidate23DiscriminantBlocks 25 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 25) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock26 :
    candidate23DiscriminantBlocks 26 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 26) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock27 :
    candidate23DiscriminantBlocks 27 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 27) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock28 :
    candidate23DiscriminantBlocks 28 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 28) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock29 :
    candidate23DiscriminantBlocks 29 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 29) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock30 :
    candidate23DiscriminantBlocks 30 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 30) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock31 :
    candidate23DiscriminantBlocks 31 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 31) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock32 :
    candidate23DiscriminantBlocks 32 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 32) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock33 :
    candidate23DiscriminantBlocks 33 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 33) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock34 :
    candidate23DiscriminantBlocks 34 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 34) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock35 :
    candidate23DiscriminantBlocks 35 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 35) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock36 :
    candidate23DiscriminantBlocks 36 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 36) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock37 :
    candidate23DiscriminantBlocks 37 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 37) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock38 :
    candidate23DiscriminantBlocks 38 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 38) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock39 :
    candidate23DiscriminantBlocks 39 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 39) :=
  by decide +kernel
private theorem candidate23DiscriminantBlock40 :
    candidate23DiscriminantBlocks 40 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * 40) :=
  by decide +kernel

theorem candidate23DiscriminantTarget_exists (c : Candidate23FullUpgradeCode)
    (hv : Candidate23FullUpgradeValid c) :
    ∃ i : Fin 963,
      candidate23DiscriminantShearNorm (candidate23FullUpgradeA c) =
        candidate23DiscriminantShearNorm (candidate23FullUpgradeQuadTargetCross i) :=
  by
  have hb (b : Fin 41) :
    candidate23DiscriminantBlocks b.val =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate23DiscriminantTargetKey k)) 24
        (24 * b.val) :=
    by
    fin_cases b
    · exact candidate23DiscriminantBlock00
    · exact candidate23DiscriminantBlock01
    · exact candidate23DiscriminantBlock02
    · exact candidate23DiscriminantBlock03
    · exact candidate23DiscriminantBlock04
    · exact candidate23DiscriminantBlock05
    · exact candidate23DiscriminantBlock06
    · exact candidate23DiscriminantBlock07
    · exact candidate23DiscriminantBlock08
    · exact candidate23DiscriminantBlock09
    · exact candidate23DiscriminantBlock10
    · exact candidate23DiscriminantBlock11
    · exact candidate23DiscriminantBlock12
    · exact candidate23DiscriminantBlock13
    · exact candidate23DiscriminantBlock14
    · exact candidate23DiscriminantBlock15
    · exact candidate23DiscriminantBlock16
    · exact candidate23DiscriminantBlock17
    · exact candidate23DiscriminantBlock18
    · exact candidate23DiscriminantBlock19
    · exact candidate23DiscriminantBlock20
    · exact candidate23DiscriminantBlock21
    · exact candidate23DiscriminantBlock22
    · exact candidate23DiscriminantBlock23
    · exact candidate23DiscriminantBlock24
    · exact candidate23DiscriminantBlock25
    · exact candidate23DiscriminantBlock26
    · exact candidate23DiscriminantBlock27
    · exact candidate23DiscriminantBlock28
    · exact candidate23DiscriminantBlock29
    · exact candidate23DiscriminantBlock30
    · exact candidate23DiscriminantBlock31
    · exact candidate23DiscriminantBlock32
    · exact candidate23DiscriminantBlock33
    · exact candidate23DiscriminantBlock34
    · exact candidate23DiscriminantBlock35
    · exact candidate23DiscriminantBlock36
    · exact candidate23DiscriminantBlock37
    · exact candidate23DiscriminantBlock38
    · exact candidate23DiscriminantBlock39
    · exact candidate23DiscriminantBlock40
  obtain ⟨i, he⟩ :=
    discriminantMask_targets candidate23DiscriminantTargetKey
      candidate23DiscriminantBlocks 41 24 candidate23DiscriminantMask
      candidate23DiscriminantAllBlocks hb (candidate23DiscriminantMask_of_valid c hv)
  refine ⟨candidate23DiscriminantIndex i, ?_⟩
  unfold candidate23DiscriminantTargetKey at he
  have h₁ :=
    candidate23DiscriminantNorm_nonneg
      (candidate23FullUpgradeQuadTargetCross (candidate23DiscriminantIndex i))
  have h₂ := candidate23DiscriminantNorm_nonneg (candidate23FullUpgradeA c)
  omega

end Freely290
