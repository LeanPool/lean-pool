/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate25DiscriminantSquareMask

/-! # Candidate 25 discriminant norm targets

Finite checks and representation data for escalation candidate 25.
-/

@[expose] public section
namespace Freely290

private def candidate25DiscriminantIndex (k : ℕ) : Fin 848 :=
  ⟨k % 848, Nat.mod_lt _ (by decide)⟩
private def candidate25DiscriminantTargetKey (k : ℕ) :=
  (2 *
      candidate25DiscriminantShearNorm
        (candidate25FullUpgradeQuadTargetCross (candidate25DiscriminantIndex k))).toNat

private def candidate25DiscriminantBlocks (k : ℕ) : ℕ :=
  (#[freelyPackedNat%[
      0x101004040004100,
      0x4141010001014001414140014040004000000000000000000000000000000000,
      25 × 0x0000000000000000000000000000000000000000000000000000000000000000
    ],
          freelyPackedNat%[
              0x41410041000101004040004100414101,
              0x0001014001414000000000000000000000000000000000000000000000000000,
              24 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x140014040004041410041000101004040004100414101000100,
              24 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x1,
              0x4001414140014040004041410041000101004040004100000000000000000000,
              23 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x414101000101400101,
              0x4140014040004041410041000100000000000000000000000000000000000000,
              22 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x1004040004100414101000101400141414001,
              0x4040004040000000000000000000000000000000000000000000000000000000,
              21 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x1410041000101004040000100414101000101400141414000000000,
              21 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x1404000,
              0x4041410041000101004040004100414101000101400000000000000000000000,
              20 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x141414001404000404141,
              0x0041000101004040000100414000000000000000000000000000000000000000,
              19 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x101000101400141414001404000404141004100,
              0x0101004000000000000000000000000000000000000000000000000000000000,
              18 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x40004100414101000101400141414001404000404140000000000000,
              18 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x1004100010100,
              0x4040004100014101000101400141414001400000000000000000000000000000,
              17 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x4000404141004100010100404000,
              0x4100414101000101400140000000000000000000000000000000000000000000,
              16 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x1414001404000404141004100010100404000410041,
              0x4100000000000000000000000000000000000000000000000000000000000000,
              15 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x1000101400141414001404000404141004100010100404000000000000000,
              15 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x410041410100,
              0x0101400141414001404000404141000000000000000000000000000000000000,
              14 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x4100010100404000410041410100010140,
              0x0141414001400000000000000000000000000000000000000000000000000000,
              13 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x4000404141004100010100404000410041410100010140014000,
              13 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x141,
              0x4001404000404141004100010100404000410041410000000000000000000000,
              12 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x100010140014141400140,
              0x4000400141004100010100404000400000000000000000000000000000000000,
              11 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x10041410100010140014141400140400040,
              0x4141004000000000000000000000000000000000000000000000000000000000,
              10 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x100010100404000010041410100010140014141400140400040000000,
              10 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x414100,
              0x4100010100404000410041410100010140014140000000000000000000000000,
              9 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x1400140400040414100410001,
              0x0100404000410041410100010000000000000000000000000000000000000000,
              8 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x140014141400140400040414100410001010040,
              0x4000410000000000000000000000000000000000000000000000000000000000,
              7 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x41010100010140014141400140000000414100410001010040000000,
              7 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x400041,
              0x0041410100010140014141400140400040414000000000000000000000000000,
              6 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x100410001010040400041004141,
              0x0100010140014141400100000000000000000000000000000000000000000000,
              5 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x40400040414100410001010040400041004140010001,
              0x0140014000000000000000000000000000000000000000000000000000000000,
              4 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x141400140400040414100410001000040400041004141000001000000,
              4 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x14001,
              0x4141400140400040414100410001010040400041000000000000000000000000,
              3 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x4141010001014001414140,
              0x0140400040414100410000000000000000000000000000000000000000000000,
              2 × 0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x1010040400041004141010000014001414140014040,
              0x0040400000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          freelyPackedNat%[
              0x14100410001010040000001004141010001014001014140010040000000,
              0x0000000000000000000000000000000000000000000000000000000000000000
            ],
          0x40414100410001010040400041004141010001014001410000000000000000000000,
          freelyPackedNat%[
              0x101004040004100,
              0x4141010001014001400000000000000000000000000000000000000000000000,
              24 × 0x0000000000000000000000000000000000000000000000000000000000000000,
              0x0000000000000000000000000000000000000000000040014040004040010001
            ]] :
        Array ℕ).getD
    k 0

private theorem candidate25DiscriminantAllBlocks :
    discriminantMaskRange candidate25DiscriminantBlocks 36 0 =
      candidate25DiscriminantMask :=
  by decide +kernel

private theorem candidate25DiscriminantBlock00 :
    candidate25DiscriminantBlocks 0 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 0) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock01 :
    candidate25DiscriminantBlocks 1 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 1) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock02 :
    candidate25DiscriminantBlocks 2 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 2) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock03 :
    candidate25DiscriminantBlocks 3 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 3) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock04 :
    candidate25DiscriminantBlocks 4 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 4) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock05 :
    candidate25DiscriminantBlocks 5 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 5) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock06 :
    candidate25DiscriminantBlocks 6 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 6) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock07 :
    candidate25DiscriminantBlocks 7 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 7) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock08 :
    candidate25DiscriminantBlocks 8 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 8) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock09 :
    candidate25DiscriminantBlocks 9 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 9) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock10 :
    candidate25DiscriminantBlocks 10 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 10) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock11 :
    candidate25DiscriminantBlocks 11 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 11) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock12 :
    candidate25DiscriminantBlocks 12 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 12) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock13 :
    candidate25DiscriminantBlocks 13 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 13) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock14 :
    candidate25DiscriminantBlocks 14 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 14) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock15 :
    candidate25DiscriminantBlocks 15 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 15) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock16 :
    candidate25DiscriminantBlocks 16 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 16) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock17 :
    candidate25DiscriminantBlocks 17 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 17) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock18 :
    candidate25DiscriminantBlocks 18 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 18) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock19 :
    candidate25DiscriminantBlocks 19 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 19) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock20 :
    candidate25DiscriminantBlocks 20 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 20) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock21 :
    candidate25DiscriminantBlocks 21 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 21) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock22 :
    candidate25DiscriminantBlocks 22 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 22) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock23 :
    candidate25DiscriminantBlocks 23 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 23) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock24 :
    candidate25DiscriminantBlocks 24 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 24) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock25 :
    candidate25DiscriminantBlocks 25 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 25) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock26 :
    candidate25DiscriminantBlocks 26 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 26) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock27 :
    candidate25DiscriminantBlocks 27 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 27) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock28 :
    candidate25DiscriminantBlocks 28 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 28) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock29 :
    candidate25DiscriminantBlocks 29 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 29) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock30 :
    candidate25DiscriminantBlocks 30 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 30) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock31 :
    candidate25DiscriminantBlocks 31 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 31) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock32 :
    candidate25DiscriminantBlocks 32 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 32) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock33 :
    candidate25DiscriminantBlocks 33 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 33) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock34 :
    candidate25DiscriminantBlocks 34 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 34) :=
  by decide +kernel
private theorem candidate25DiscriminantBlock35 :
    candidate25DiscriminantBlocks 35 =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * 35) :=
  by decide +kernel

theorem candidate25DiscriminantTarget_exists (c : Candidate25FullUpgradeCode)
    (hv : Candidate25FullUpgradeValid c) :
    ∃ i : Fin 848,
      candidate25DiscriminantShearNorm (candidate25FullUpgradeA c) =
        candidate25DiscriminantShearNorm (candidate25FullUpgradeQuadTargetCross i) :=
  by
  have hb (b : Fin 36) :
    candidate25DiscriminantBlocks b.val =
      discriminantMaskRange (fun k ↦ 2 ^ (candidate25DiscriminantTargetKey k)) 24
        (24 * b.val) :=
    by
    fin_cases b
    · exact candidate25DiscriminantBlock00
    · exact candidate25DiscriminantBlock01
    · exact candidate25DiscriminantBlock02
    · exact candidate25DiscriminantBlock03
    · exact candidate25DiscriminantBlock04
    · exact candidate25DiscriminantBlock05
    · exact candidate25DiscriminantBlock06
    · exact candidate25DiscriminantBlock07
    · exact candidate25DiscriminantBlock08
    · exact candidate25DiscriminantBlock09
    · exact candidate25DiscriminantBlock10
    · exact candidate25DiscriminantBlock11
    · exact candidate25DiscriminantBlock12
    · exact candidate25DiscriminantBlock13
    · exact candidate25DiscriminantBlock14
    · exact candidate25DiscriminantBlock15
    · exact candidate25DiscriminantBlock16
    · exact candidate25DiscriminantBlock17
    · exact candidate25DiscriminantBlock18
    · exact candidate25DiscriminantBlock19
    · exact candidate25DiscriminantBlock20
    · exact candidate25DiscriminantBlock21
    · exact candidate25DiscriminantBlock22
    · exact candidate25DiscriminantBlock23
    · exact candidate25DiscriminantBlock24
    · exact candidate25DiscriminantBlock25
    · exact candidate25DiscriminantBlock26
    · exact candidate25DiscriminantBlock27
    · exact candidate25DiscriminantBlock28
    · exact candidate25DiscriminantBlock29
    · exact candidate25DiscriminantBlock30
    · exact candidate25DiscriminantBlock31
    · exact candidate25DiscriminantBlock32
    · exact candidate25DiscriminantBlock33
    · exact candidate25DiscriminantBlock34
    · exact candidate25DiscriminantBlock35
  obtain ⟨i, he⟩ :=
    discriminantMask_targets candidate25DiscriminantTargetKey
      candidate25DiscriminantBlocks 36 24 candidate25DiscriminantMask
      candidate25DiscriminantAllBlocks hb (candidate25DiscriminantMask_of_valid c hv)
  refine ⟨candidate25DiscriminantIndex i, ?_⟩
  unfold candidate25DiscriminantTargetKey at he
  have h₁ :=
    candidate25DiscriminantNorm_nonneg
      (candidate25FullUpgradeQuadTargetCross (candidate25DiscriminantIndex i))
  have h₂ := candidate25DiscriminantNorm_nonneg (candidate25FullUpgradeA c)
  omega

end Freely290
