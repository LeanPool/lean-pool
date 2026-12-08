/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.StatementsDLLM

/-!
# Stage coordinates for the rational dimension spectrum

Dai, Lathrop, Lutz and Mayordomo (2004), Theorems 6.2 and 6.3.
Length-lexicographic indices form stages of sizes `2 ^ m`. Each stage
has lanes of width `spectrumWidth m`.
-/

@[expose] public section



namespace Agafonov.FSD

/-- First index in the stage corresponding to words of length `m`. -/
def spectrumStageStart (m : ℕ) : ℕ := 2 ^ m - 1

/-- Number of data lanes at the given rate and stage. -/
def spectrumDataWidth (r : ℚ) (m : ℕ) : ℕ :=
  r.num.natAbs * spectrumWidth m / r.den

theorem spectrumStageStart_succ (m : ℕ) :
    spectrumStageStart (m + 1) = spectrumStageStart m + 2 ^ m := by
  have h : 0 < (2 : ℕ) ^ m := by positivity
  unfold spectrumStageStart
  rw [pow_succ]
  omega

theorem spectrum_log_stage (m j : ℕ) (hj : j < 2 ^ m) :
    Nat.log 2 (spectrumStageStart m + j + 1) = m := by
  have hp : 0 < (2 : ℕ) ^ m := by positivity
  have he : spectrumStageStart m + j + 1 = 2 ^ m + j := by
    unfold spectrumStageStart
    omega
  rw [he]
  apply le_antisymm
  · have hb : 2 ^ m + j < 2 ^ (m + 1) := by rw [pow_succ]; omega
    have hl := Nat.log_lt_of_lt_pow' (by omega) hb
    omega
  · exact Nat.le_log_of_pow_le (by decide) (Nat.le_add_right _ _)

/-- The formula on a stage, with offset measured from its first index. -/
theorem rationalSpectrumSequence_stage (r : ℚ) (m j : ℕ) (hj : j < 2 ^ m) :
    rationalSpectrumSequence r (spectrumStageStart m + j) =
      if j % spectrumWidth m < spectrumDataWidth r m then
        Nat.testBit (j / spectrumWidth m) (j % spectrumWidth m) else false := by
  have hp : 0 < (2 : ℕ) ^ m := by positivity
  have he : spectrumStageStart m + j + 1 - 2 ^ m = j := by
    unfold spectrumStageStart
    omega
  simp only [rationalSpectrumSequence, spectrum_log_stage m j hj, he, spectrumDataWidth]
  rfl

theorem spectrumWidth_pos (m : ℕ) : 0 < spectrumWidth m := by
  unfold spectrumWidth
  positivity

theorem spectrumWidth_sq_le (m : ℕ) : spectrumWidth m ^ 2 ≤ m + 1 := by
  unfold spectrumWidth
  rw [← pow_mul]
  calc
    2 ^ (Nat.log 2 (m + 1) / 2 * 2) ≤ 2 ^ Nat.log 2 (m + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ m + 1 := Nat.pow_log_le_self 2 (by omega)

theorem spectrumWidth_le (m : ℕ) : spectrumWidth m ≤ m + 1 := by
  have hp := spectrumWidth_pos m
  have hsq := spectrumWidth_sq_le m
  nlinarith

theorem spectrumWidth_large (b m : ℕ) (hm : 2 ^ (2 * b) ≤ m + 1) :
    2 ^ b ≤ spectrumWidth m := by
  unfold spectrumWidth
  have hl : 2 * b ≤ Nat.log 2 (m + 1) := Nat.le_log_of_pow_le (by decide) hm
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Agafonov.FSD
