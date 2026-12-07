/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.TypicalWordMass

/-!
# Parameters for a finite painting stage

This module packages the block length, macroblock scale, and lower bound on the
number of macroblocks used in the finite stage-painting argument of Kamae
(1973), Section 3.4.  The parameters are chosen in the order prescribed there:
first the typical block length, then the number of blocks in a macroblock, and
finally a sufficiently large number of macroblocks.
-/

@[expose] public section



namespace Agafonov.Kamae1973

/-- Numerical parameters for one finite painting stage in Kamae (1973),
Section 3.4. -/
structure PaintingParameters {b : ℕ}
    (P : LetterDistribution b) (R : ℕ) (β : ℝ) where
  /-- Length of a block within a painted macroblock. -/
  blockLength : ℕ
  /-- Number of blocks in each painted macroblock. -/
  blocksPerMacro : ℕ
  /-- Total length of a macroblock. -/
  macroLength : ℕ
  /-- Minimum number of complete macroblocks in the chosen stage. -/
  minMacroblocks : ℕ
  one_le_blockLength : 1 ≤ blockLength
  resolution_le : R ≤ blockLength
  two_le_blocksPerMacro : 2 ≤ blocksPerMacro
  macro_eq : macroLength = blocksPerMacro * blockLength
  reciprocal_blocks_le : 1 / (blocksPerMacro : ℝ) ≤ β
  edge_le :
    ((R - 1 : ℕ) : ℝ) / (blockLength : ℝ) ≤ β
  typical_mass :
    1 - β ≤ typicalWordMass P blockLength R β
  concentration_budget :
    (2 : ℝ) ^ (3 * blockLength) <
      4 * (minMacroblocks : ℝ) * β ^ 2
  rounding_budget :
    2 * (2 : ℝ) ^ blockLength * (b : ℝ) ^ blockLength ≤
      β * (minMacroblocks : ℝ) *
        ((blocksPerMacro - 1 : ℕ) : ℝ)

/-- Archimedean choice of the macroblock width in the parameter step of
Kamae (1973), Section 3.4. -/
private theorem exists_blocksPerMacro
    {β : ℝ} (hβ : 0 < β) :
    ∃ Q : ℕ, 2 ≤ Q ∧ 1 / (Q : ℝ) ≤ β := by
  obtain ⟨Q, hQ⟩ :=
    exists_nat_gt (max (2 : ℝ) (1 / β))
  have hTwoReal : (2 : ℝ) < (Q : ℝ) :=
    (le_max_left (2 : ℝ) (1 / β)).trans_lt hQ
  have hInvReal : 1 / β < (Q : ℝ) :=
    (le_max_right (2 : ℝ) (1 / β)).trans_lt hQ
  have hTwoNat : 2 ≤ Q := by
    exact (Nat.cast_lt.mp hTwoReal).le
  have hQpos : (0 : ℝ) < (Q : ℝ) := by
    exact Nat.cast_pos.mpr (by omega)
  have hOneLt : (1 : ℝ) < (Q : ℝ) * β :=
    (div_lt_iff₀ hβ).mp hInvReal
  have hOneLe : (1 : ℝ) ≤ β * (Q : ℝ) := by
    rw [mul_comm]
    exact hOneLt.le
  exact ⟨Q, hTwoNat, (div_le_iff₀ hQpos).2 hOneLe⟩

/-- One natural scale can simultaneously dominate two real thresholds after
multiplication by positive factors.  This is the final Archimedean choice in
the parameter step of Kamae (1973), Section 3.4. -/
private theorem exists_minMacroblocks
    (A B c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ H : ℕ, A < (H : ℝ) * c ∧ B ≤ (H : ℝ) * d := by
  obtain ⟨H, hH⟩ :=
    exists_nat_gt (max (A / c) (B / d))
  have hAquot : A / c < (H : ℝ) :=
    (le_max_left (A / c) (B / d)).trans_lt hH
  have hBquot : B / d < (H : ℝ) :=
    (le_max_right (A / c) (B / d)).trans_lt hH
  have hAmul : A < (H : ℝ) * c :=
    (div_lt_iff₀ hc).mp hAquot
  have hBmul : B < (H : ℝ) * d :=
    (div_lt_iff₀ hd).mp hBquot
  exact ⟨H, hAmul, hBmul.le⟩

/-- The block length, macroblock width, and minimum macroblock count required
by the parameter choice in Kamae (1973), Section 3.4, exist for every positive
sufficiently small tolerance. -/
theorem exists_paintingParameters {b : ℕ}
    (P : LetterDistribution b) (R : ℕ) (hR : 1 ≤ R)
    (β : ℝ) (hβ : 0 < β) (hβsmall : β ≤ 1 / 16) :
    Nonempty (PaintingParameters P R β) := by
  have hβone : β < 1 := by
    linarith
  obtain ⟨L, hLone, hRL, hLpos, hedge, hmass⟩ :=
    exists_large_typical_length P R hR β hβ hβone 1
  obtain ⟨Q, hQtwo, hreciprocal⟩ :=
    exists_blocksPerMacro hβ
  have hQsubNat : 0 < Q - 1 := by
    omega
  have hQsubReal : (0 : ℝ) < ((Q - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr hQsubNat
  have hconcentrationFactor : 0 < (4 : ℝ) * β ^ 2 := by
    have hFour : (0 : ℝ) < 4 := by
      linarith
    exact mul_pos hFour (pow_pos hβ 2)
  have hroundingFactor :
      0 < β * ((Q - 1 : ℕ) : ℝ) :=
    mul_pos hβ hQsubReal
  obtain ⟨H, hconcentration, hrounding⟩ :=
    exists_minMacroblocks
      ((2 : ℝ) ^ (3 * L))
      (2 * (2 : ℝ) ^ L * (b : ℝ) ^ L)
      (4 * β ^ 2)
      (β * ((Q - 1 : ℕ) : ℝ))
      hconcentrationFactor hroundingFactor
  refine ⟨
    { blockLength := L
      blocksPerMacro := Q
      macroLength := Q * L
      minMacroblocks := H
      one_le_blockLength := hLone
      resolution_le := hRL
      two_le_blocksPerMacro := hQtwo
      macro_eq := rfl
      reciprocal_blocks_le := hreciprocal
      edge_le := hedge
      typical_mass := hmass
      concentration_budget := ?_
      rounding_budget := ?_ }⟩
  · calc
      (2 : ℝ) ^ (3 * L) <
          (H : ℝ) * (4 * β ^ 2) := hconcentration
      _ = 4 * (H : ℝ) * β ^ 2 := by
        ring
  · calc
      2 * (2 : ℝ) ^ L * (b : ℝ) ^ L ≤
          (H : ℝ) * (β * ((Q - 1 : ℕ) : ℝ)) := hrounding
      _ = β * (H : ℝ) * ((Q - 1 : ℕ) : ℝ) := by
        ring

end Agafonov.Kamae1973
