/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE43ThresholdSupport

/-!
# The fixed early - input slope

The sharp partial - frame overlap products give the fixed slope `b`.
The overlap - cap inequality applies to partial frames.
-/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.DRE40EarlyB
open C003B.BlockGap C149.DRE43ThresholdSupport
open C149.TwoEigenvalueBonus C149.TwoEigenvalueGeometricWrapper
open C149.DRE43Completion C149.DRE43GramCompression

variable {k I J : Type*} [Fintype k] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- At any certified overlap cap, positive comparison blocks cannot exceed
the sharp diagonal inverse - dual Gram coefficient. This handles genuinely
noncommuting, non - block - diagonal physical comparisons. -/
theorem comparisonMass_le_of_overlap_cap
    (C₀ C₁ : Matrix k k ℂ) (c r : ℝ)
    (U : Matrix k I ℂ) (W : Matrix k J ℂ)
    (hc : c ^ 2 < 1) (hd : 0 < 1 - c ^ 2 * r ^ 2)
    (hS₀ : (Uᴴ * W) * (Uᴴ * W)ᴴ ≤ r ^ 2 • (1 : Matrix I I ℂ))
    (hS₁ : (Uᴴ * W)ᴴ * (Uᴴ * W) ≤ r ^ 2 • (1 : Matrix J J ℂ))
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef) :
    comparisonMass C₀ C₁ c U W ≤
      ((1 - c ^ 2) / (1 - c ^ 2 * r ^ 2)) * (mass C₀ U + mass C₁ W) := by
  classical
  let B : ℝ := (1 - c ^ 2) / (1 - c ^ 2 * r ^ 2)
  have hbon := (bonus_bounds_and_commutation
    (0 : Matrix I I ℂ) (0 : Matrix J J ℂ) (Uᴴ * W) c r
    hc hd hS₀ hS₁ (by simp) (by simp)).2.1
  have hdiff :
      (B • (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ) -
        labelPinch ((dualGram c (Uᴴ * W))⁻¹)).PosSemidef := by
    have hh := Matrix.le_iff.mp hbon
    change ((B - (1 - c ^ 2)) • (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ) -
      (labelPinch ((dualGram c (Uᴴ * W))⁻¹) -
        (1 - c ^ 2) • (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ))).PosSemidef at hh
    convert hh using 1
    module
  have hweight : (comparisonWeight C₀ C₁ U W).PosSemidef := by
    exact block_diagonal_posSemidef _ _
      (hC₀.conjTranspose_mul_mul_same U)
      (hC₁.conjTranspose_mul_mul_same W)
  have ht := rTr_mul_nonneg hweight hdiff
  have hpinch :
      rTr (comparisonWeight C₀ C₁ U W *
        labelPinch ((dualGram c (Uᴴ * W))⁻¹)) =
        comparisonMass C₀ C₁ c U W := by
    change rTr (fromBlocks (Uᴴ * C₀ * U) 0 0 (Wᴴ * C₁ * W) *
      labelPinch ((dualGram c (Uᴴ * W))⁻¹)) =
        rTr (fromBlocks (Uᴴ * C₀ * U) 0 0 (Wᴴ * C₁ * W) *
          ((dualGram c (Uᴴ * W))⁻¹))
    exact trace_labelPinch (Uᴴ * C₀ * U) (Wᴴ * C₁ * W)
      ((dualGram c (Uᴴ * W))⁻¹)
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    rTr_sub, rTr_smul] at ht
  rw [hpinch, comparisonWeight_trace] at ht
  dsimp [B] at ht
  linarith

/-- Fixed C149 controls, arbitrary positive number of repeated helper modes,
arbitrary partial complex frames, and arbitrary PSD comparison blocks. This is
the exact `lambda = b = 75 / 91` mass inequality in DRE40 Lemma 40.6; no full
weighted - complement or comparison block - diagonality premise is added. -/
theorem repeatedHelper_comparisonMass_le_early_b
    (N : ℕ) (hN : 0 < N)
    (C₀ C₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (U : Matrix (Fin N ⊕ Fin N) I ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1)
    (hCross : Uᴴ * repeatedHelper N (4 / 5) (1 / 5) * W = 0)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef) :
    comparisonMass C₀ C₁ (1 / 2) U W ≤
      (75 / 91 : ℝ) * (mass C₀ U + mass C₁ W) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum : (4 / 5 : ℝ) / (N : ℝ) + (1 / 5 : ℝ) / (N : ℝ) ≠ 0 := by positivity
  have hratio :
      (((4 / 5 : ℝ) / (N : ℝ) - (1 / 5 : ℝ) / (N : ℝ)) /
        ((4 / 5 : ℝ) / (N : ℝ) + (1 / 5 : ℝ) / (N : ℝ))) = 3 / 5 := by
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    field_simp
    ring
  have hτ := (repeatedHelper_posDef N hN (4 / 5) (1 / 5)
    (by norm_num) (by norm_num)).isHermitian
  have horders := overlap_orders (repeatedHelper N (4 / 5) (1 / 5))
    U W ((1 / 5) / (N : ℝ)) ((4 / 5) / (N : ℝ)) hsum hτ hU hW hCross
    (repeatedHelper_quadratic N (4 / 5) (1 / 5))
  have hcap :
      (Uᴴ * W) * (Uᴴ * W)ᴴ ≤ (3 / 5 : ℝ) ^ 2 • (1 : Matrix I I ℂ) ∧
      (Uᴴ * W)ᴴ * (Uᴴ * W) ≤ (3 / 5 : ℝ) ^ 2 • (1 : Matrix J J ℂ) := by
    simpa only [hratio] using horders
  have hbase := comparisonMass_le_of_overlap_cap C₀ C₁ (1 / 2) (3 / 5)
    U W (by norm_num) (by norm_num) hcap.1 hcap.2 hC₀ hC₁
  have hB : ((1 - (1 / 2 : ℝ) ^ 2) / (1 - (1 / 2 : ℝ) ^ 2 * (3 / 5 : ℝ) ^ 2)) = 75 / 91 := by
    norm_num
  simpa only [hB] using hbase

/-- Literal fixed - control DRE40 (40.16) at `lambda = b = 75 / 91`.
The right side is `Phi(b) = 0`; this theorem does not define or assert the
remaining `Phi(lambda)` family. The comparison sum is kept as a source premise
even though the sharper mass estimate above does not need it. -/
theorem pointwise_dre40_16_at_early_b
    (N : ℕ) (hN : 0 < N)
    (C₀ C₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (_hCsum : C₀ + C₁ = repeatedHelper N (4 / 5) (1 / 5))
    (U : Matrix (Fin N ⊕ Fin N) I ℂ)
    (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1)
    (hCross : Uᴴ * repeatedHelper N (4 / 5) (1 / 5) * W = 0) :
    1 * (comparisonMass C₀ C₁ (1 / 2) U W -
      (75 / 91 : ℝ) * (mass C₀ U + mass C₁ W)) +
      (2 - 1) * max 0 (1 - (1 / 2 : ℝ) ^ 2 - (75 / 91)) * mass C₀ U ≤ 0 := by
  have h := repeatedHelper_comparisonMass_le_early_b N hN C₀ C₁ U W
    hU hW hCross hC₀ hC₁
  have hlate : max (0 : ℝ) (1 - (1 / 2 : ℝ) ^ 2 - (75 / 91)) = 0 := by norm_num
  have hsub : comparisonMass C₀ C₁ (1 / 2) U W -
      (75 / 91 : ℝ) * (mass C₀ U + mass C₁ W) ≤ 0 := sub_nonpos.mpr h
  rw [hlate]
  norm_num at *
  linarith

end C149.DRE40EarlyB
