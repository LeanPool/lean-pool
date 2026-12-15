/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149MovingRateFrameCompact

/-! Literal additive-floor spectral rates for the moving crossed model. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE44.PhysicalRateFrame
open C149.ClippedInputCost

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- An arbitrary positive semidefinite physical block below the identity has
all its exact additive-floor eigenvalue rates in a time-uniform compact
interval. The small negative allowance accounts for the additive floor. -/
theorem additive_floor_eigen_rate_bounds
    {A : Matrix H H ℂ} (hA : A.PosSemidef) (hA1 : A ≤ 1)
    {b T : ℝ} (hb : 0 ≤ b) (hT : 1 ≤ T) (i : H) :
    let _B := additiveFloor A b T
    let hB := additive_floor_posDef hA b T
    (-Real.log 2 ≤ -Real.log (hB.isHermitian.eigenvalues i) / T ∧
      -Real.log (hB.isHermitian.eigenvalues i) / T ≤ b) := by
  dsimp only
  let δ : ℝ := Real.exp (-b*T)
  let B : Matrix H H ℂ := additiveFloor A b T
  let hB : B.PosDef := additive_floor_posDef hA b T
  have hTp : 0 < T := by linarith
  have hδpos : 0 < δ := Real.exp_pos _
  have hδle : δ ≤ 1 := by
    change Real.exp (-b*T) ≤ 1
    apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg hb hTp.le]
  have hB_lo : δ • (1 : Matrix H H ℂ) ≤ B := by
    simpa only [B, additiveFloor, δ] using
      (le_add_of_nonneg_left hA.nonneg :
        Real.exp (-b*T) • (1 : Matrix H H ℂ) ≤
          A + Real.exp (-b*T) • (1 : Matrix H H ℂ))
  have hB_hi : B ≤ (2:ℝ) • (1 : Matrix H H ℂ) := by
    have hs : δ • (1 : Matrix H H ℂ) ≤ (1:ℝ) • (1 : Matrix H H ℂ) :=
      smul_le_smul_of_nonneg_right hδle Matrix.PosSemidef.one.nonneg
    calc
      B = A + δ • (1 : Matrix H H ℂ) := rfl
      _ ≤ 1 + (1:ℝ) • (1 : Matrix H H ℂ) := add_le_add hA1 hs
      _ = (2:ℝ) • (1 : Matrix H H ℂ) := by module
  have heiglo : δ ≤ hB.isHermitian.eigenvalues i := by
    have hm := (algebraMap_le_iff_le_spectrum (a := B)
      hB.isHermitian.isSelfAdjoint).mp
      (by simpa only [Algebra.algebraMap_eq_smul_one] using hB_lo)
    exact hm _ (hB.isHermitian.eigenvalues_mem_spectrum_real i)
  have heighi : hB.isHermitian.eigenvalues i ≤ 2 := by
    have hm := (le_algebraMap_iff_spectrum_le (a := B)
      hB.isHermitian.isSelfAdjoint).mp
      (by simpa only [Algebra.algebraMap_eq_smul_one] using hB_hi)
    exact hm _ (hB.isHermitian.eigenvalues_mem_spectrum_real i)
  have hloglo : -b*T ≤ Real.log (hB.isHermitian.eigenvalues i) := by
    simpa only [δ, Real.log_exp] using Real.log_le_log hδpos heiglo
  have hloghi : Real.log (hB.isHermitian.eigenvalues i) ≤ Real.log 2 :=
    Real.log_le_log (hB.eigenvalues_pos i) heighi
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  constructor
  · apply (le_div_iff₀ hTp).2
    nlinarith
  · apply (div_le_iff₀ hTp).2
    nlinarith

end C149.DRE44.PhysicalRateFrame
