/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.BoundedLostMassBranch

/-! # Bounded-d₂, positive exit: the actual regular annulus and coefficients -/

@[expose] public section

noncomputable section
open Matrix Set Filter Finset
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.BoundedPositiveExit
open C153.BoundedLostMass C153.BoundedPhysical C153.FiniteSampleCH C153.ThreeStateC1
open C153.RegularFastSlow C153.RegularTwoState C153.AnnularLogLift

theorem fastExit_nonneg (M : PhysicalThree) : 0 ≤ fastExit M :=
  Finset.sum_nonneg fun i _ => unsignedRate_nonneg M i 0

theorem fastExit_ratio_limit (m : ℕ → PhysicalThree) (M : PhysicalThree)
    (hcols : ColumnLimits m M) :
    Tendsto (fun k => fastExit (m k) / diagonalRate (m k) 0) atTop (𝓝 (fastExit M)) := by
  have h := actualD_ratio_limit m M hcols 1
  simp only [actualD_at_one] at h
  simpa only [Function.comp_def, Complex.div_ofReal_re, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp h

theorem mixed_limit_diagonal_one (m : ℕ → PhysicalThree) (M : PhysicalThree)
    (hcols : ColumnLimits m M)
    (hscale : Tendsto (fun k => diagonalRate (m k) 0) atTop atTop) :
    diagonalRate M 0 = 1 := by
  have hP := actualD_ratio_limit m M hcols (-1)
  simp only [actualD_at_parity] at hP
  have hOne : Tendsto (fun k => (diagonalRate (m k) 0 : ℂ) / (diagonalRate (m k) 0 : ℂ))
      atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_atTop.1 hscale 1] with k hk
    have hp : 0 < diagonalRate (m k) 0 := (by norm_num : (0 : ℝ) < 1).trans_le hk
    exact (div_self (Complex.ofReal_ne_zero.mpr hp.ne')).symm
  exact_mod_cast tendsto_nhds_unique hP hOne

/-- Explicit common regular annulus for the positive limiting escape a. -/
def radius (M : PhysicalThree) : ℝ := Real.log (1+fastExit M)

theorem radius_pos (M : PhysicalThree) (ha : 0 < fastExit M) : 0 < radius M :=
  Real.log_pos (by linarith)

theorem positiveExit_D_re_lower (M : PhysicalThree) (ha : 0 < fastExit M)
    (hd : diagonalRate M 0 = 1) (z : ℂ) (hz : z ∈ annulus (radius M)) :
    fastExit M/2 ≤ (actualD M z).re := by
  let a := fastExit M
  have hp : 0 < 1+a := by dsimp [a]; linarith
  have hrad : Real.exp (radius M) = 1+a := Real.exp_log hp
  have houter : ‖z‖ < 1+a := hz.2.trans_eq hrad
  have hinner : (1+a)⁻¹ < ‖z‖ := by
    simpa only [Real.exp_neg, hrad] using hz.1
  have hrad_inv : ‖z⁻¹‖ ≤ 1+a := by
    have hh := one_div_le_one_div_of_le (inv_pos.mpr hp) hinner.le
    rw [norm_inv]
    simpa only [one_div, inv_inv] using hh
  have hR : -a ≤ 1-z.re := by linarith [(Complex.re_le_norm z).trans houter.le]
  have hRi : -a ≤ 1-(z⁻¹).re := by linarith [(Complex.re_le_norm (z⁻¹)).trans hrad_inv]
  have hPos := M.rates_nonneg 0 0 1
  have hNeg := M.rates_nonneg 0 0 (-1)
  have ha' : 0 ≤ a := ha.le
  have hS : M.rates 0 0 1 + M.rates 0 0 (-1) ≤ 1/2 := by
    change a + 2*(M.rates 0 0 (-1)+M.rates 0 0 1) = 1 at hd
    linarith
  have h₁ := mul_le_mul_of_nonneg_left hR hPos
  have h₂ := mul_le_mul_of_nonneg_left hRi hNeg
  have h₃ := mul_le_mul_of_nonneg_left hS ha'
  have hA : (∑ i ∈ (Finset.univ : Finset (Fin 3)).erase 0, (unsignedRate M i 0 : ℂ)) =
      (a : ℂ) := by
    unfold a fastExit
    rw [Complex.ofReal_sum]
  rw [actual_D_formula, hA]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.one_re, zero_mul, sub_zero]
  change a/2 ≤ a + M.rates 0 0 1 * (1-z.re) + M.rates 0 0 (-1) * (1-(z⁻¹).re)
  nlinarith

theorem positiveExit_D_ne_zero (M : PhysicalThree) (ha : 0 < fastExit M)
    (hd : diagonalRate M 0 = 1) (z : ℂ) (hz : z ∈ annulus (radius M)) :
    actualD M z ≠ 0 := by
  have hp := (half_pos ha).trans_le (positiveExit_D_re_lower M ha hd z hz)
  intro h
  rw [h, Complex.zero_re] at hp
  exact (lt_irrefl 0) hp

/-- The finite slow analytic center uses the normalized fast column times
the unscaled limiting slow-to-fast row. This is an exact identity. -/
theorem physicalChartC_as_outer (M : PhysicalThree) (z : ℂ) :
    physicalChartC M z =
      actualE M z + vecMulVec (physicalChartU M z) (actualV M z) := by
  ext i j
  simp only [physicalChartC, correctedCenter, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, physicalChartU, normalized, div_eq_mul_inv]
  ring

theorem posU_analyticAt (M : PhysicalThree) (z : ℂ) (hz : z ≠ 0) (hd : actualD M z ≠ 0)
    (i : Fin 2) : AnalyticAt ℂ (fun v => physicalChartU M v i) z :=
  (tilted_entry_analyticAt M hz i.succ 0).div ((tilted_entry_analyticAt M hz 0 0).neg) hd

theorem posC_analyticAt (M : PhysicalThree) (z : ℂ) (hz : z ≠ 0) (hd : actualD M z ≠ 0)
    (i j : Fin 2) : AnalyticAt ℂ (fun v => physicalChartC M v i j) z := by
  simpa only [physicalChartC_as_outer, Matrix.add_apply, vecMulVec_apply, actualE, actualV] using
    (tilted_entry_analyticAt M hz i.succ j.succ).fun_add
      ((posU_analyticAt M z hz hd i).fun_mul (tilted_entry_analyticAt M hz 0 j.succ))

end C153.BoundedPositiveExit
