/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.NashRow
public import LeanPool.LiYau.Nash.Exponential
public import LeanPool.LiYau.Form.WeightedGradient
public import LeanPool.LiYau.Form.ExteriorHeat

/-! # Weighted L² estimates for the row and its test multiplier -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (J : HeatNash h R c 1)
include hc Dbl J
open ShortTimeKernel

omit K m Dbl J in
theorem double_growth : 1 ≤ 2*growthRate c := by linarith [growthRate_one hc]

/-- The Nash constant bounding the kernel row norm under volume doubling. -/
def rowNormCost (hc : 1 ≤ c) := nashCost hc zero_le_one (double_growth hc)

omit K m Dbl J in
theorem rowNormCost_pos : 0 < rowNormCost hc :=
  nashCost_pos hc zero_le_one (double_growth hc)

theorem nash_norm (hr : 0 < r) (j : r ≤ R) (o : X) :
    ‖K.row (r^2) o‖^2 ≤ rowNormCost hc / (μ (ball o r)).toReal := by
  obtain ⟨i,u⟩ := K.nash_row_from_heat h d m hc Dbl zero_le_one (double_growth hc) J hr j o
  have t := pow_pos hr 2
  rw [← (sq_L2 (K.row (r^2) o) (K.row_ae t o)).2]
  have g : 0 < growthRate c := by linarith [growthRate_one hc]
  exact (integral_mono (K.square t o) i fun x =>
    le_mul_of_one_le_left (sq_nonneg _) (one_le_exp (by positivity))).trans u

theorem nash_norm_half (hr : 0 < r) (j : r ≤ R) (o : X) :
    ‖K.row ((r/2)^2) o‖^2 ≤ c*rowNormCost hc / (μ (ball o r)).toReal := by
  let G := K.intrinsicShort h d m
  have e := (half_le_self hr.le).trans j
  have b := G.volume_double hc Dbl (half_pos hr) e o
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at b
  refine (K.nash_norm h d m hc Dbl J (half_pos hr) e o).trans ?_
  erw [div_le_div_iff₀ (G.V_pos o (half_pos hr)) (G.V_pos o hr),mul_comm c,mul_assoc]
  exact mul_le_mul_of_nonneg_left b (rowNormCost_pos hc).le

theorem nash_test_norm (hr : 0 < r) (j : r ≤ R) (o : X) {φ : X → ℝ} (e : ∀ x, φ x ≤ dist x o)
    (b : ⇑(D.j a) =ᵐ[μ] fun x => daviesWeight (growthRate c / r) φ x * p (r ^ 2) o x) :
    ‖D.j a‖^2 ≤ rowNormCost hc / (μ (ball o r)).toReal := by
  obtain ⟨i,u⟩ := K.nash_row_from_heat h d m hc Dbl zero_le_one (double_growth hc) J hr j o
  obtain ⟨k,q⟩ := sq_L2 (D.j a) b
  rw [← q]
  have g : 0 < growthRate c := by linarith [growthRate_one hc]
  refine (integral_mono k i ?_).trans u
  intro x
  dsimp only
  rw [mul_pow,daviesWeight,sq (exp _),← exp_add]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [exp_le_exp,← two_mul,← mul_assoc,← mul_div_assoc]
  gcongr
  exact e x

end Kernel
end
end LiYau.FormData.IsDirichlet
