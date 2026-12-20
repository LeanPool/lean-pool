/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorFourier

/-! # Native Selector Symbol Clock -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι]
namespace Restart
open _root_.C201.AppendixB.Path
variable [Nonempty ι] (R : Recipe ι)

open Complex (I)
variable (θ : CellVector →L[ℝ] ℝ) (l : ℝ)

/-- The weighted cell Fourier exponent with the selector’s Gaussian term. -/
def symbol (s : SelectorCircle) : ℂ :=
  (∑ i, (R.rate s i : ℂ) * amount R θ i) - ((Real.sqrt (2 * R.γ) * l : ℝ) : ℂ) ^ 2 / 2

theorem sym_cont : Continuous (symbol R θ l) :=
  (continuous_finsetSum _ fun i _ =>
        (Complex.continuous_ofReal.comp (continuous_const.mul (R.B.a i).continuous)).mul
          continuous_const).sub
    continuous_const

/-- The selector circle position at the given operational time. -/
def atS (t : ℝ≥0) (z : SelectorState) :=
  (selectorFlow R.γ t z).1

theorem cumul (t : ℝ≥0) (z : SelectorState) :
    costClock R θ l t z = ∫ u in 0..(t : ℝ), symbol R θ l (atS R u.toNNReal z) := by
  have cs : Continuous (fun u : ℝ => atS R u.toNNReal z) :=
    continuous_fst.comp
      ((selectorFlow R.γ).continuous continuous_real_toNNReal continuous_const)
  have e (i : ι) :
    ((clock R t z i : ℝ) : ℂ) = ∫ u in 0..(t : ℝ), (R.rate (atS R u.toNNReal z) i : ℂ) := by
    rw [intervalIntegral.integral_ofReal]
    congr 1
    unfold Recipe.rate
    rw [intervalIntegral.integral_const_mul]
    rfl
  have c (i : ι) :
    Continuous (fun u : ℝ => (R.rate (atS R u.toNNReal z) i : ℂ) * amount R θ i) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul ((R.B.a i).continuous.comp cs))).mul
      continuous_const
  unfold symbol costClock
  rw [intervalIntegral.integral_sub
      ((continuous_finsetSum _ fun i _ => c i).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun i _ => (c i).intervalIntegrable _ _),
    intervalIntegral.integral_const]
  simp_rw [e, intervalIntegral.integral_mul_const]
  simp only [sub_zero, Complex.real_smul]
  ring

theorem char_bound (T : ℝ≥0) : ∃ K : ℝ, ∀ t ≤ T, ∀ x, ‖char R θ l t x‖ ≤ K := by
  obtain ⟨C, h⟩ := (isCompact_range (sym_cont R θ l).norm).bddAbove
  refine ⟨Real.exp (|C| * T), fun t ht x => ?_⟩
  have e : ‖costClock R θ l t x.2.1‖ ≤ |C| * T := by
    rw [cumul]
    refine
      (intervalIntegral.norm_integral_le_of_norm_le_const (C := |C|)
            (fun u _ => (h ⟨_, rfl⟩).trans (le_abs_self C))).trans
        ?_
    simpa [abs_of_nonneg t.coe_nonneg] using
      mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ T from ht) (abs_nonneg C)
  rw [char, Complex.norm_exp, Complex.sub_re, Real.exp_le_exp]
  have hz : (wave θ l (displacement R t x)).re = 0 := by simp [wave]
  rw [hz, zero_sub]
  exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans e)

theorem char_cont : Continuous (Function.uncurry (char R θ l)) := by
  have c (i : ι) : Continuous (fun z : ℝ≥0 × World ι => clock R z.1 z.2.2.1 i) :=
    (continuous_apply i).comp
      ((clock_cont R).comp
        (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have e : Continuous (fun z : ℝ≥0 × World ι => displacement R z.1 z.2) := disp_cont R
  unfold Function.uncurry char wave costClock
  fun_prop

end Restart
end C201.AppendixB.Selector.Common
