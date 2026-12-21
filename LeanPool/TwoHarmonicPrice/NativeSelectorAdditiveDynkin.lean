/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeComplexCompensator
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Native Selector Additive Dynkin -/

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

open ComplexCompensator

omit [Fintype ι] [Nonempty ι] in
theorem exp_area (a : Proc (World ι)) (t : ℝ≥0) (x : World ι) (ca : Continuous (a · x)) :
    area (fun s y => Complex.exp (area a s y) * a s y) t x = Complex.exp (area a t x) - 1 := by
  let f := fun u : ℝ => a u.toNNReal x
  let F := fun u : ℝ => ∫ r in (0 : ℝ)..u, f r
  have c : Continuous f := ca.comp continuous_real_toNNReal
  have d (s : ℝ) : HasDerivAt F (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  have C : Continuous F := continuous_iff_continuousAt.mpr fun u => (d u).continuousAt
  refine Eq.trans (b := ∫ s in (0 : ℝ)..(t : ℝ), Complex.exp (F s) * f s) ?_ ?_
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.coe_nonneg] at hu
    simp only [area, F, f, Real.coe_toNNReal _ hu.1]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => (d s).cexp)
        ((C.cexp.mul c).intervalIntegrable _ _)]
    simp [area, F, f]

theorem char_nonpos (t : ℝ≥0) (z : SelectorState) : (costClock R θ l t z).re ≤ 0 := by
  unfold costClock
  simp only [Complex.sub_re, Complex.re_sum]
  apply sub_nonpos.mpr
  apply le_trans (b := (0 : ℝ))
  · apply Finset.sum_nonpos
    intro i _
    simp only [amount, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.sub_re, Complex.I_re, Complex.I_im, mul_zero, Complex.re_sum,
      ← Complex.ofReal_pow, Complex.div_ofNat_re, zero_sub]
    exact
      mul_nonpos_of_nonneg_of_nonpos (clock R t z i).coe_nonneg
        (neg_nonpos.mpr (Finset.sum_nonneg fun j _ => by positivity))
  · simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.div_ofNat_re,
      Complex.ofReal_re]
    positivity

/-- Evaluates the complex character of the physical displacement. -/
def Y (t : ℝ≥0) (x : World ι) :=
  Complex.exp (wave θ l (move R t x))
/-- Evaluates the character's generator multiplier at the current physical position. -/
def a (t : ℝ≥0) (x : World ι) :=
  phi R θ l (location R t x)

theorem a_cont (x : World ι) : Continuous (a R θ l · x) := by
  have co : Continuous (origin (ι := ι)) :=
    continuous_fst.prodMk (continuous_fst.comp (continuous_fst.comp continuous_snd))
  exact
    (phi_cont R θ l).comp (co.comp ((process R).continuous continuous_id continuous_const))

theorem a_ad (t : ℝ≥0) : Measurable[filtration R t] (a R θ l t) := by
  have m : Measurable R.π :=
    Finset.measurable_sum _ fun i _ =>
      (measurable_const.mul ((R.B.a i).continuous.measurable.comp measurable_snd)).mul
        ((R.D.d i).continuous.measurable.comp measurable_fst)
  exact ((m.comp (loc_ad R t)).inv.smul ((sym_cont R θ l).measurable.comp (loc_ad R t).snd))

theorem τ_cont (x : World ι) : Continuous (fun t => τ R t x) :=
  (inverseTime_continuous (op R) (speed R) (mul_pos R.B.hp R.B.hl)
        (fun z => R.B.density_lower ((R.γ, R.p), z))).comp
    (f := fun t : ℝ≥0 => (t, x)) (continuous_id.prodMk continuous_const)

theorem additive (h : IsProbabilityMeasure R.ν) :
    Martingale
      (fun t x =>
        Y R θ l t x -
          ∫ u in (0 : ℝ)..(t : ℝ), Y R θ l u.toNNReal x * phi R θ l (location R u.toNNReal x))
      (filtration R) R.ν := by
  let M (t : ℝ≥0) (x : World ι) := char R θ l (τ R t x) x
  let b := fun t x => Complex.exp (area (a R θ l) t x) * a R θ l t x
  have m : Martingale M (filtration R) R.ν := timed_mg R θ l h
  have mc (x : World ι) : Continuous (M · x) := by
    have u : Continuous (fun t => τ R t x) := τ_cont R x
    exact (char_cont R θ l).comp (f := fun t => (τ R t x, x)) (u.prodMk continuous_const)
  have ex (t : ℝ≥0) (x : World ι) : area (a R θ l) t x = costClock R θ l (τ R t x) x.2.1 :=
    (physical_compensation R θ l t x).symm
  have e (t : ℝ≥0) (x : World ι) : Complex.exp (area (a R θ l) t x) * M t x = Y R θ l t x := by
    unfold M
    rw [ex, char, ← Complex.exp_add, add_sub_cancel]
    rfl
  have ne (t : ℝ≥0) (x : World ι) : M t x ≠ 0 := Complex.exp_ne_zero _
  have iden (t : ℝ≥0) (x : World ι) :
    Complex.exp (area (a R θ l) t x) = Y R θ l t x / M t x := (eq_div_iff (ne t x)).2 (e t x)
  have bm (t) : StronglyMeasurable[filtration R t] (b t) := by
    have y : Measurable[filtration R t] (Y R θ l t) := by
      have u := move_ad R t
      unfold Y wave
      fun_prop
    simp only [b, iden]
    exact ((y.div (m.stronglyMeasurable t).measurable).mul (a_ad R θ l t)).stronglyMeasurable
  have bc (x) : Continuous (b · x) := by
    have u : Continuous (fun t => move R t x) :=
      (disp_cont R).comp (f := fun t => (τ R t x, x)) ((τ_cont R x).prodMk continuous_const)
    have y : Continuous (Y R θ l · x) := by unfold Y wave; fun_prop
    simp only [b, iden]
    exact (y.div (mc x) (fun t => ne t x)).mul (a_cont R θ l x)
  obtain ⟨K, hK⟩ := (isCompact_range (phi_cont R θ l).norm).bddAbove
  have bound (t x) : ‖b t x‖ ≤ |K| := by
    unfold b
    rw [norm_mul, Complex.norm_exp, ex]
    exact
      (mul_le_of_le_one_left (norm_nonneg _)
            (Real.exp_le_one_iff.mpr (char_nonpos R θ l _ _))).trans
        ((hK ⟨location R t x, rfl⟩).trans (le_abs_self K))
  have k := m.add (drift_correction m mc bm bc (abs_nonneg K) bound)
  convert k using 1
  funext t x
  have g :
    area (b * M) t x =
      ∫ u in (0 : ℝ)..(t : ℝ), Y R θ l u.toNNReal x * phi R θ l (location R u.toNNReal x) := by
    apply intervalIntegral.integral_congr
    intro u _
    simp only [Pi.mul_apply, b]
    rw [mul_right_comm, e]
    rfl
  simp only [Pi.add_apply, g,
    show area b t x = _ from exp_area (a R θ l) t x (a_cont R θ l x), sub_mul, e, one_mul]
  ring
end Restart
end C201.AppendixB.Selector.Common
