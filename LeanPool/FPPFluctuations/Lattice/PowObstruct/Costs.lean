/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
import LeanPool.FPPFluctuations.Lattice.PowGain.Costs
import LeanPool.FPPFluctuations.Lattice.PowPinCore.Huber
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Finiteness of pinned costs and their lag-mass estimate (power.tex, line 540). -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance

theorem pow_obstruct_pin_integrable_and_finite
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ {n : ℕ}, 2 ≤ n → ∀ {t p lam : ℝ}, |p| + |lam| ≤ μ.val (pt2 0 1) - κ →
      (∀ k a : ℤ, Integrable (fun ω => (powPinCost μ n t p lam k a ω).toReal) P) ∧
      ∀ᵐ ω ∂P, ∀ k a : ℤ, ∃ z : ℝ, powPinCost μ n t p lam k a ω = z := by
  let kNN : ℝ≥0 := ⟨κ, hκ.le⟩
  have hkNN : 0 < kNN := hκ
  obtain ⟨C, c, hC, hc, hpin⟩ :=
    pow_ae_terminalMin_attained_of_atom_lt_half F hexp hzero P hP μ hμ kNN hkNN
  intro n hn t p lam hgap
  let f (k a y : ℤ) := -(n * slopeCost μ t) - p * ((y : ℝ) - k - n * t) + lam * |(y : ℝ) - a|
  have hcore (k a : ℤ) := hpin n hn (f k a) (by
    intro x y
    exact (pow_gain_pin_lipschitz μ n t p lam k a x y).trans
      (mul_le_mul_of_nonneg_right hgap (abs_nonneg _))) k
  refine ⟨fun k a => pow_gain_termCost_integrable P (f k a) k hC hc ?_, ?_⟩
  · intro u hu
    exact (measure_mono (fun _ hw => Or.inl hw)).trans ((hcore k a).2.2 u hu)
  · refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun a => ?_
    filter_upwards [(hcore k a).2.1] with ω ⟨y, hy⟩
    exact ⟨_, hy⟩

theorem pow_obstruct_clipped_abs_le {H : ℝ} (hH : 0 ≤ H) (s : ℝ) :
    |powClippedSlope H s| ≤ H := by
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem pow_obstruct_clipped_mono (H : ℝ) : Monotone (powClippedSlope H) :=
  fun _ _ hab => max_le_max le_rfl (min_le_min hab le_rfl)

theorem pow_obstruct_huber_abs_le {H : ℝ} (hH : 0 ≤ H) (s : ℝ) :
    |powHuber H s| ≤ H * |s| := by
  simpa only [powHuber, Real.norm_eq_abs, sub_zero] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := s) (f := powClippedSlope H)
      (fun x _ => by simpa only [Real.norm_eq_abs] using pow_obstruct_clipped_abs_le hH x))

theorem pow_obstruct_huber_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : Integrable X P) {H : ℝ} (hH : 0 ≤ H) :
    Integrable (fun ω => powHuber H (X ω)) P := by
  have hclip : Continuous (powClippedSlope H) := continuous_const.max (continuous_id.min
    continuous_const)
  have hc : Continuous (powHuber H) :=
    intervalIntegral.continuous_primitive (fun a b => hclip.intervalIntegrable a b) 0
  apply (hX.norm.const_mul H).mono' (hc.measurable.comp_aemeasurable
    hX.aemeasurable).aestronglyMeasurable
  filter_upwards [] with ω
  simpa only [Real.norm_eq_abs, Function.comp_apply] using pow_obstruct_huber_abs_le hH (X ω)

theorem pow_obstruct_mass_of_exception {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} {D : ℝ} (hX : AEMeasurable X P)
    {B : Set Ω} (hB : P B ≤ (1 / 4 : ℝ≥0∞))
    (hdom : ∀ᵐ ω ∂P, ω ∉ B → |X ω| ≤ D) :
    (3 / 4 : ℝ≥0∞) ≤ P {ω | |X ω| ≤ D} := by
  let A : Set Ω := {ω | |X ω| ≤ D}
  have hAc : P Aᶜ ≤ 1 / 4 := by
    refine (measure_mono_ae ?_).trans hB
    filter_upwards [hdom] with ω hω hmem
    change ¬ |X ω| ≤ D at hmem
    exact not_not.mp (mt hω hmem)
  have hA : NullMeasurableSet A P :=
    (continuous_abs.measurable.comp_aemeasurable hX).nullMeasurable measurableSet_Iic
  have htotal : P A + P Aᶜ = 1 := by rw [measure_add_measure_compl₀ hA, measure_univ]
  by_contra! h
  have hh : P A + P Aᶜ < (3 / 4 : ℝ≥0∞) + 1 / 4 :=
    ENNReal.add_lt_add_of_lt_of_le (by finiteness) h hAc
  have hsum : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
    calc
      _ = ENNReal.ofReal (3 / 4 : ℝ) + ENNReal.ofReal (1 / 4 : ℝ) := by
        norm_num [ENNReal.ofReal_div_of_pos]
      _ = 1 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [htotal, hsum] at hh
  exact (lt_irrefl _) hh

/-- Markov's inequality, with the slack required by the gain theorem. -/
theorem pow_obstruct_lag_mass {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X V : Ω → ℝ} {H : ℝ}
    (hX : AEMeasurable X P) (hV : Integrable V P) (hV₀ : 0 ≤ᵐ[P] V)
    (hdom : ∀ᵐ ω ∂P, |X ω| ≤ V ω) (hH : 10 ≤ H)
    (hmean : (∫ ω, V ω ∂P) ≤ (H - 3) / 4) :
    (3 / 4 : ℝ≥0∞) ≤ P {ω | |X ω| ≤ H - 3} := by
  let B : Set Ω := {ω | H - 3 ≤ V ω}
  have hB := mul_meas_ge_le_integral_of_nonneg hV₀ hV (H - 3)
  have hε : 0 < H - 3 := by linarith only [hH]
  have hBr : P.real B ≤ 1 / 4 := by
    change (H - 3) * P.real B ≤ _ at hB
    exact le_of_mul_le_mul_left (hB.trans (hmean.trans_eq (by ring))) hε
  have hb : P B ≤ (1 / 4 : ℝ≥0∞) := by
    have hh := ENNReal.ofReal_le_ofReal hBr
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P B)] at hh
    exact hh.trans_eq (by norm_num [ENNReal.ofReal_div_of_pos])
  apply pow_obstruct_mass_of_exception P hX hb
  filter_upwards [hdom] with ω hω hmem
  exact hω.trans (lt_of_not_ge hmem).le

end FPPLattice
