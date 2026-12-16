/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.HarrisInequality
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Harris–FKG for planar lattice configurations with arbitrary i.i.d. weights. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory Set
open scoped NNReal ENNReal

private theorem fkg_measure_mul_le_inter_real {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    {A B : Set (Config 1)} (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) :
    P.real A * P.real B ≤ P.real (A ∩ B) := by
  rw [CurvatureVariance.Infra.FPP.IsIIDWeights.eq_infinitePi hP]
  exact AhlbergHoffman.Strict.Percolation.infinitePi_harris (fun _ : Edge 1 => F)
    hA hB hAm hBm

private theorem fkg_measure_mul_le_inter_real_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (A B : Set Ω) :
    P.real A * P.real B ≤ P.real (A ∩ B) ↔ P A * P B ≤ P (A ∩ B) := by
  simpa only [Measure.real, ENNReal.toReal_mul] using
    (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top P A) (measure_ne_top P B))
      (measure_ne_top P (A ∩ B)))

/-- **Harris–FKG** for i.i.d. weights (any law, atoms allowed): increasing events are positively
correlated.
-/
theorem measure_mul_measure_le_measure_inter_of_isUpperSet {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    {A B : Set (Config 1)} (hA : IsUpperSet A) (hB : IsUpperSet B) (hAm : MeasurableSet A)
    (hBm : MeasurableSet B) : P A * P B ≤ P (A ∩ B) := by
  let _ : IsProbabilityMeasure P := CurvatureVariance.Infra.FPP.IsIIDWeights.isProbabilityMeasure hP
  exact (fkg_measure_mul_le_inter_real_iff P A B).mp (fkg_measure_mul_le_inter_real hP hA hB hAm
    hBm)

private theorem fkg_real_inter_add_inter_compl {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.real (A ∩ B) + P.real (A ∩ Bᶜ) = P.real A := by
  have hd : Disjoint (A ∩ B) (A ∩ Bᶜ) :=
    disjoint_compl_right.mono inter_subset_right inter_subset_right
  rw [← measureReal_union hd (hA.inter hB.compl), ← inter_union_distrib_left,
    union_compl_self, inter_univ]

private theorem fkg_real_inter_le_mul_of_isUpperSet_of_isLowerSet {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    {A B : Set (Config 1)} (hA : IsUpperSet A) (hB : IsLowerSet B)
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) :
    P.real (A ∩ B) ≤ P.real A * P.real B := by
  let _ : IsProbabilityMeasure P := CurvatureVariance.Infra.FPP.IsIIDWeights.isProbabilityMeasure hP
  have h := fkg_measure_mul_le_inter_real hP hA hB.compl hAm hBm.compl
  rw [measureReal_compl hBm, probReal_univ, mul_sub, mul_one] at h
  linarith only [h, fkg_real_inter_add_inter_compl P hAm hBm]

theorem measure_mul_measure_le_measure_inter_of_isLowerSet {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    {A B : Set (Config 1)} (hA : IsLowerSet A) (hB : IsLowerSet B) (hAm : MeasurableSet A)
    (hBm : MeasurableSet B) : P A * P B ≤ P (A ∩ B) := by
  let _ : IsProbabilityMeasure P := CurvatureVariance.Infra.FPP.IsIIDWeights.isProbabilityMeasure hP
  apply (fkg_measure_mul_le_inter_real_iff P A B).mp
  have h := fkg_real_inter_le_mul_of_isUpperSet_of_isLowerSet hP hA.compl hB hAm.compl hBm
  rw [measureReal_compl hAm, probReal_univ, sub_mul, one_mul, inter_comm Aᶜ B] at h
  rw [inter_comm A B]
  linarith only [h, fkg_real_inter_add_inter_compl P hBm hAm]

theorem measure_inter_le_measure_mul_measure_of_isUpperSet_of_isLowerSet {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    {A B : Set (Config 1)} (hA : IsUpperSet A) (hB : IsLowerSet B) (hAm : MeasurableSet A)
    (hBm : MeasurableSet B) : P (A ∩ B) ≤ P A * P B := by
  let _ : IsProbabilityMeasure P := CurvatureVariance.Infra.FPP.IsIIDWeights.isProbabilityMeasure hP
  apply (ENNReal.toReal_le_toReal (measure_ne_top P _) (ENNReal.mul_ne_top
    (measure_ne_top P A) (measure_ne_top P B))).mp
  rw [ENNReal.toReal_mul]
  exact fkg_real_inter_le_mul_of_isUpperSet_of_isLowerSet hP hA hB hAm hBm

/-- Tail measure domination implies integral domination by the layer-cake formula. -/
private theorem fkg_lintegral_le_of_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} {c : ℝ≥0∞} (hc : c ≠ ∞) {f : Ω → ℝ}
    (hf : Measurable f) (hf₀ : ∀ ω, 0 ≤ f ω)
    (ht : ∀ t : ℝ, c * μ {ω | t < f ω} ≤ ν {ω | t < f ω}) :
    c * (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂ν := by
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hf₀) hf.aemeasurable,
    lintegral_eq_lintegral_meas_lt ν (ae_of_all _ hf₀) hf.aemeasurable,
    ← lintegral_const_mul' _ _ hc]
  exact lintegral_mono ht

private theorem fkg_lintegral_mul_le_of_monotone_nonneg {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    {f g : Config 1 → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfm : Measurable f) (hgm : Measurable g) (hf₀ : ∀ ω, 0 ≤ f ω) (hg₀ : ∀ ω, 0 ≤ g ω)
    (hfi : Integrable f P) :
    (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) * (∫⁻ ω, ENNReal.ofReal (g ω) ∂P) ≤
      ∫⁻ ω, ENNReal.ofReal (f ω * g ω) ∂P := by
  let _ : IsProbabilityMeasure P := CurvatureVariance.Infra.FPP.IsIIDWeights.isProbabilityMeasure hP
  let ν := P.withDensity (fun ω => ENNReal.ofReal (f ω))
  have htail (t : ℝ) : (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) * P {ω | t < g ω} ≤ ν {ω | t < g ω} := by
    let B : Set (Config 1) := {ω | t < g ω}
    have hBm : MeasurableSet B := measurableSet_lt measurable_const hgm
    have hB : IsUpperSet B := fun _ _ hab ha => lt_of_lt_of_le ha (hg hab)
    rw [mul_comm, withDensity_apply _ hBm]
    apply fkg_lintegral_le_of_tail_le (measure_ne_top P B) hfm hf₀
    intro u
    have hAm : MeasurableSet {ω | u < f ω} := measurableSet_lt measurable_const hfm
    have hA : IsUpperSet {ω | u < f ω} := fun _ _ hab ha => lt_of_lt_of_le ha (hf hab)
    rw [Measure.restrict_apply hAm, mul_comm]
    exact measure_mul_measure_le_measure_inter_of_isUpperSet hP hA hB hAm hBm
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂ν :=
      fkg_lintegral_le_of_tail_le hfi.lintegral_lt_top.ne hgm hg₀ htail
    _ = _ := by
      rw [lintegral_withDensity_eq_lintegral_mul P hfm.ennreal_ofReal hgm.ennreal_ofReal]
      apply lintegral_congr
      intro ω
      exact (ENNReal.ofReal_mul (hf₀ ω)).symm

/-- Harris–FKG for bounded increasing functions of the weights. -/
theorem integral_mul_integral_le_integral_mul_of_monotone {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    {f g : Config 1 → ℝ} (hf : Monotone f) (hg : Monotone g) (hfm : Measurable f)
    (hgm : Measurable g) {C : ℝ} (hfC : ∀ ω, |f ω| ≤ C) (hgC : ∀ ω, |g ω| ≤ C) :
    (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P) ≤ ∫ ω, f ω * g ω ∂P := by
  let _ : IsProbabilityMeasure P := CurvatureVariance.Infra.FPP.IsIIDWeights.isProbabilityMeasure hP
  have hfi : Integrable f P := .of_bound hfm.aestronglyMeasurable C
    (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hfC ω))
  have hgi : Integrable g P := .of_bound hgm.aestronglyMeasurable C
    (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hgC ω))
  let a := fun ω => f ω + C
  let b := fun ω => g ω + C
  have ha₀ ω : 0 ≤ a ω := by dsimp [a]; linarith only [(abs_le.mp (hfC ω)).1]
  have hb₀ ω : 0 ≤ b ω := by dsimp [b]; linarith only [(abs_le.mp (hgC ω)).1]
  have hai : Integrable a P := hfi.add (integrable_const C)
  have hbi : Integrable b P := hgi.add (integrable_const C)
  have hmul {u v : Config 1 → ℝ} (hu : Measurable u) (hv : Measurable v)
      {D : ℝ} (huD : ∀ ω, |u ω| ≤ D) (hvD : ∀ ω, |v ω| ≤ D) :
      Integrable (fun ω => u ω * v ω) P := by
    apply Integrable.of_bound (hu.mul hv).aestronglyMeasurable (D * D)
    exact ae_of_all _ fun ω => by
      change ‖u ω * v ω‖ ≤ D * D
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (huD ω) (hvD ω) (abs_nonneg _) ((abs_nonneg _).trans (huD ω))
  have habi : Integrable (fun ω => a ω * b ω) P :=
    hmul (hfm.add_const C) (hgm.add_const C)
      (fun ω => (abs_add_le ..).trans (add_le_add (hfC ω) le_rfl))
      (fun ω => (abs_add_le ..).trans (add_le_add (hgC ω) le_rfl))
  have h := fkg_lintegral_mul_le_of_monotone_nonneg hP
    (show Monotone a from fun _ _ hij => add_le_add (hf hij) le_rfl)
    (show Monotone b from fun _ _ hij => add_le_add (hg hij) le_rfl)
    (hfm.add_const C) (hgm.add_const C) ha₀ hb₀ hai
  have ha : 0 ≤ ∫ ω, a ω ∂P := integral_nonneg_of_ae (ae_of_all _ ha₀)
  have hab : 0 ≤ ∫ ω, a ω * b ω ∂P :=
    integral_nonneg_of_ae (ae_of_all _ fun ω => mul_nonneg (ha₀ ω) (hb₀ ω))
  rw [← ofReal_integral_eq_lintegral_ofReal hai (ae_of_all _ ha₀),
    ← ofReal_integral_eq_lintegral_ofReal hbi (ae_of_all _ hb₀),
    ← ofReal_integral_eq_lintegral_ofReal habi (ae_of_all _ fun ω => mul_nonneg (ha₀ ω) (hb₀ ω)),
    ← ENNReal.ofReal_mul ha, ENNReal.ofReal_le_ofReal_iff hab] at h
  have hprod : (fun ω => a ω * b ω) =
      fun ω => (f ω * g ω + C * f ω) + C * g ω + C * C := by
    funext ω
    dsimp [a, b]
    ring
  have hfg := hmul hfm hgm hfC hgC
  have hCf : Integrable (fun ω => C * f ω) P := hfi.const_mul C
  have hCg : Integrable (fun ω => C * g ω) P := hgi.const_mul C
  have hfgCf : Integrable (fun ω => f ω * g ω + C * f ω) P := hfg.add hCf
  have hfgCfCg : Integrable (fun ω => f ω * g ω + C * f ω + C * g ω) P := hfgCf.add hCg
  rw [hprod, integral_add hfgCfCg (integrable_const (C * C)), integral_add hfgCf hCg,
    integral_add hfg hCf, integral_const_mul, integral_const_mul] at h
  simp only [a, b, integral_add hfi (integrable_const C), integral_add hgi (integrable_const C),
    integral_const, probReal_univ, one_smul] at h
  linarith only [h]

end FPPLattice
