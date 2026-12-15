/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Calibration.Tightness

/-! # Integrals and uniform integrability under the averaged laws

The controlling variable is an integrable passage time in the first marginal, rather than an
edge weight.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Calibration

theorem integral_averagedLaw (h : Plane →L[ℝ] ℝ) (P : Measure Config)
    (n : ℕ) {f : State → ℝ} (hf : Measurable f)
    (hi : ∀ z ∈ vertexBox n, Integrable (fun ω => f (finiteState h n z ω)) P) :
    (∫ ξ, f ξ ∂averagedLaw h P n) = ((vertexBox n).card : ℝ)⁻¹ *
      ∑ z ∈ vertexBox n, ∫ ω, f (finiteState h n z ω) ∂P := by
  have him z hz : Integrable f (P.map (finiteState h n z)) :=
    (integrable_map_measure hf.aestronglyMeasurable
      (measurable_finiteState h n z).aemeasurable).2 (hi z hz)
  rw [averagedLaw, integral_smul_measure, integral_finsetSum_measure him]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  exact integral_map (measurable_finiteState h n z).aemeasurable hf.aestronglyMeasurable

theorem ae_averaged_increment_bound (h : Plane →L[ℝ] ℝ) (P : Measure Config)
    [IsProbabilityMeasure P] (n : ℕ) (x y : ℤ × ℤ) :
    ∀ᵐ ξ ∂averagedLaw h P n, |ξ (incrementIndex x y)| ≤
      (passageTime (environment ξ) x y : ℝ) := by
  have hm : MeasurableSet {ξ : State | |ξ (incrementIndex x y)| ≤
      (passageTime (environment ξ) x y : ℝ)} :=
    measurableSet_le (continuous_apply (incrementIndex x y) : Continuous
      (fun ξ : State => ξ (incrementIndex x y))).abs.measurable
      ((Shape.measurable_passageTime_real x y).comp continuous_environment.measurable)
  have hh := averagedLaw_eq_one_of_forall h P n hm (fun z _ ω => by
    simp only [mem_ofPred_eq, environment_finiteState]
    exact abs_finiteState_le h n z ω (.inr (x, y)))
  have := averagedLaw_probability h P n
  have hz := (prob_compl_eq_zero_iff hm).2 hh
  simpa only [mem_compl_iff, not_not, mem_ofPred_eq] using
    (measure_eq_zero_iff_ae_notMem.1 hz)

theorem lintegral_averaged_increment_tail_le {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (h : Plane →L[ℝ] ℝ) (n : ℕ) (x y : ℤ × ℤ) (M : ℝ) :
    (∫⁻ ξ, ENNReal.ofReal (|ξ (incrementIndex x y)| - M) ∂averagedLaw h P n) ≤
      ∫⁻ ω, ENNReal.ofReal ((passageTime ω x y : ℝ) - M) ∂P := by
  calc
    _ ≤ ∫⁻ ξ, ENNReal.ofReal ((passageTime (environment ξ) x y : ℝ) - M)
        ∂averagedLaw h P n := by
      apply lintegral_mono_ae
      filter_upwards [ae_averaged_increment_bound h P n x y] with ξ hξ
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right hξ M)
    _ = _ := by
      rw [← lintegral_map
        ((Shape.measurable_passageTime_real x y).sub_const M).ennreal_ofReal
        continuous_environment.measurable, map_environment_averagedLaw hPF]

theorem exists_passageTime_tail_le {P : Measure Config}
    {x y : ℤ × ℤ} (hT : Integrable (fun ω => (passageTime ω x y : ℝ)) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∫⁻ ω, ENNReal.ofReal ((passageTime ω x y : ℝ) - M) ∂P) ≤ ENNReal.ofReal ε := by
  have ht : Tendsto (fun n : ℕ => ∫⁻ ω,
      ENNReal.ofReal ((passageTime ω x y : ℝ) - n) ∂P) atTop (𝓝 (∫⁻ _, 0 ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence'
      (fun ω => ENNReal.ofReal (passageTime ω x y))
      (fun n => (hT.aemeasurable.sub_const _).ennreal_ofReal)
      (fun n => ae_of_all _ fun ω => ENNReal.ofReal_le_ofReal (by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith only [hn])) ?_ (ae_of_all _ fun ω => ?_)
    · simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (NNReal.coe_nonneg _)] using hT.2.ne
    · refine tendsto_atTop_of_eventually_const (i₀ := ⌈(passageTime ω x y : ℝ)⌉₊)
        fun n hn => ?_
      have hh : (passageTime ω x y : ℝ) ≤ n :=
        (Nat.le_ceil _).trans (by exact_mod_cast hn)
      exact ENNReal.ofReal_of_nonpos (sub_nonpos.2 hh)
  rw [lintegral_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  exact ⟨n, Nat.cast_nonneg n, hn⟩

end AhlbergHoffman.Strict.Calibration
