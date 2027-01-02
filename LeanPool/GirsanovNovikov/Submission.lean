/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GirsanovNovikov.FollmerEntropy
public import LeanPool.GirsanovNovikov.Novikov
public import LeanPool.GirsanovNovikov.TanakaReflection
public import LeanPool.GirsanovNovikov.Vector
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

public theorem problem_integral_wienerDriftDensity_of_novikov :
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {u : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
      (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (_hu : IsStronglyPredictable ℱ u)
      (_hsq : ∀ᵐ ω ∂P, Integrable (fun x ↦ u x ω ^ 2) (TauCeti.Probability.timeMeasure T))
      (_hnov : Integrable (fun ω ↦ Real.exp (wienerDriftEnergy T u ω / 2)) P),
      ∫ ω, wienerDriftDensity hW T u ω ∂P = 1 :=
  _root_.ProbabilityTheory.integral_wienerDriftDensity_of_novikov

public theorem problem_setIntegral_wienerDriftDensity_eq_of_novikov :
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {u : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
      (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (_hu : IsStronglyPredictable ℱ u)
      (_hsq : ∀ᵐ ω ∂P, Integrable (fun x ↦ u x ω ^ 2) (TauCeti.Probability.timeMeasure T))
      (_hnov : Integrable (fun ω ↦ Real.exp (wienerDriftEnergy T u ω / 2)) P) {s r : ℝ≥0}
      (_hsr : s ≤ r) (_hrT : r ≤ T) {A : Set Ω} (_hA : MeasurableSet[ℱ s] A),
      ∫ ω in A, wienerDriftDensity hW r u ω ∂P = ∫ ω in A, wienerDriftDensity hW s u ω ∂P :=
  _root_.ProbabilityTheory.setIntegral_wienerDriftDensity_eq_of_novikov

public theorem problem_hasLaw_sub_withDensity_wienerDriftDensity_of_novikov :
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {u : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
      (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (_hu : IsStronglyPredictable ℱ u)
      (_hsq : ∀ᵐ ω ∂P, Integrable (fun x ↦ u x ω ^ 2) (TauCeti.Probability.timeMeasure T))
      (_hnov : Integrable (fun ω ↦ Real.exp (wienerDriftEnergy T u ω / 2)) P) {s t : ℝ≥0}
      (_hst : s ≤ t) (_htT : t ≤ T),
      HasLaw (fun ω ↦ (W t ω - wienerDriftShift t u ω) - (W s ω - wienerDriftShift s u ω))
        (gaussianReal 0 (t - s))
        (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) :=
  _root_.ProbabilityTheory.hasLaw_sub_withDensity_wienerDriftDensity_of_novikov

public theorem problem_indep_sub_withDensity_wienerDriftDensity_of_novikov :
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {u : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
      (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (_hu : IsStronglyPredictable ℱ u)
      (_hsq : ∀ᵐ ω ∂P, Integrable (fun x ↦ u x ω ^ 2) (TauCeti.Probability.timeMeasure T))
      (_hnov : Integrable (fun ω ↦ Real.exp (wienerDriftEnergy T u ω / 2)) P) {s t : ℝ≥0}
      (_hst : s ≤ t) (_htT : t ≤ T),
      Indep (.comap (fun ω ↦ (W t ω - wienerDriftShift t u ω) -
        (W s ω - wienerDriftShift s u ω)) inferInstance) (ℱ s)
        (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) :=
  _root_.ProbabilityTheory.indep_sub_withDensity_wienerDriftDensity_of_novikov

public theorem problem_integral_wienerDriftDensityVec_of_novikov :
    ∀ {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ι → ℝ≥0 → Ω → ℝ} [Fintype ι] {u : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
      (hW : IsFilteredPreBrownianVector' ℱ W P) (_hu : ∀ i, IsStronglyPredictable ℱ (u i))
      (_hsq : ∀ i, ∀ᵐ ω ∂P, Integrable (fun x ↦ u i x ω ^ 2) (TauCeti.Probability.timeMeasure T))
      (_hnov : Integrable (fun ω ↦ Real.exp ((∑ i, wienerDriftEnergy T (u i) ω) / 2)) P),
      ∫ ω, wienerDriftDensityVec hW T u ω ∂P = 1 :=
  _root_.ProbabilityTheory.integral_wienerDriftDensityVec_of_novikov

public theorem problem_setIntegral_wienerDriftDensityVec_eq_of_novikov :
    ∀ {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ι → ℝ≥0 → Ω → ℝ} [Fintype ι] {u : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
      (hW : IsFilteredPreBrownianVector' ℱ W P) (_hu : ∀ i, IsStronglyPredictable ℱ (u i))
      (_hsq : ∀ i, ∀ᵐ ω ∂P, Integrable (fun x ↦ u i x ω ^ 2) (TauCeti.Probability.timeMeasure T))
      (_hnov : Integrable (fun ω ↦ Real.exp ((∑ i, wienerDriftEnergy T (u i) ω) / 2)) P)
      {s r : ℝ≥0} (_hsr : s ≤ r) (_hrT : r ≤ T) {A : Set Ω} (_hA : MeasurableSet[ℱ s] A),
      ∫ ω in A, wienerDriftDensityVec hW r u ω ∂P = ∫ ω in A, wienerDriftDensityVec hW s u ω ∂P :=
  _root_.ProbabilityTheory.setIntegral_wienerDriftDensityVec_eq_of_novikov

public theorem problem_hasLaw_sub_withDensity_wienerDriftDensityVec_of_novikov :
    ∀ {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ι → ℝ≥0 → Ω → ℝ} [Fintype ι] {u : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
      (hW : IsFilteredPreBrownianVector' ℱ W P) (_hu : ∀ i, IsStronglyPredictable ℱ (u i))
      (_hsq : ∀ i, ∀ᵐ ω ∂P, Integrable (fun x ↦ u i x ω ^ 2) (TauCeti.Probability.timeMeasure T))
      (_hnov : Integrable (fun ω ↦ Real.exp ((∑ i, wienerDriftEnergy T (u i) ω) / 2)) P)
      {s t : ℝ≥0} (_hst : s ≤ t) (_htT : t ≤ T),
      HasLaw (fun ω i ↦ (W i t ω - wienerDriftShift t (u i) ω) -
        (W i s ω - wienerDriftShift s (u i) ω))
        (Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s))
        (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensityVec hW T u ω)) :=
  _root_.ProbabilityTheory.hasLaw_sub_withDensity_wienerDriftDensityVec_of_novikov

public theorem problem_indep_sub_withDensity_wienerDriftDensityVec_of_novikov :
    ∀ {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ι → ℝ≥0 → Ω → ℝ} [Fintype ι] {u : ι → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
      (hW : IsFilteredPreBrownianVector' ℱ W P) (_hu : ∀ i, IsStronglyPredictable ℱ (u i))
      (_hsq : ∀ i, ∀ᵐ ω ∂P, Integrable (fun x ↦ u i x ω ^ 2) (TauCeti.Probability.timeMeasure T))
      (_hnov : Integrable (fun ω ↦ Real.exp ((∑ i, wienerDriftEnergy T (u i) ω) / 2)) P)
      {s t : ℝ≥0} (_hst : s ≤ t) (_htT : t ≤ T),
      Indep (.comap (fun ω i ↦ (W i t ω - wienerDriftShift t (u i) ω) -
        (W i s ω - wienerDriftShift s (u i) ω)) inferInstance) (ℱ s)
        (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensityVec hW T u ω)) :=
  _root_.ProbabilityTheory.indep_sub_withDensity_wienerDriftDensityVec_of_novikov

public theorem problem_klDiv_withDensity_wienerDriftDensity_left :
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {u : ℝ≥0 → Ω → ℝ} {K : ℝ}
      (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (_hu : IsStronglyPredictable ℱ u)
      (_hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0),
      InformationTheory.klDiv (P.withDensity fun ω ↦ ENNReal.ofReal
          (wienerDriftDensity hW T u ω)) P =
        ENNReal.ofReal ((∫ ω, wienerDriftEnergy T u ω
        ∂P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) / 2) :=
  _root_.ProbabilityTheory.klDiv_withDensity_wienerDriftDensity_left

public theorem problem_klDiv_withDensity_wienerDriftDensity_right :
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {u : ℝ≥0 → Ω → ℝ} {K : ℝ}
      (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (_hu : IsStronglyPredictable ℱ u)
      (_hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0),
      InformationTheory.klDiv P (P.withDensity fun ω ↦ ENNReal.ofReal
          (wienerDriftDensity hW T u ω)) =
        ENNReal.ofReal ((∫ ω, wienerDriftEnergy T u ω ∂P) / 2) :=
  _root_.ProbabilityTheory.klDiv_withDensity_wienerDriftDensity_right

public theorem problem_isFilteredPreBrownianReal_withDensity_wienerDriftDensity :
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {u : ℝ≥0 → Ω → ℝ} {K : ℝ}
      (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (_hu : IsStronglyPredictable ℱ u)
      (_hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0),
      TauCeti.Probability.IsFilteredPreBrownianReal ℱ (fun t ω ↦ wienerDriftPath W T u ω t)
        (P.withDensity fun ω ↦ ENNReal.ofReal (wienerDriftDensity hW T u ω)) :=
  _root_.ProbabilityTheory.isFilteredPreBrownianReal_withDensity_wienerDriftDensity

public theorem problem_klDiv_map_wienerDriftPath_le :
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {u : ℝ≥0 → Ω → ℝ} {K : ℝ}
      (_hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
      (_hu : IsStronglyPredictable ℱ u) (_hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0),
      InformationTheory.klDiv (P.map (wienerDriftPath W T u)) (P.map fun ω t ↦ W t ω) ≤
        ENNReal.ofReal ((∫ ω, wienerDriftEnergy T u ω ∂P) / 2) :=
  _root_.ProbabilityTheory.klDiv_map_wienerDriftPath_le

public theorem problem_klDiv_map_wienerDriftPath_eq_iff :
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {u : ℝ≥0 → Ω → ℝ} {K : ℝ}
      (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (_hu : IsStronglyPredictable ℱ u)
      (_hK : ∀ x ω, |u x ω| ≤ K) (T : ℝ≥0),
      InformationTheory.klDiv (P.map (wienerDriftPath W T u)) (P.map fun ω t ↦ W t ω) =
        ENNReal.ofReal ((∫ ω, wienerDriftEnergy T u ω ∂P) / 2) ↔
        ∃ g : (ℝ≥0 → ℝ) → ℝ, Measurable g ∧
        (fun ω ↦ wienerDriftEnergy T u ω / 2 - wienerDriftIntegral hW T u ω) =ᵐ[P]
        g ∘ wienerDriftPath W T u :=
  _root_.ProbabilityTheory.klDiv_map_wienerDriftPath_eq_iff

public theorem problem_exists_tendsto_signRiemannSum :
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
      (_hWp : IsStronglyPredictable ℱ W) (_hc : ∀ᵐ ω ∂P, Continuous fun s ↦ W s ω),
      ∃ φ : ℝ≥0 → ℕ → ℕ, (∀ t, StrictMono (φ t)) ∧ ∀ t, ∀ᵐ ω ∂P,
        Tendsto (fun k ↦ signRiemannSum (φ t k) t (W · ω)) atTop
        (𝓝 (wienerDriftIntegral hW t (fun r ω ↦ Real.sign (W r ω)) ω)) :=
  _root_.ProbabilityTheory.exists_tendsto_signRiemannSum

public theorem problem_isFilteredPreBrownianReal_tanakaMap :
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
      (_hWp : IsStronglyPredictable ℱ W) (_hc : ∀ᵐ ω ∂P, Continuous fun s ↦ W s ω)
      {φ : ℝ≥0 → ℕ → ℕ}
      (_hφ : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun k ↦ signRiemannSum (φ t k) t (W · ω)) atTop (𝓝
          (wienerDriftIntegral hW t (fun r ω ↦ Real.sign (W r ω)) ω))),
      TauCeti.Probability.IsFilteredPreBrownianReal ℱ (fun t ω ↦ tanakaMap φ (W · ω) t) P :=
  _root_.ProbabilityTheory.isFilteredPreBrownianReal_tanakaMap

public theorem problem_not_exists_measurable_ae_eq_tanakaMap :
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
      (_hW : IsPreBrownianReal W P) (_hWm : ∀ t, Measurable (W t)) (φ : ℝ≥0 → ℕ → ℕ) {t : ℝ≥0}
      (_ht : 0 < t),
      ¬ ∃ h : (ℝ≥0 → ℝ) → ℝ, Measurable h ∧ ∀ᵐ ω ∂P, h (tanakaMap φ (W · ω)) = W t ω :=
  _root_.ProbabilityTheory.not_exists_measurable_ae_eq_tanakaMap
