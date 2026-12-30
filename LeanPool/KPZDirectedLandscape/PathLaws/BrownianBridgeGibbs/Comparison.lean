/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.Update
public import Mathlib.Topology.ContinuousMap.Ordered

/-! Monotone coupling of free bridges by their common affine fluctuations. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.BrownianBridgeGibbs

/-- Increasing both endpoints increases the affine bridge pointwise when
the same reference path is used. This is the affine-shift bridge comparison.
Source: KM-OUTLINE-INT, §2. -/
theorem brownianBridgePath_mono_endpoints {a b : ℝ} (h : a < b)
    {y₁ y₂ x₁ x₂ : ℝ} (hy : y₁ ≤ y₂) (hx : x₁ ≤ x₂)
    (w : C(ℝ≥0, ℝ)) : brownianBridgePath h y₁ x₁ w ≤ brownianBridgePath h y₂ x₂ w := by
  intro u
  let θ : ℝ := (u.val - a) / (b - a)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr u.property.1) (sub_pos.mpr h).le
  have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right u.property.2 a)
  -- The difference is a nonnegative combination of the endpoint differences.
  have hleft := mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr hy)
  have hright := mul_nonneg hθ0 (sub_nonneg.mpr hx)
  change w ⟨u.val - a, sub_nonneg.mpr u.property.1⟩ - θ * w ⟨b - a, sub_nonneg.mpr h.le⟩ +
      y₁ + θ * (x₁ - y₁) ≤
    w ⟨u.val - a, sub_nonneg.mpr u.property.1⟩ - θ * w ⟨b - a, sub_nonneg.mpr h.le⟩ +
      y₂ + θ * (x₂ - y₂)
  nlinarith only [hleft, hright]

/-- Couple two free bridges by the same Brownian reference path.
The affine-shift representation gives this coupling without any selection.
Source: KM-OUTLINE-INT, §2. -/
noncomputable def bridgeEndpointCoupling {a b : ℝ} (h : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (y₁ x₁ y₂ x₂ : ℝ) :
    ProbabilityMeasure (C(Set.Icc a b, ℝ) × C(Set.Icc a b, ℝ)) :=
  W.map (fun w => (brownianBridgePath h y₁ x₁ w, brownianBridgePath h y₂ x₂ w))

/-- The first marginal of the common-noise bridge coupling is the free
bridge with the first endpoint pair, by the affine bridge construction.
Source: KM-OUTLINE-INT, §2. -/
theorem map_fst_bridgeEndpointCoupling {a b : ℝ} (h : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (y₁ x₁ y₂ x₂ : ℝ) :
    (bridgeEndpointCoupling h W y₁ x₁ y₂ x₂).map Prod.fst =
      brownianBridgeLaw h y₁ x₁ W := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((W : Measure C(ℝ≥0, ℝ)).map
    (fun w => (brownianBridgePath h y₁ x₁ w, brownianBridgePath h y₂ x₂ w))).map Prod.fst = _
  rw [Measure.map_map measurable_fst
    ((measurable_brownianBridgePath h y₁ x₁).prodMk (measurable_brownianBridgePath h y₂ x₂))]
  rfl

/-- The second marginal of the common-noise bridge coupling is the free
bridge with the second endpoint pair, by the affine bridge construction.
Source: KM-OUTLINE-INT, §2. -/
theorem map_snd_bridgeEndpointCoupling {a b : ℝ} (h : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (y₁ x₁ y₂ x₂ : ℝ) :
    (bridgeEndpointCoupling h W y₁ x₁ y₂ x₂).map Prod.snd =
      brownianBridgeLaw h y₂ x₂ W := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((W : Measure C(ℝ≥0, ℝ)).map
    (fun w => (brownianBridgePath h y₁ x₁ w, brownianBridgePath h y₂ x₂ w))).map Prod.snd = _
  rw [Measure.map_map measurable_snd
    ((measurable_brownianBridgePath h y₁ x₁).prodMk (measurable_brownianBridgePath h y₂ x₂))]
  rfl

/-- Ordered endpoints give a coupling supported on pointwise ordered
bridges; this is monotone coupling by the affine-shift representation.
Source: KM-OUTLINE-INT, §2. -/
theorem bridgeEndpointCoupling_order {a b : ℝ} (h : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) {y₁ x₁ y₂ x₂ : ℝ}
    (hy : y₁ ≤ y₂) (hx : x₁ ≤ x₂) :
    (bridgeEndpointCoupling h W y₁ x₁ y₂ x₂ :
      Measure (C(Set.Icc a b, ℝ) × C(Set.Icc a b, ℝ))) {p | p.1 ≤ p.2} = 1 := by
  have hclosed : IsClosed {p : C(Set.Icc a b, ℝ) × C(Set.Icc a b, ℝ) | p.1 ≤ p.2} := by
    change IsClosed {p : C(Set.Icc a b, ℝ) × C(Set.Icc a b, ℝ) | ∀ u, p.1 u ≤ p.2 u}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun u => isClosed_le
      ((continuous_eval_const u).comp continuous_fst)
      ((continuous_eval_const u).comp continuous_snd)
  change ((W : Measure C(ℝ≥0, ℝ)).map
    (fun w => (brownianBridgePath h y₁ x₁ w, brownianBridgePath h y₂ x₂ w))) _ = 1
  rw [Measure.map_apply
    ((measurable_brownianBridgePath h y₁ x₁).prodMk (measurable_brownianBridgePath h y₂ x₂))
    hclosed.measurableSet]
  have heq : (fun w => (brownianBridgePath h y₁ x₁ w, brownianBridgePath h y₂ x₂ w)) ⁻¹'
      {p | p.1 ≤ p.2} = Set.univ := by
    ext w
    exact iff_true_intro (brownianBridgePath_mono_endpoints h hy hx w)
  rw [heq, measure_univ]

/-- The free bridge law is stochastically increasing in both endpoints:
every measurable upper event increases under the affine-shift coupling.
Source: KM-OUTLINE-INT, §2. -/
theorem brownianBridgeLaw_upper_le {a b : ℝ} (h : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) {y₁ x₁ y₂ x₂ : ℝ}
    (hy : y₁ ≤ y₂) (hx : x₁ ≤ x₂) {S : Set C(Set.Icc a b, ℝ)}
    (hS : MeasurableSet S) (hupper : IsUpperSet S) :
    (brownianBridgeLaw h y₁ x₁ W : Measure C(Set.Icc a b, ℝ)) S ≤
      (brownianBridgeLaw h y₂ x₂ W : Measure C(Set.Icc a b, ℝ)) S := by
  change (W : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath h y₁ x₁) S ≤
    (W : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath h y₂ x₂) S
  rw [Measure.map_apply (measurable_brownianBridgePath h y₁ x₁) hS,
    Measure.map_apply (measurable_brownianBridgePath h y₂ x₂) hS]
  exact measure_mono fun w hw => hupper (brownianBridgePath_mono_endpoints h hy hx w) hw

/-- A measurable decreasing event has no larger probability when both free
bridge endpoints increase, by the affine-shift comparison.
Source: KM-OUTLINE-INT, §2. -/
theorem brownianBridgeLaw_lower_le {a b : ℝ} (h : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) {y₁ x₁ y₂ x₂ : ℝ}
    (hy : y₁ ≤ y₂) (hx : x₁ ≤ x₂) {S : Set C(Set.Icc a b, ℝ)}
    (hS : MeasurableSet S) (hlower : IsLowerSet S) :
    (brownianBridgeLaw h y₂ x₂ W : Measure C(Set.Icc a b, ℝ)) S ≤
      (brownianBridgeLaw h y₁ x₁ W : Measure C(Set.Icc a b, ℝ)) S := by
  change (W : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath h y₂ x₂) S ≤
    (W : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath h y₁ x₁) S
  rw [Measure.map_apply (measurable_brownianBridgePath h y₁ x₁) hS,
    Measure.map_apply (measurable_brownianBridgePath h y₂ x₂) hS]
  exact measure_mono fun w hw => hlower (brownianBridgePath_mono_endpoints h hy hx w) hw

end PathLaws.BrownianBridgeGibbs
