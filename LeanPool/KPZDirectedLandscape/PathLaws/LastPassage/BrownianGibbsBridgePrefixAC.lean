/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgeInteriorDensityAux

/-! # Absolute continuity of Gibbs bridge prefixes -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.DL

/-- Subtract the left endpoint from a continuous prefix. -/
def centerPrefix (s : ℝ≥0) (p : C(Icc (0 : ℝ) (s : ℝ), ℝ)) :
    C(Icc (0 : ℝ) (s : ℝ), ℝ) :=
  p - ContinuousMap.const _ (p ⟨0, le_rfl, s.coe_nonneg⟩)

private theorem measurable_centerPrefix (s : ℝ≥0) : Measurable (centerPrefix s) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact (ContinuousMap.measurable_eval u).sub (ContinuousMap.measurable_eval _)

/-- The independent bridge prefixes have the product endpoint density, by
`map_prefixPath_brownianBridgeLaw_eq_withDensity_provider` and `pi_withDensity_coordinates`. -/
theorem scaled_bridge_prefix_product_density {n : ℕ} (v T s : ℝ≥0)
    (hv : 0 < v) (hT : (0 : ℝ) < T) (hs : s < T) (x y : Fin n → ℝ) :
    (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
      (scaledPathLaw v standardWienerPathLaw) : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))).map
        (fun X i => prefixPath hs.le (X i)) =
    (Measure.pi fun i => (scaledPathLaw v standardWienerPathLaw : Measure NonnegativePath).map
      (brownianSegment s (x i))).withDensity
        (fun p => ∏ i, ENNReal.ofReal
          (gaussianPDFReal (p i ⟨s, s.coe_nonneg, le_rfl⟩) (v * (T - s)) (y i) /
            gaussianPDFReal (x i) (v * T) (y i))) := by
  -- Map coordinates independently and insert each scalar bridge density.
  rw [Measure.pi_map_pi (fun i =>
    (BrownianBridgeGibbs.measurable_prefixPath hs.le).aemeasurable)]
  simp_rw [map_prefixPath_brownianBridgeLaw_eq_withDensity_provider standardWienerPathLaw
    standardWienerPathLaw_isBrownian v T s hv hT hs]
  -- Multiply the coordinate densities.
  apply pi_withDensity_coordinates
  intro i
  have he : Measurable (fun p : C(Icc (0 : ℝ) (s : ℝ), ℝ) =>
      p ⟨s, s.coe_nonneg, le_rfl⟩) := ContinuousMap.measurable_eval _
  unfold gaussianPDFReal
  exact (measurable_const.mul (Real.measurable_exp.comp
    (((measurable_const.sub he).pow_const 2).neg.div_const _))).div_const _

/-- Centering a Wiener segment removes its initial height, using the zero start
`standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero`. -/
theorem map_centerPrefix_scaled_segment (v s : ℝ≥0) (x : ℝ) :
    ((scaledPathLaw v standardWienerPathLaw : Measure NonnegativePath).map
      (brownianSegment s x)).map (centerPrefix s) =
    (scaledPathLaw v standardWienerPathLaw : Measure NonnegativePath).map
      (brownianSegment s 0) := by
  -- Scaling preserves the almost sure zero starting value.
  have hz : ∀ᵐ w ∂(scaledPathLaw v standardWienerPathLaw : Measure NonnegativePath),
      w 0 = 0 := by
    change ∀ᵐ w ∂(standardWienerPathLaw : Measure NonnegativePath).map
      (fun w => Real.sqrt (v : ℝ) • w), w 0 = 0
    apply (ae_map_iff (show AEMeasurable (fun w : NonnegativePath => Real.sqrt (v : ℝ) • w) _ from
      (by fun_prop)) (show MeasurableSet {w : NonnegativePath | w 0 = 0} from
      (ContinuousMap.measurable_eval 0) (measurableSet_singleton 0))).2
    filter_upwards [standardWienerPathLaw_isBrownian.eval_zero_ae_eq_zero] with w hw
    simp [hw]
  have hm (z : ℝ) : Measurable (brownianSegment s z) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact measurable_const.add (ContinuousMap.measurable_eval _)
  -- On that event, subtracting the initial value cancels the shift.
  rw [Measure.map_map (measurable_centerPrefix s) (hm x)]
  apply Measure.map_congr
  filter_upwards [hz] with w hw
  ext u
  change x + w ⟨u.val, u.property.1⟩ - (x + w 0) = 0 + w ⟨u.val, u.property.1⟩
  simp only [hw, add_zero, zero_add, add_sub_cancel_left]


/-- The normalized restriction of independent endpoint bridges has centered prefix
law absolutely continuous with respect to independent centered Wiener segments.
This is the conditional-fiber step of Corwin–Hammond Proposition 4.1 and DOV
P:brownian-airy, using `scaled_bridge_prefix_product_density`. -/
theorem gibbs_bridge_centered_prefix_ac {n : ℕ} (v T s : ℝ≥0)
    (hv : 0 < v) (hT : (0 : ℝ) < T) (hs : s < T) (x y : Fin n → ℝ)
    (A : Set (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ))) (hA : MeasurableSet A)
    (hpos : 0 < (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
      (scaledPathLaw v standardWienerPathLaw) : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))) A) :
    (((Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
      (scaledPathLaw v standardWienerPathLaw) : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))) A)⁻¹ •
      (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
        (scaledPathLaw v standardWienerPathLaw) : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))).restrict A) A
          = 1 ∧
    (((Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
      (scaledPathLaw v standardWienerPathLaw) : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))) A)⁻¹ •
      (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
        (scaledPathLaw v standardWienerPathLaw) : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))).restrict
          A).map
      (fun X i => centerPrefix s (prefixPath hs.le (X i))) ≪
    Measure.pi (fun _ : Fin n => (scaledPathLaw v standardWienerPathLaw : Measure
      NonnegativePath).map
      (brownianSegment s 0)) := by
  let P : Measure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
      (scaledPathLaw v standardWienerPathLaw) : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
  let Q : Measure (Fin n → C(Icc (0 : ℝ) (s : ℝ), ℝ)) :=
    Measure.pi fun i => (scaledPathLaw v standardWienerPathLaw : Measure NonnegativePath).map
      (brownianSegment s (x i))
  let F := fun (X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)) i => prefixPath hs.le (X i)
  let G := fun (X : Fin n → C(Icc (0 : ℝ) (s : ℝ), ℝ)) i => centerPrefix s (X i)
  have hF : Measurable F := .of_eval fun i =>
    (BrownianBridgeGibbs.measurable_prefixPath hs.le).comp (measurable_pi_apply i)
  have hG : Measurable G := .of_eval fun i =>
    (measurable_centerPrefix s).comp (measurable_pi_apply i)
  -- The positive actual mass normalizes the measurable acceptance event.
  constructor
  · change ((P A)⁻¹ • P.restrict A) A = 1
    rw [smul_apply, Measure.restrict_apply hA, Set.inter_self, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top P A)
  · -- Restriction and normalization preserve absolute continuity under the bridge law.
    have hrestrict : (P A)⁻¹ • P.restrict A ≪ P :=
      (Measure.restrict_le_self.absolutelyContinuous).smul_left _
    have hpref : P.map F ≪ Q := by
      rw [show P.map F = Q.withDensity (fun p => ∏ i, ENNReal.ofReal
        (gaussianPDFReal (p i ⟨s, s.coe_nonneg, le_rfl⟩) (v * (T - s)) (y i) /
          gaussianPDFReal (x i) (v * T) (y i))) from
        scaled_bridge_prefix_product_density v T s hv hT hs x y]
      exact withDensity_absolutelyContinuous _ _
    -- Centering the independent Wiener segments removes all starting heights.
    have hcenter : Q.map G = Measure.pi (fun _ : Fin n =>
        (scaledPathLaw v standardWienerPathLaw : Measure NonnegativePath).map
          (brownianSegment s 0)) := by
      rw [Measure.pi_map_pi (fun i => (measurable_centerPrefix s).aemeasurable)]
      congr 1
      funext i
      exact map_centerPrefix_scaled_segment v s (x i)
    -- Push both absolute-continuity relations through the measurable maps.
    have h := (hrestrict.map hF).trans hpref
    have hc := h.map hG
    rw [Measure.map_map hG hF, hcenter] at hc
    exact hc

end PathLaws.DL
