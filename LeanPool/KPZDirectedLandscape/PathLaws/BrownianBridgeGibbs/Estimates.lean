/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeDisintegration
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MaximalTail
public import Mathlib.Topology.Maps.Proper.Basic

/-! Gaussian estimates for a short prefix of a free Brownian bridge. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PathLaws.BrownianBridgeGibbs

/-- Reaching a lower level on a compact interval is a Borel event on
continuous paths; this is the event in the short bridge fall estimate.
Source: KM-OUTLINE-INT, §2. -/
theorem measurableSet_path_fall {a b : ℝ} (r : ℝ) :
    MeasurableSet {p : C(Set.Icc a b, ℝ) | ∃ u, p u ≤ -r} := by
  have hc : IsClosed {q : C(Set.Icc a b, ℝ) × Set.Icc a b | q.1 q.2 ≤ -r} :=
    isClosed_le continuous_eval continuous_const
  have hp := isClosedMap_fst_of_compactSpace _ hc
  convert hp.measurableSet using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right,
    exists_eq_right]

private theorem scaledPathLaw_one (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    scaledPathLaw 1 W = W := by
  apply ProbabilityMeasure.toMeasure_injective
  change (W : Measure C(ℝ≥0, ℝ)).map (fun w => Real.sqrt (1 : ℝ≥0) • w) = _
  simp only [NNReal.coe_one, Real.sqrt_one, one_smul]
  exact Measure.map_id

/-- A centered bridge falls by a positive amount during a short prefix
with a Gaussian probability bound. The prefix-density comparison and
the Brownian reflection estimate give the displayed prefactor.
Source: KM-OUTLINE-INT, §2. -/
theorem brownianBridge_fall_le (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (T a : ℝ≥0) (hT : (0 : ℝ) < (T : ℝ)) (ha : a < T) (ha0 : 0 < a)
    (r : ℝ) (hr : 0 < r) :
    (brownianBridgeLaw hT 0 0 W : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
        {p | ∃ u : Set.Icc (0 : ℝ) (a : ℝ), prefixPath ha.le p u ≤ -r} ≤
      ENNReal.ofReal (4 * Real.sqrt ((T : ℝ) / ((T - a : ℝ≥0) : ℝ)) *
        Real.exp (-(r ^ 2) / (2 * (a : ℝ)))) := by
  let E : Set C(Set.Icc (0 : ℝ) (a : ℝ), ℝ) := {p | ∃ u, p u ≤ -r}
  have hE : MeasurableSet E := measurableSet_path_fall r
  have hF : Measurable (E.indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hE
  have hp := lintegral_prefix_brownianBridgeLaw_le_provider W hW 1 T a
    zero_lt_one hT ha (E.indicator (fun _ => (1 : ℝ≥0∞))) hF
  rw [scaledPathLaw_one] at hp
  have hm : Measurable (prefixPath ha.le) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact ContinuousMap.measurable_eval _
  have hleft :
      (∫⁻ p, E.indicator (fun _ => (1 : ℝ≥0∞)) (prefixPath ha.le p)
        ∂(brownianBridgeLaw hT 0 0 W : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) =
      (brownianBridgeLaw hT 0 0 W : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
        {p | ∃ u : Set.Icc (0 : ℝ) (a : ℝ), prefixPath ha.le p u ≤ -r} := by
    rw [← lintegral_map hF hm, lintegral_indicator_const hE,
      Measure.map_apply hm hE, one_mul]
    rfl
  have hs : Measurable (brownianSegment a 0) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    change Measurable (fun w : C(ℝ≥0, ℝ) => (0 : ℝ) + w ⟨u.val, u.property.1⟩)
    exact measurable_const.add (ContinuousMap.measurable_eval _)
  have hright :
      (∫⁻ w, E.indicator (fun _ => (1 : ℝ≥0∞)) (brownianSegment a 0 w)
        ∂(W : Measure C(ℝ≥0, ℝ))) ≤
      (W : Measure C(ℝ≥0, ℝ)) {w | r ≤ pathAbsMax a w} := by
    rw [← lintegral_map hF hs, lintegral_indicator_const hE,
      Measure.map_apply hs hE, one_mul]
    apply measure_mono
    rintro w ⟨u, hu⟩
    change (0 : ℝ) + w ⟨u.val, u.property.1⟩ ≤ -r at hu
    have hv : |w ⟨u.val, u.property.1⟩| ≤ pathAbsMax a w :=
      (pathAbsMax_le_iff_provider a w _).mp le_rfl _ u.property.2
    have hl : r ≤ |w ⟨u.val, u.property.1⟩| := by
      have hn := neg_le_abs (w ⟨u.val, u.property.1⟩)
      linarith only [hu, hn]
    exact hl.trans hv
  rw [hleft] at hp
  -- Compare the prefix event with a Brownian maximum, then apply reflection.
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt ((T : ℝ) / ((T - a : ℝ≥0) : ℝ))) *
        (W : Measure C(ℝ≥0, ℝ)) {w | r ≤ pathAbsMax a w} :=
      hp.trans (mul_le_mul' le_rfl hright)
    _ ≤ ENNReal.ofReal (Real.sqrt ((T : ℝ) / ((T - a : ℝ≥0) : ℝ))) *
        ENNReal.ofReal (4 * Real.exp (-(r ^ 2) / (2 * (a : ℝ)))) :=
      mul_le_mul' le_rfl (brownian_abs_max_tail_le_provider _ id hW a ha0 r hr)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      ring

/-- On a prefix of at most half the duration, a centered bridge has a
Gaussian fall bound with no prefactor once the squared deviation is at
least sixteen times the prefix length.
Source: KM-OUTLINE-INT, §2. -/
theorem brownianBridge_fall_le_exp (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (T a : ℝ≥0) (hT : (0 : ℝ) < (T : ℝ)) (ha : a < T) (ha0 : 0 < a)
    (hhalf : 2 * a ≤ T) (r : ℝ) (hr : 0 < r) (hlarge : 16 * (a : ℝ) ≤ r ^ 2) :
    (brownianBridgeLaw hT 0 0 W : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
        {p | ∃ u : Set.Icc (0 : ℝ) (a : ℝ), prefixPath ha.le p u ≤ -r} ≤
      ENNReal.ofReal (Real.exp (-(r ^ 2) / (4 * (a : ℝ)))) := by
  have hapos : (0 : ℝ) < a := ha0
  have hTa : 0 < (T : ℝ) - a := sub_pos.mpr ha
  have hh : 2 * (a : ℝ) ≤ T := by exact_mod_cast hhalf
  have hratio : (T : ℝ) / ((T - a : ℝ≥0) : ℝ) ≤ 2 := by
    rw [NNReal.coe_sub ha.le, div_le_iff₀ hTa]
    linarith only [hh]
  have hsqrt : Real.sqrt ((T : ℝ) / ((T - a : ℝ≥0) : ℝ)) ≤ 2 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    exact hratio.trans (by norm_num)
  have hfour : 4 ≤ r ^ 2 / (4 * (a : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hlarge]
  have he : 8 ≤ Real.exp (r ^ 2 / (4 * (a : ℝ))) := by
    have hbase : 8 ≤ Real.exp (4 : ℝ) := by
      have htwo : 2 ≤ Real.exp (1 : ℝ) := by
        simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
      have hs : 4 ≤ Real.exp (2 : ℝ) := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith only [htwo]
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
      nlinarith only [hs]
    exact hbase.trans (Real.exp_le_exp.mpr hfour)
  apply (brownianBridge_fall_le W hW T a hT ha ha0 r hr).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 8 * Real.exp (-(r ^ 2) / (2 * (a : ℝ))) := by
      gcongr
      linarith only [hsqrt]
    _ ≤ Real.exp (r ^ 2 / (4 * (a : ℝ))) *
        Real.exp (-(r ^ 2) / (2 * (a : ℝ))) :=
      mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- A centered bridge has at least one half probability to be nonnegative
at any fixed time, including the endpoints. This is the Gaussian symmetry
step in a bridge rise estimate.
Source: KM-OUTLINE-INT, §2. -/
theorem brownianBridge_nonneg_ge_half (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    {a b : ℝ} (h : a < b) (u : Set.Icc a b) :
    (1 / 2 : ℝ≥0∞) ≤
      (brownianBridgeLaw h 0 0 W : Measure C(Set.Icc a b, ℝ)) {p | 0 ≤ p u} := by
  let X := fun w : C(ℝ≥0, ℝ) => brownianBridgePath h 0 0 w u
  have hv := hasGaussianLaw_brownianBridgePath_eval h 0 0 (W : Measure C(ℝ≥0, ℝ))
    hW.toIsPreBrownianReal (fun _ : Unit => u)
  have hX : HasGaussianLaw X (W : Measure C(ℝ≥0, ℝ)) := hv.1.eval ()
  have hmean : (∫ w, X w ∂(W : Measure C(ℝ≥0, ℝ))) = 0 := by
    simpa only [sub_self, mul_zero, add_zero] using (hv.2.1 ()).2
  have hmap := hX.map_eq_gaussianReal
  rw [hmean] at hmap
  have hsym : (W : Measure C(ℝ≥0, ℝ)) {w | 0 ≤ X w} =
      (W : Measure C(ℝ≥0, ℝ)) {w | X w ≤ 0} := by
    have hm : Measurable X :=
      (ContinuousMap.measurable_eval u).comp (measurable_brownianBridgePath h 0 0)
    change (W : Measure C(ℝ≥0, ℝ)) (X ⁻¹' Set.Ici 0) =
      (W : Measure C(ℝ≥0, ℝ)) (X ⁻¹' Set.Iic 0)
    rw [← Measure.map_apply hm measurableSet_Ici, hmap]
    have hn := congrArg (fun μ : Measure ℝ => μ (Set.Ici 0))
      (gaussianReal_map_neg (μ := 0) (v := (Var[X; (W : Measure C(ℝ≥0, ℝ))]).toNNReal))
    rw [Measure.map_apply (by fun_prop) measurableSet_Ici, neg_zero] at hn
    have heq : (fun x : ℝ => -x) ⁻¹' Set.Ici 0 = Set.Iic 0 := by
      ext x
      exact neg_nonneg
    rw [heq] at hn
    rw [← hn, ← hmap, Measure.map_apply hm measurableSet_Iic]
  have hcover : {w | 0 ≤ X w} ∪ {w | X w ≤ 0} =
      (Set.univ : Set C(ℝ≥0, ℝ)) := by
    ext w
    exact iff_true_intro (le_total 0 (X w))
  have hsum := measureReal_union_le (μ := (W : Measure C(ℝ≥0, ℝ)))
    {w | 0 ≤ X w} {w | X w ≤ 0}
  rw [hcover, probReal_univ] at hsum
  have hreal : (1 / 2 : ℝ) ≤ (W : Measure C(ℝ≥0, ℝ)).real {w | 0 ≤ X w} := by
    rw [measureReal_def]
    simp only [measureReal_def] at hsum
    rw [← hsym] at hsum
    change (1 : ℝ) ≤ _ + _ at hsum
    linarith only [hsum]
  change (1 / 2 : ℝ≥0∞) ≤
    ((W : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath h 0 0)) {p | 0 ≤ p u}
  rw [Measure.map_apply (measurable_brownianBridgePath h 0 0)
    (measurableSet_le measurable_const (ContinuousMap.measurable_eval u))]
  apply (ENNReal.toReal_le_toReal (by norm_num) (measure_ne_top _ _)).mp
  have heq : brownianBridgePath h 0 0 ⁻¹' {p | 0 ≤ p u} = {w | 0 ≤ X w} := by
    ext w
    rfl
  rw [heq]
  simpa only [measureReal_def, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat] using hreal

end PathLaws.BrownianBridgeGibbs
