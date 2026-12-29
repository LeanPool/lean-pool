/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.Suffix

/-! A fixed path carrier for suffixes with varying starting times. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.BrownianBridgeGibbs

local notation "𝓦" => C(ℝ≥0, ℝ)
local notation "𝓤" => C(Set.Icc (0 : ℝ) 1, ℝ)

/-- A free bridge of a positive duration, parametrized by the unit interval.
Source: KM-OUTLINE-INT, §2, upper dyadic approximation in Rise. -/
noncomputable def unitBridgeSample (L : {l : ℝ // 0 < l}) (x y : ℝ) (w : 𝓦) : 𝓤 :=
  ⟨fun u => w (NNReal.mk (L.val * u.val) (mul_nonneg L.property.le u.property.1)) -
      u.val * w (NNReal.mk L.val L.property.le) + x + u.val * (y - x), by
    have ht : Continuous (fun u : Set.Icc (0 : ℝ) 1 =>
        NNReal.mk (L.val * u.val) (mul_nonneg L.property.le u.property.1)) :=
      (continuous_const.mul continuous_subtypeVal).nnRealMk _
    exact (((w.continuous.comp ht).sub
      (continuous_subtypeVal.mul continuous_const)).add continuous_const).add
        (continuous_subtypeVal.mul continuous_const)⟩

/-- Unit-interval bridge sampling is jointly continuous in the positive
duration, endpoints and reference path.
Source: KM-OUTLINE-INT, §2, upper dyadic approximation in Rise. -/
theorem continuous_unitBridgeSample :
    Continuous (fun q : ({l : ℝ // 0 < l} × (ℝ × ℝ)) × 𝓦 =>
      unitBridgeSample q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : (({l : ℝ // 0 < l} × (ℝ × ℝ)) × 𝓦) × Set.Icc (0 : ℝ) 1 =>
    q.1.2 (NNReal.mk (q.1.1.1.val * q.2.val) (mul_nonneg q.1.1.1.property.le q.2.property.1)) -
      q.2.val * q.1.2 (NNReal.mk q.1.1.1.val q.1.1.1.property.le) +
        q.1.1.2.1 + q.2.val * (q.1.1.2.2 - q.1.1.2.1))
  have ht : Continuous (fun q : (({l : ℝ // 0 < l} × (ℝ × ℝ)) × 𝓦) × Set.Icc (0 : ℝ) 1 =>
      NNReal.mk (q.1.1.1.val * q.2.val) (mul_nonneg q.1.1.1.property.le q.2.property.1)) := by
    apply Continuous.nnRealMk
    fun_prop
  have hL : Continuous (fun q : (({l : ℝ // 0 < l} × (ℝ × ℝ)) × 𝓦) × Set.Icc (0 : ℝ) 1 =>
      NNReal.mk q.1.1.1.val q.1.1.1.property.le) := by
    apply Continuous.nnRealMk
    fun_prop
  exact (((Continuous.eval continuous_fst.snd ht).sub
    (continuous_snd.subtypeVal.mul (Continuous.eval continuous_fst.snd hL))).add
      continuous_fst.fst.snd.fst).add
        (continuous_snd.subtypeVal.mul
          (continuous_fst.fst.snd.snd.sub continuous_fst.fst.snd.fst))

/-- The increasing affine parametrization of a nondegenerate interval.
Source: KM-OUTLINE-INT, §2, upper dyadic approximation in Rise. -/
def bridgeUnitTime {a b : ℝ} (h : a < b) : C(Set.Icc (0 : ℝ) 1, Set.Icc a b) :=
  ⟨fun u => ⟨a + (b - a) * u.val,
      le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr h).le u.property.1), by
        have hu := mul_le_mul_of_nonneg_left u.property.2 (sub_pos.mpr h).le
        linarith only [hu]⟩, by fun_prop⟩

/-- Parametrize a bridge interval by the unit interval.
Source: KM-OUTLINE-INT, §2, upper dyadic approximation in Rise. -/
def bridgeTimeChange {a b : ℝ} (h : a < b) (p : C(Set.Icc a b, ℝ)) : 𝓤 :=
  p.comp (bridgeUnitTime h)

/-- Parametrizing an interval is continuous in its path.
Source: KM-OUTLINE-INT, §2, upper dyadic approximation in Rise. -/
theorem continuous_bridgeTimeChange {a b : ℝ} (h : a < b) :
    Continuous (bridgeTimeChange h) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : C(Set.Icc a b, ℝ) × Set.Icc (0 : ℝ) 1 =>
    q.1 ((bridgeUnitTime h) q.2))
  exact Continuous.eval continuous_fst ((bridgeUnitTime h).continuous.comp continuous_snd)

/-- Parametrizing the physical affine bridge gives the unit-interval
sample with its physical duration, without changing the Brownian variance.
Source: KM-OUTLINE-INT, §2, upper dyadic approximation in Rise. -/
theorem bridgeTimeChange_brownianBridgePath {a b : ℝ} (h : a < b)
    (x y : ℝ) (w : 𝓦) :
    bridgeTimeChange h (brownianBridgePath h x y w) =
      unitBridgeSample ⟨b - a, sub_pos.mpr h⟩ x y w := by
  ext u
  have hlower : a ≤ a + (b - a) * u.val :=
    le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr h).le u.property.1)
  have ht : (⟨a + (b - a) * u.val - a, sub_nonneg.mpr hlower⟩ : ℝ≥0) =
      NNReal.mk ((b - a) * u.val) (mul_nonneg (sub_pos.mpr h).le u.property.1) := by
    apply NNReal.eq
    change a + (b - a) * u.val - a = (b - a) * u.val
    ring
  have hratio : (a + (b - a) * u.val - a) / (b - a) = u.val := by
    field_simp [(sub_pos.mpr h).ne']
    ring
  change w ⟨a + (b - a) * u.val - a, sub_nonneg.mpr hlower⟩ -
      (a + (b - a) * u.val - a) / (b - a) * w ⟨b - a, sub_nonneg.mpr h.le⟩ +
        x + (a + (b - a) * u.val - a) / (b - a) * (y - x) = _
  rw [ht, hratio]
  rfl

/-- The unit-interval bridge kernel has the physical duration and endpoint
values as data. Source: KM-OUTLINE-INT, §2, upper dyadic approximation in Rise. -/
noncomputable def unitBridgeKernel (W : ProbabilityMeasure 𝓦) :
    Kernel ({l : ℝ // 0 < l} × (ℝ × ℝ)) 𝓤 :=
  sampleKernel W (fun q => unitBridgeSample q.1 q.2.1 q.2.2)
    continuous_unitBridgeSample.measurable

/-- The unit-interval bridge kernel is a probability kernel.
Source: KM-OUTLINE-INT, §2, upper dyadic approximation in Rise. -/
instance isMarkovKernel_unitBridgeKernel (W : ProbabilityMeasure 𝓦) :
    IsMarkovKernel (unitBridgeKernel W) :=
  isMarkovKernel_sampleKernel _ _ _

/-- The bridge kernel on the unit interval is weakly continuous in its
positive duration and endpoints.
Source: KM-OUTLINE-INT, §2, upper dyadic approximation in Rise. -/
theorem continuous_unitBridgeLaw (W : ProbabilityMeasure 𝓦) :
    Continuous (fun q : {l : ℝ // 0 < l} × (ℝ × ℝ) =>
      W.map (unitBridgeSample q.1 q.2.1 q.2.2)) :=
  continuous_probabilityMeasure_map W _ continuous_unitBridgeSample

/-- The unit-interval kernel is exactly the image of the physical free
bridge law under linear time parametrization.
Source: KM-OUTLINE-INT, §2, upper dyadic approximation in Rise. -/
theorem map_bridgeTimeChange_brownianBridgeLaw (W : ProbabilityMeasure 𝓦)
    {a b : ℝ} (h : a < b) (x y : ℝ) :
    (brownianBridgeLaw h x y W : Measure C(Set.Icc a b, ℝ)).map (bridgeTimeChange h) =
      unitBridgeKernel W (⟨b - a, sub_pos.mpr h⟩, (x, y)) := by
  change ((W : Measure 𝓦).map (brownianBridgePath h x y)).map _ = _
  rw [Measure.map_map (continuous_bridgeTimeChange h).measurable
    (measurable_brownianBridgePath h x y)]
  congr 1
  funext w
  exact bridgeTimeChange_brownianBridgePath h x y w

/-- The conditional suffix kernel with its output on the fixed unit
interval. Source: KM-OUTLINE-INT, §2, upper dyadic approximation in Rise. -/
noncomputable def unitSuffixKernel (W : ProbabilityMeasure 𝓦)
    {T c : ℝ≥0} (hc : c < T) (y : ℝ) :
    Kernel C(Set.Icc (0 : ℝ) (c : ℝ), ℝ) 𝓤 :=
  (suffixKernel W hc y).map (bridgeTimeChange (show (c : ℝ) < T from hc))

/-- The normalized conditional suffix kernel is a probability kernel.
Source: KM-OUTLINE-INT, §2, upper dyadic approximation in Rise. -/
instance isMarkovKernel_unitSuffixKernel (W : ProbabilityMeasure 𝓦)
    {T c : ℝ≥0} (hc : c < T) (y : ℝ) : IsMarkovKernel (unitSuffixKernel W hc y) := by
  constructor
  intro p
  rw [unitSuffixKernel, Kernel.map_apply _ (continuous_bridgeTimeChange _).measurable]
  infer_instance

/-- The normalized suffix kernel depends only on its positive duration
and its two endpoint values.
Source: KM-OUTLINE-INT, §2, upper dyadic approximation in Rise. -/
theorem unitSuffixKernel_apply (W : ProbabilityMeasure 𝓦)
    {T c : ℝ≥0} (hc : c < T) (y : ℝ) (p : C(Set.Icc (0 : ℝ) (c : ℝ), ℝ)) :
    unitSuffixKernel W hc y p = unitBridgeKernel W
      (⟨(T : ℝ) - c, sub_pos.mpr (show (c : ℝ) < T from hc)⟩,
        (p ⟨c, c.coe_nonneg, le_rfl⟩, y)) := by
  rw [unitSuffixKernel, Kernel.map_apply _ (continuous_bridgeTimeChange _).measurable,
    suffixKernel_apply, map_bridgeTimeChange_brownianBridgeLaw]

/-- The conditional law of the normalized suffix, given the entire
deterministic prefix, is the physical-duration unit-interval bridge kernel.
Source: KM-OUTLINE-INT, §2, upper dyadic approximation in Rise. -/
theorem hasCondDistrib_unitSuffix_brownianBridgeLaw (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    {T c : ℝ≥0} (hT : (0 : ℝ) < T) (hc : c < T) (x y : ℝ) :
    HasCondDistrib (fun p => bridgeTimeChange (show (c : ℝ) < T from hc) (bridgeSuffix p))
      (prefixPath hc.le) (unitSuffixKernel W hc y)
      (brownianBridgeLaw hT x y W : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :=
  (hasCondDistrib_suffix_brownianBridgeLaw W hW hT hc x y).comp_left
    (continuous_bridgeTimeChange _).measurable

end PathLaws.BrownianBridgeGibbs
