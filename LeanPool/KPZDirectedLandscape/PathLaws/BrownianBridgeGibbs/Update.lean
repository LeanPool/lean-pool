/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeDisintegrationAux
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgePath
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.UpdateAux
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Endpoint kernels and continuous resampling maps for free Brownian bridges. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.BrownianBridgeGibbs

/-- The free bridge law depends weakly continuously on its two endpoints,
by the affine bridge representation. The path space has the uniform topology.
Source: KM-OUTLINE-INT, §2. -/
theorem continuous_brownianBridgeLaw {a b : ℝ} (h : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    Continuous (fun p : ℝ × ℝ => brownianBridgeLaw h p.1 p.2 W) := by
  exact continuous_probabilityMeasure_map W _
    (continuous_brownianBridgePath_joint_provider h)

/-- The free Brownian bridge, viewed as a kernel from its pair of endpoints.
This is the affine bridge construction.
Source: KM-OUTLINE-INT, §2. -/
noncomputable def bridgeKernel {a b : ℝ} (h : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) : Kernel (ℝ × ℝ) C(Set.Icc a b, ℝ) :=
  sampleKernel W (fun p => brownianBridgePath h p.1 p.2)
    (continuous_brownianBridgePath_joint_provider h).measurable

/-- The update kernel is a probability kernel.
Source: KM-OUTLINE-INT, §2. -/
instance isMarkovKernel_bridgeKernel {a b : ℝ} (h : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) : IsMarkovKernel (bridgeKernel h W) :=
  isMarkovKernel_sampleKernel _ _ _

/-- The endpoint kernel is the free bridge probability measure,
with the endpoint order of the affine bridge construction.
Source: KM-OUTLINE-INT, §2. -/
theorem bridgeKernel_apply {a b : ℝ} (h : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (p : ℝ × ℝ) :
    bridgeKernel h W p = (brownianBridgeLaw h p.1 p.2 W : Measure C(Set.Icc a b, ℝ)) :=
  rfl

/-- Subtract the initial value of a reference path before inserting its
bridge fluctuations. This enforces both gluing identities on every path.
Source: KM-OUTLINE-INT, §2. -/
def pinStartPath (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t => w t - w 0, w.continuous.sub continuous_const⟩

/-- Pinning the initial value is a continuous operation on reference paths,
as used in the affine bridge construction.
Source: KM-OUTLINE-INT, §2. -/
theorem continuous_pinStartPath : Continuous pinStartPath := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : C(ℝ≥0, ℝ) × ℝ≥0 => q.1 q.2 - q.1 0)
  fun_prop

/-- The pointwise bridge replacement, with the exterior values kept.
This is the scalar formula for the affine bridge update.
Source: KM-OUTLINE-INT, §2. -/
noncomputable def bridgeUpdateValue {a b : ℝ} (h : a < b)
    (q : (C(ℝ, ℝ) × C(ℝ≥0, ℝ)) × ℝ) : ℝ :=
  if q.2 ≤ a then q.1.1 q.2 else
    if q.2 ≤ b then
      brownianBridgePath h (q.1.1 a) (q.1.1 b) (pinStartPath q.1.2)
        (Set.projIcc a b h.le q.2)
    else q.1.1 q.2

/-- The scalar bridge update is jointly continuous, by endpoint gluing
in the affine bridge representation.
Source: KM-OUTLINE-INT, §2. -/
theorem continuous_bridgeUpdateValue {a b : ℝ} (h : a < b) :
    Continuous (bridgeUpdateValue h) := by
  -- Extend the bridge constantly beyond its endpoints for the gluing argument.
  have hc : Continuous (fun q : (C(ℝ, ℝ) × C(ℝ≥0, ℝ)) × ℝ =>
      brownianBridgePath h (q.1.1 a) (q.1.1 b) (pinStartPath q.1.2)
        (Set.projIcc a b h.le q.2)) := by
    have hp : Continuous (fun q : (C(ℝ, ℝ) × C(ℝ≥0, ℝ)) × ℝ =>
        brownianBridgePath h (q.1.1 a) (q.1.1 b) (pinStartPath q.1.2)) :=
      (continuous_brownianBridgePath_joint_provider h).comp
        (((continuous_eval_const a).comp continuous_fst.fst).prodMk
          ((continuous_eval_const b).comp continuous_fst.fst) |>.prodMk
            (continuous_pinStartPath.comp continuous_fst.snd))
    exact Continuous.eval hp (continuous_projIcc.comp continuous_snd)
  have hf : Continuous (fun q : (C(ℝ, ℝ) × C(ℝ≥0, ℝ)) × ℝ => q.1.1 q.2) := by
    fun_prop
  -- The bridge and exterior agree at the right endpoint.
  have hi := hc.if_le hf continuous_snd continuous_const (fun q hq => by
    rw [hq, Set.projIcc_right]
    exact brownianBridgePath_end h _ _ _)
  -- They also agree at the left endpoint because the reference path is pinned.
  exact hf.if_le hi continuous_snd continuous_const (fun q hq => by
    rw [hq, ite_eq_left h.le, Set.projIcc_left]
    exact (brownianBridgePath_start h _ _ _ (sub_self _)).symm)

/-- Replace the path on an interval by an affine Brownian bridge and keep
its exterior. Pinning the reference path makes this a continuous path for
every input, including reference paths outside the Brownian support.
Source: KM-OUTLINE-INT, §2. -/
noncomputable def bridgeUpdatePath {a b : ℝ} (h : a < b)
    (f : C(ℝ, ℝ)) (w : C(ℝ≥0, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t => bridgeUpdateValue h ((f, w), t),
    (continuous_bridgeUpdateValue h).comp (continuous_const.prodMk continuous_id)⟩

/-- The bridge replacement is jointly continuous in the exterior data and
reference path, by the affine representation and endpoint gluing.
Source: KM-OUTLINE-INT, §2. -/
theorem continuous_bridgeUpdatePath {a b : ℝ} (h : a < b) :
    Continuous (fun p : C(ℝ, ℝ) × C(ℝ≥0, ℝ) => bridgeUpdatePath h p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_bridgeUpdateValue h

/-- The bridge replacement preserves every exterior value, including both
endpoints; this is the exterior condition in a bridge update.
Source: KM-OUTLINE-INT, §2. -/
theorem bridgeUpdatePath_exterior {a b : ℝ} (h : a < b)
    (f : C(ℝ, ℝ)) (w : C(ℝ≥0, ℝ)) {t : ℝ} (ht : t ∉ Set.Ioo a b) :
    bridgeUpdatePath h f w t = f t := by
  change bridgeUpdateValue h ((f, w), t) = f t
  by_cases ha : t ≤ a
  · exact ite_eq_left ha
  · have hb : b ≤ t := by
      by_contra hn
      exact ht ⟨lt_of_not_ge ha, lt_of_not_ge hn⟩
    by_cases he : t = b
    · subst t
      simp only [bridgeUpdateValue, ite_eq_right (not_le.mpr h), ite_eq_left le_rfl,
        Set.projIcc_right, brownianBridgePath_end]
    · simp only [bridgeUpdateValue, ite_eq_right ha,
        ite_eq_right (not_le.mpr (lt_of_le_of_ne hb (Ne.symm he)))]

/-- Inside the interval the update is the free bridge between exterior
endpoint values, using the pinned reference path in the affine construction.
Source: KM-OUTLINE-INT, §2. -/
theorem bridgeUpdatePath_interior {a b : ℝ} (h : a < b)
    (f : C(ℝ, ℝ)) (w : C(ℝ≥0, ℝ)) (t : Set.Icc a b) :
    bridgeUpdatePath h f w t =
      brownianBridgePath h (f a) (f b) (pinStartPath w) t := by
  change bridgeUpdateValue h ((f, w), t.val) = _
  by_cases ha : t.val ≤ a
  · have he : t.val = a := le_antisymm ha t.property.1
    simp only [bridgeUpdateValue, he, ite_eq_left le_rfl]
    have ht : t = ⟨a, le_rfl, h.le⟩ := Subtype.ext he
    rw [ht, brownianBridgePath_start h _ _ _ (sub_self _)]
  · simp only [bridgeUpdateValue, ite_eq_right ha, ite_eq_left t.property.2]
    rw [Set.projIcc_of_mem h.le t.property]

/-- The resampling kernel inserts a free Brownian bridge on the interval
and retains the exterior path.
Source: KM-OUTLINE-INT, §2. -/
noncomputable def updateKernel {a b : ℝ} (h : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) : Kernel C(ℝ, ℝ) C(ℝ, ℝ) :=
  sampleKernel W (bridgeUpdatePath h) (continuous_bridgeUpdatePath h).measurable

/-- The update kernel is a probability kernel.
Source: KM-OUTLINE-INT, §2. -/
instance isMarkovKernel_updateKernel {a b : ℝ} (h : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) : IsMarkovKernel (updateKernel h W) :=
  isMarkovKernel_sampleKernel _ _ _

/-- The free bridge update is weakly continuous in its exterior path,
by the continuous affine bridge replacement.
Source: KM-OUTLINE-INT, §2. -/
theorem continuous_updateLaw {a b : ℝ} (h : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    Continuous (fun f : C(ℝ, ℝ) => W.map (bridgeUpdatePath h f)) :=
  continuous_probabilityMeasure_map W _ (continuous_bridgeUpdatePath h)

/-- Restricting the update to the resampled interval gives the free bridge
between the exterior endpoint values, as in the affine bridge construction.
Source: KM-OUTLINE-INT, §2. -/
theorem map_restrict_updateKernel {a b : ℝ} (h : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (f : C(ℝ, ℝ)) :
    (updateKernel h W f).map
        (fun g => g.comp ⟨Subtype.val, continuous_subtypeVal⟩) =
      (brownianBridgeLaw h (f a) (f b) W : Measure C(Set.Icc a b, ℝ)) := by
  have hr : Measurable (fun g : C(ℝ, ℝ) =>
      g.comp (⟨Subtype.val, continuous_subtypeVal⟩ : C(Set.Icc a b, ℝ))) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact ContinuousMap.measurable_eval t.val
  change ((W : Measure C(ℝ≥0, ℝ)).map (bridgeUpdatePath h f)).map _ = _
  have hm : Measurable (bridgeUpdatePath h f) :=
    ((continuous_bridgeUpdatePath h).comp
      (continuous_const.prodMk continuous_id : Continuous (fun w => (f, w)))).measurable
  rw [Measure.map_map hr hm]
  -- Brownian reference paths start at zero almost surely, so pinning does nothing.
  apply Measure.map_congr
  filter_upwards [hW.eval_zero_ae_eq_zero] with w hw
  have hp : pinStartPath w = w := by
    ext t
    change w t - w 0 = w t
    rw [hw, sub_zero]
  ext t
  change bridgeUpdatePath h f w t = brownianBridgePath h (f a) (f b) w t
  rw [bridgeUpdatePath_interior, hp]

/-- A positive bounded measurable weight tilts the free bridge update,
with its own positive finite normalization for every exterior path.
Source: KM-OUTLINE-INT, §2. -/
noncomputable def tiltedUpdateKernel {a b : ℝ} (h : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (f : C(ℝ, ℝ) → C(ℝ, ℝ) → ℝ≥0) (hf : Measurable (Function.uncurry f))
    (hpos : ∀ p q, 0 < f p q) (C : ℝ≥0) (hbound : ∀ p q, f p q ≤ C) :
    Kernel C(ℝ, ℝ) C(ℝ, ℝ) :=
  tiltedKernel (updateKernel h W) f hf hpos C hbound

/-- The update kernel is a probability kernel.
Source: KM-OUTLINE-INT, §2. -/
instance isMarkovKernel_tiltedUpdateKernel {a b : ℝ} (h : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (f : C(ℝ, ℝ) → C(ℝ, ℝ) → ℝ≥0) (hf : Measurable (Function.uncurry f))
    (hpos : ∀ p q, 0 < f p q) (C : ℝ≥0) (hbound : ∀ p q, f p q ≤ C) :
    IsMarkovKernel (tiltedUpdateKernel h W f hf hpos C hbound) :=
  isMarkovKernel_tiltedKernel _ _ _ _ _ _

end PathLaws.BrownianBridgeGibbs
