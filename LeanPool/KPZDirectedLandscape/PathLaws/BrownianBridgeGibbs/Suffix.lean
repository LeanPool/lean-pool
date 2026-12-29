/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.SuffixAux
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.ConditionalSampling

/-! The conditional free bridge law on a deterministic suffix. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PathLaws.BrownianBridgeGibbs

local notation "𝓦" => C(ℝ≥0, ℝ)

/-- Add the endpoint chord to a centered prefix.
Source: KM-OUTLINE-INT, §2, Rise. -/
noncomputable def prefixShift {T c : ℝ≥0} (hT : (0 : ℝ) < T) (hc : c ≤ T)
    (x y : ℝ) (p : C(Set.Icc (0 : ℝ) (c : ℝ), ℝ)) : C(Set.Icc (0 : ℝ) (c : ℝ), ℝ) :=
  p + bridgePrefix hT hc x y (ContinuousMap.const ℝ≥0 0)

/-- Adding a fixed endpoint chord is continuous.
Source: KM-OUTLINE-INT, §2, Rise. -/
theorem continuous_prefixShift {T c : ℝ≥0} (hT : (0 : ℝ) < T) (hc : c ≤ T)
    (x y : ℝ) : Continuous (prefixShift hT hc x y) :=
  continuous_id.add continuous_const

/-- The endpoint chord translates the centered prefix into the prescribed
bridge prefix. Source: KM-OUTLINE-INT, §2, Rise. -/
theorem prefixShift_bridgePrefix {T c : ℝ≥0} (hT : (0 : ℝ) < T) (hc : c ≤ T)
    (x y : ℝ) (w : 𝓦) :
    prefixShift hT hc x y (bridgePrefix hT hc 0 0 w) = bridgePrefix hT hc x y w := by
  ext u
  change brownianBridgePath hT 0 0 w ⟨u.val, u.property.1, u.property.2.trans hc⟩ +
    brownianBridgePath hT x y (ContinuousMap.const ℝ≥0 0) ⟨u.val, u.property.1,
        u.property.2.trans hc⟩ =
    brownianBridgePath hT x y w ⟨u.val, u.property.1, u.property.2.trans hc⟩
  simp only [brownianBridgePath, ContinuousMap.coe_mk, ContinuousMap.const, sub_zero]
  ring

/-- The suffix fluctuation is independent of the full bridge prefix for
arbitrary prescribed endpoints. Source: KM-OUTLINE-INT, §2, Rise. -/
theorem indepFun_suffixNoise_bridgePrefix (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    {T c : ℝ≥0} (hT : (0 : ℝ) < T) (hc : c < T) (x y : ℝ) :
    IndepFun (suffixNoise hc) (bridgePrefix hT hc.le x y) (W : Measure 𝓦) := by
  have hi := (indepFun_suffixNoise_bridgePrefix_zero W hW hT hc).comp
    measurable_id (continuous_prefixShift hT hc.le x y).measurable
  have heq : prefixShift hT hc.le x y ∘ bridgePrefix hT hc.le 0 0 =
      bridgePrefix hT hc.le x y := by
    funext w
    exact prefixShift_bridgePrefix hT hc.le x y w
  simpa only [Function.id_comp, heq] using hi

/-- Restrict a continuous bridge path to a suffix.
Source: KM-OUTLINE-INT, §2, Rise. -/
def bridgeSuffix {T c : ℝ≥0} (p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
    C(Set.Icc (c : ℝ) (T : ℝ), ℝ) :=
  ⟨fun u => p ⟨u.val, c.coe_nonneg.trans u.property.1, u.property.2⟩, by fun_prop⟩

/-- Reassemble a suffix from its centered fluctuation and two endpoints.
Source: KM-OUTLINE-INT, §2, Rise. -/
noncomputable def suffixAssemble {T c : ℝ≥0} (hc : c < T) (x y : ℝ)
    (z : C(Set.Icc (c : ℝ) (T : ℝ), ℝ)) : C(Set.Icc (c : ℝ) (T : ℝ), ℝ) :=
  z + brownianBridgePath (s := (c : ℝ)) (t := (T : ℝ)) hc x y (ContinuousMap.const ℝ≥0 0)

/-- Reassembly adds the affine suffix chord to the fluctuation.
Source: KM-OUTLINE-INT, §2, Rise. -/
theorem suffixAssemble_apply {T c : ℝ≥0} (hc : c < T) (x y : ℝ)
    (z : C(Set.Icc (c : ℝ) (T : ℝ), ℝ)) (u : Set.Icc (c : ℝ) (T : ℝ)) :
    suffixAssemble hc x y z u = z u + x + (u.val - c) / ((T : ℝ) - c) * (y - x) := by
  change z u + brownianBridgePath (s := (c : ℝ)) (t := (T : ℝ)) hc x y
    (ContinuousMap.const ℝ≥0 0) u = _
  simp only [brownianBridgePath, ContinuousMap.coe_mk, ContinuousMap.const]
  ring

/-- Suffix reassembly is jointly continuous in the first endpoint and
the centered fluctuation. Source: KM-OUTLINE-INT, §2, Rise. -/
theorem continuous_suffixAssemble {T c : ℝ≥0} (hc : c < T) (y : ℝ) :
    Continuous (fun q : ℝ × C(Set.Icc (c : ℝ) (T : ℝ), ℝ) => suffixAssemble hc q.1 y q.2) := by
  have hb := (continuous_brownianBridgePath_joint_provider (s := (c : ℝ)) (t := (T : ℝ)) hc).comp
    ((continuous_fst.prodMk (continuous_const (y := y))).prodMk
      (continuous_const : Continuous (fun _ : ℝ × C(Set.Icc (c : ℝ) (T : ℝ), ℝ) =>
        (ContinuousMap.const ℝ≥0 0 : 𝓦))))
  exact continuous_snd.add hb

/-- The original bridge suffix is reconstructed from the observed value
at the split and the independent fluctuation. Source: KM-OUTLINE-INT, §2, Rise. -/
theorem bridgeSuffix_eq_assemble {T c : ℝ≥0} (hT : (0 : ℝ) < T) (hc : c < T)
    (x y : ℝ) (w : 𝓦) :
    bridgeSuffix (c := c) (brownianBridgePath hT x y w) =
      suffixAssemble hc (bridgePrefix hT hc.le x y w ⟨c, c.coe_nonneg, le_rfl⟩) y
        (suffixNoise hc w) := by
  ext u
  rw [suffixAssemble_apply, suffixNoise_apply]
  change brownianBridgePath hT x y w ⟨u.val, c.coe_nonneg.trans u.property.1, u.property.2⟩ = _
  simp only [bridgePrefix, brownianBridgePath, ContinuousMap.coe_mk, sub_zero]
  change w ⟨u.val, c.coe_nonneg.trans u.property.1⟩ - u.val / (T : ℝ) * w T + x +
      u.val / (T : ℝ) * (y - x) =
    w ⟨u.val, c.coe_nonneg.trans u.property.1⟩ - w c -
      (u.val - c) / ((T : ℝ) - c) * (w T - w c) +
        (w c - (c : ℝ) / T * w T + x + (c : ℝ) / T * (y - x)) +
          (u.val - c) / ((T : ℝ) - c) *
            (y - (w c - (c : ℝ) / T * w T + x + (c : ℝ) / T * (y - x)))
  field_simp [hT.ne', (sub_pos.mpr (show (c : ℝ) < T from hc)).ne']
  ring

/-- Suffix sampling is jointly measurable in the prefix and innovation.
Source: KM-OUTLINE-INT, §2, Rise. -/
theorem measurable_suffix_sample {T c : ℝ≥0} (hc : c < T) (y : ℝ) :
    Measurable (Function.uncurry (fun p : C(Set.Icc (0 : ℝ) (c : ℝ), ℝ) =>
      suffixAssemble hc (p ⟨c, c.coe_nonneg, le_rfl⟩) y)) :=
  (continuous_suffixAssemble hc y).measurable.comp
    (((ContinuousMap.measurable_eval _).comp measurable_fst).prodMk measurable_snd)

/-- Given an observed prefix, sample the suffix bridge between the last
observed value and the prescribed terminal endpoint.
Source: KM-OUTLINE-INT, §2, Rise. -/
noncomputable def suffixKernel (W : ProbabilityMeasure 𝓦)
    {T c : ℝ≥0} (hc : c < T) (y : ℝ) :
    Kernel C(Set.Icc (0 : ℝ) (c : ℝ), ℝ) C(Set.Icc (c : ℝ) (T : ℝ), ℝ) :=
  sampleKernel (brownianBridgeLaw (s := (c : ℝ)) (t := (T : ℝ)) hc 0 0 W)
    (fun p => suffixAssemble hc (p ⟨c, c.coe_nonneg, le_rfl⟩) y)
    (measurable_suffix_sample hc y)

/-- The conditional suffix kernel is a probability kernel.
Source: KM-OUTLINE-INT, §2, Rise. -/
instance isMarkovKernel_suffixKernel (W : ProbabilityMeasure 𝓦)
    {T c : ℝ≥0} (hc : c < T) (y : ℝ) : IsMarkovKernel (suffixKernel W hc y) :=
  isMarkovKernel_sampleKernel _ _ _

/-- The suffix kernel is exactly the free bridge law between the observed
and prescribed endpoint values. Source: KM-OUTLINE-INT, §2, Rise. -/
theorem suffixKernel_apply (W : ProbabilityMeasure 𝓦) {T c : ℝ≥0} (hc : c < T) (y : ℝ)
    (p : C(Set.Icc (0 : ℝ) (c : ℝ), ℝ)) :
    suffixKernel W hc y p = (brownianBridgeLaw (show (c : ℝ) < T from hc)
      (p ⟨c, c.coe_nonneg, le_rfl⟩) y W : Measure C(Set.Icc (c : ℝ) (T : ℝ), ℝ)) := by
  change ((W : Measure 𝓦).map (brownianBridgePath (s := (c : ℝ)) (t := (T : ℝ)) hc 0 0)).map
    (suffixAssemble hc (p ⟨c, c.coe_nonneg, le_rfl⟩) y) = _
  have hm : Measurable (suffixAssemble hc (p ⟨c, c.coe_nonneg, le_rfl⟩) y) :=
    ((continuous_suffixAssemble hc y).comp
      (continuous_const.prodMk continuous_id : Continuous (fun z =>
        (p ⟨c, c.coe_nonneg, le_rfl⟩, z)))).measurable
  rw [Measure.map_map hm (measurable_brownianBridgePath (s := (c : ℝ)) (t := (T : ℝ)) hc 0 0)]
  congr 1
  funext w
  ext u
  rw [Function.comp_apply, suffixAssemble_apply]
  simp only [brownianBridgePath, ContinuousMap.coe_mk]
  ring

/-- Given the entire path up to a deterministic split, the remaining
free bridge has the free bridge law between the value at the split and
the terminal endpoint. Source: KM-OUTLINE-INT, §2, Rise. -/
theorem hasCondDistrib_bridgeSuffix (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    {T c : ℝ≥0} (hT : (0 : ℝ) < T) (hc : c < T) (x y : ℝ) :
    HasCondDistrib (fun w => bridgeSuffix (c := c) (brownianBridgePath hT x y w))
      (bridgePrefix hT hc.le x y) (suffixKernel W hc y) (W : Measure 𝓦) := by
  have hs := hasCondDistrib_sample_of_indep (W : Measure 𝓦)
    (brownianBridgeLaw (s := (c : ℝ)) (t := (T : ℝ)) hc 0 0 W) (bridgePrefix hT hc.le x y)
      (suffixNoise hc)
    (measurable_bridgePrefix hT hc.le x y) (measurable_suffixNoise hc)
    (indepFun_suffixNoise_bridgePrefix W hW hT hc x y).symm (map_suffixNoise W hW hc)
    (fun p => suffixAssemble hc (p ⟨c, c.coe_nonneg, le_rfl⟩) y)
    (measurable_suffix_sample hc y)
  have heq : (fun w => bridgeSuffix (c := c) (brownianBridgePath hT x y w)) =
      (fun w => suffixAssemble hc
        (bridgePrefix hT hc.le x y w ⟨c, c.coe_nonneg, le_rfl⟩) y (suffixNoise hc w)) := by
    funext w
    exact bridgeSuffix_eq_assemble hT hc x y w
  rw [heq]
  exact hs

/-- Restricting to a suffix is measurable on continuous paths.
Source: KM-OUTLINE-INT, §2, Rise. -/
theorem measurable_bridgeSuffix {T c : ℝ≥0} :
    Measurable (bridgeSuffix (T := T) (c := c)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact ContinuousMap.measurable_eval _

/-- Prefix restriction is measurable on continuous paths.
Source: KM-OUTLINE-INT, §2, Rise. -/
theorem measurable_prefixPath {T c : ℝ≥0} (hc : c ≤ T) :
    Measurable (prefixPath hc) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact ContinuousMap.measurable_eval _

/-- Under the free bridge measure itself, the conditional distribution
of the entire suffix given the entire prefix is the free bridge kernel.
Source: KM-OUTLINE-INT, §2, Rise. -/
theorem hasCondDistrib_suffix_brownianBridgeLaw (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    {T c : ℝ≥0} (hT : (0 : ℝ) < T) (hc : c < T) (x y : ℝ) :
    HasCondDistrib (bridgeSuffix (c := c)) (prefixPath hc.le) (suffixKernel W hc y)
      (brownianBridgeLaw hT x y W : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) := by
  refine ⟨((measurable_prefixPath hc.le).prodMk measurable_bridgeSuffix).aemeasurable, ?_⟩
  change ((W : Measure 𝓦).map (brownianBridgePath hT x y)).map _ =
    (((W : Measure 𝓦).map (brownianBridgePath hT x y)).map (prefixPath hc.le)) ⊗ₘ _
  rw [Measure.map_map ((measurable_prefixPath hc.le).prodMk measurable_bridgeSuffix)
      (measurable_brownianBridgePath hT x y),
    Measure.map_map (measurable_prefixPath hc.le) (measurable_brownianBridgePath hT x y)]
  exact (hasCondDistrib_bridgeSuffix W hW hT hc x y).map_eq

/-- The deterministic suffix conditioning identity holds for every
nonnegative jointly measurable prefix-suffix test, including exterior
event indicators. Source: KM-OUTLINE-INT, §2, Rise. -/
theorem lintegral_suffix_brownianBridgeLaw (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    {T c : ℝ≥0} (hT : (0 : ℝ) < T) (hc : c < T) (x y : ℝ)
    (F : C(Set.Icc (0 : ℝ) (c : ℝ), ℝ) × C(Set.Icc (c : ℝ) (T : ℝ), ℝ) → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ p, F (prefixPath hc.le p, bridgeSuffix p)
      ∂(brownianBridgeLaw hT x y W : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) =
    ∫⁻ p, ∫⁻ q, F (prefixPath hc.le p, q)
      ∂(brownianBridgeLaw (s := (c : ℝ)) (t := (T : ℝ)) hc
        (p ⟨c, c.coe_nonneg, hc.le⟩) y W : Measure C(Set.Icc (c : ℝ) (T : ℝ), ℝ))
      ∂(brownianBridgeLaw hT x y W : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) := by
  have hs := hasCondDistrib_suffix_brownianBridgeLaw W hW hT hc x y
  rw [hs.lintegral_comp hF.aemeasurable, Measure.lintegral_compProd hF]
  have hm : Measurable (fun p => ∫⁻ q, F (p, q) ∂suffixKernel W hc y p) :=
    (show Measurable (Function.uncurry (fun p q => F (p, q))) from hF).lintegral_kernel_prod_right
  rw [lintegral_map hm (measurable_prefixPath hc.le)]
  apply lintegral_congr
  intro p
  rw [suffixKernel_apply]
  rfl

end PathLaws.BrownianBridgeGibbs
