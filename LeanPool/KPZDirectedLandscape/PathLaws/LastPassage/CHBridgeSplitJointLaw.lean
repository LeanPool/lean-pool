/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHBridgePrefixSplitIndependence
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHBridgeEvaluationGaussian

/-! # CH bridge split joint law -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set PathLaws.BrownianBridgeGibbs
namespace PathLaws.DL

/-- The `j = 2` case of Corwin–Hammond Lemma 2.8 (Figure 1) constructs a bridge
from one Gaussian split height and two independent centered bridge pieces,
adding the affine interpolants between the prescribed endpoints and the split
value. For endpoints `x` and `y`, the interpolant shifts the split mean to
`x + (s : ℝ) / T * (y - x)`. This theorem states the corresponding law for the
residuals extracted from a sampled physical bridge: subtracting those
interpolants recovers the centered noises. The accepted
`ch_bridge_centered_prefix_independent_split` supplies prefix–split
independence and prefix reconstruction; `indepFun_suffixNoise_bridgePrefix`
supplies suffix independence from the observed prefix pair; and
`bridgeSuffix_eq_assemble` and `map_suffixNoise` identify the suffix residual
and its law. The split height law is `ch_brownian_bridge_eval_gaussian`.
Measurability, pushforward of the two independent product laws, and product
reassociation assemble these inputs into the joint law of the observed
residuals. -/
theorem ch_brownian_bridge_split_joint_law
    {T s : NNReal} (hT : (0 : ℝ) < T) (hs : (0 : ℝ) < s) (hst : s < T)
    (x y : ℝ) :
    let cut : Icc (0 : ℝ) (T : ℝ) := ⟨s, s.coe_nonneg, hst.le⟩
    let pref := fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      prefixPath hst.le p -
        brownianBridgePath hs x (p cut) (ContinuousMap.const NNReal 0)
    let suffix := fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      bridgeSuffix (c := s) p -
        brownianBridgePath (s := (s : ℝ)) (t := (T : ℝ)) hst (p cut) y
          (ContinuousMap.const NNReal 0)
    let μ := (brownianBridgeLaw hT x y standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))
    let μ₁ := (brownianBridgeLaw hs 0 0 standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (s : ℝ), ℝ))
    let μ₂ := (brownianBridgeLaw (s := (s : ℝ)) (t := (T : ℝ)) hst 0 0
      standardWienerPathLaw : Measure C(Icc (s : ℝ) (T : ℝ), ℝ))
    μ.map (fun p => (pref p, (p cut, suffix p))) =
      μ₁.prod ((gaussianReal (x + (s : ℝ) / T * (y - x))
        (Real.toNNReal ((s : ℝ) * ((T : ℝ) - s) / (T : ℝ)))).prod μ₂) := by
  classical
  intro cut pref suffix μ μ₁ μ₂
  let W := (standardWienerPathLaw : Measure C(NNReal, ℝ))
  let B := brownianBridgePath hT x y
  let R := brownianBridgePath hs 0 0
  let Z := fun w => B w cut
  let S := suffixNoise hst
  let P := bridgePrefix hT hst.le x y
  let e : Icc (0 : ℝ) (s : ℝ) := ⟨s, s.coe_nonneg, le_rfl⟩
  let F := fun p : C(Icc (0 : ℝ) (s : ℝ), ℝ) =>
    (p - brownianBridgePath hs x (p e) (ContinuousMap.const NNReal 0), p e)
  have mB : Measurable B := measurable_brownianBridgePath hT x y
  have mR : Measurable R := measurable_brownianBridgePath hs 0 0
  have mZ : Measurable Z := (ContinuousMap.measurable_eval cut).comp mB
  have mS : Measurable S := measurable_suffixNoise hst
  have mP : Measurable P := measurable_bridgePrefix hT hst.le x y
  have mF : Measurable F := by
    have hm : Measurable (fun p : C(Icc (0 : ℝ) (s : ℝ), ℝ) => brownianBridgePath hs x (p e)
      (ContinuousMap.const NNReal 0)) :=
      (continuous_brownianBridgePath_joint_provider hs).measurable.comp
      ((measurable_const.prodMk (ContinuousMap.measurable_eval e)).prodMk measurable_const)
    exact (measurable_id.sub hm).prodMk (ContinuousMap.measurable_eval e)
  -- The last value of the physical prefix is the full bridge at the cut.
  have hp : ∀ w, P w e = Z w := by intro w; rfl
  have hF : ∀ w, F (P w) = (R w, Z w) := by
    intro w
    have h := (ch_bridge_centered_prefix_independent_split hT hs hst x y).2 w
    change P w = R w + brownianBridgePath hs x (Z w) (ContinuousMap.const NNReal 0) at h
    dsimp [F]
    rw [hp, h]
    simp only [ContinuousMap.const_zero, add_sub_cancel_right]
  -- The prefix fluctuation and split value have a product law.
  have hi := (ch_bridge_centered_prefix_independent_split hT hs hst x y).1
  have hpair := hi.map_prod_eq_prod_map_map mR.aemeasurable mZ.aemeasurable
  -- The suffix noise is independent of the measurable observed prefix pair.
  have hsind := ((indepFun_suffixNoise_bridgePrefix standardWienerPathLaw
    standardWienerPathLaw_isBrownian hT hst x y).comp measurable_id mF).symm
  have hsprod := hsind.map_prod_eq_prod_map_map
    (mF.comp mP).aemeasurable mS.aemeasurable
  have hpair' : W.map (fun w => F (P w)) = (W.map R).prod (W.map Z) := by
    simpa only [hF] using hpair
  -- Identify the split law and the centered suffix law.
  have hz : W.map Z = gaussianReal (x + (s : ℝ) / T * (y - x))
      (Real.toNNReal ((s : ℝ) * ((T : ℝ) - s) / (T : ℝ))) := by
    have h := ch_brownian_bridge_eval_gaussian hT x y cut
    change (W.map B).map (fun p => p cut) = _ at h
    rw [Measure.map_map (ContinuousMap.measurable_eval cut) mB] at h
    simpa [Z, cut, Function.comp_def] using h
  have hsmap : W.map S = μ₂ := map_suffixNoise standardWienerPathLaw
    standardWienerPathLaw_isBrownian hst
  -- Reconstruction identifies the observed residuals with the two noises.
  have hpre : ∀ w, pref (B w) = R w := by
    intro w
    have h := (ch_bridge_centered_prefix_independent_split hT hs hst x y).2 w
    change P w = R w + brownianBridgePath hs x (Z w) (ContinuousMap.const NNReal 0) at h
    change P w - brownianBridgePath hs x (Z w) (ContinuousMap.const NNReal 0) = R w
    rw [h, add_sub_cancel_right]
  have hsuf : ∀ w, suffix (B w) = S w := by
    intro w
    have h := bridgeSuffix_eq_assemble hT hst x y w
    change bridgeSuffix (B w) = S w +
      brownianBridgePath (s := (s : ℝ)) (t := (T : ℝ)) hst (P w e) y
        (ContinuousMap.const NNReal 0) at h
    change bridgeSuffix (B w) - brownianBridgePath (s := (s : ℝ)) (t := (T : ℝ)) hst
      (Z w) y (ContinuousMap.const NNReal 0) = S w
    rw [← hp, h, add_sub_cancel_right]
  -- Push the two product laws through the bridge sampler and reassociate.
  have hmPrefix : Measurable pref := by
    have hm : Measurable (fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) => brownianBridgePath hs x (p cut)
      (ContinuousMap.const NNReal 0)) :=
      (continuous_brownianBridgePath_joint_provider hs).measurable.comp
      ((measurable_const.prodMk (ContinuousMap.measurable_eval cut)).prodMk measurable_const)
    exact (measurable_prefixPath hst.le).sub hm
  have hmSuffix : Measurable suffix := by
    have hm : Measurable (fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) => brownianBridgePath (s := (s : ℝ)) (t
      := (T : ℝ)) hst (p cut) y (ContinuousMap.const NNReal 0)) :=
      (continuous_brownianBridgePath_joint_provider (s := (s : ℝ)) (t := (T : ℝ))
        hst).measurable.comp
      (((ContinuousMap.measurable_eval cut).prodMk measurable_const).prodMk measurable_const)
    exact measurable_bridgeSuffix.sub hm
  change (W.map B).map (fun p => (pref p, (p cut, suffix p))) = _
  rw [Measure.map_map (hmPrefix.prodMk ((ContinuousMap.measurable_eval cut).prodMk hmSuffix)) mB]
  have heq : (fun w => (pref (B w), (B w cut, suffix (B w)))) =
      MeasurableEquiv.prodAssoc ∘ (fun w => (F (P w), S w)) := by
    funext w
    simp only [Function.comp_apply, hpre, hsuf, hF]
    rfl
  change W.map (fun w => (pref (B w), (B w cut, suffix (B w)))) = _
  rw [heq]
  rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable (show Measurable (fun w => (F (P w),
    S w)) from (mF.comp mP).prodMk mS)]
  change (W.map (fun w => ((F ∘ P) w, S w))).map MeasurableEquiv.prodAssoc = _
  rw [hsprod]
  change (((W.map (fun w => F (P w))).prod (W.map S)).map MeasurableEquiv.prodAssoc) = _
  rw [hpair', hsmap, hz]
  exact Measure.prodAssoc_prod

end PathLaws.DL
