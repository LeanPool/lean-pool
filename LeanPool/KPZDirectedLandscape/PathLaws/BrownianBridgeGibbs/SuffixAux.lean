/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.Update
public import LeanPool.KPZDirectedLandscape.PathLaws.Markov.DeterministicStop
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! Independent Gaussian fluctuations of a deterministic bridge suffix. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.BrownianBridgeGibbs

local notation "𝓦" => C(ℝ≥0, ℝ)

/-- Restrict an affine bridge to its prefix. Source: KM-OUTLINE-INT, §2, Rise. -/
noncomputable def bridgePrefix {T c : ℝ≥0} (hT : (0 : ℝ) < T) (hc : c ≤ T)
    (x y : ℝ) (w : 𝓦) : C(Set.Icc (0 : ℝ) (c : ℝ), ℝ) :=
  ⟨fun u => brownianBridgePath hT x y w ⟨u.val, u.property.1, u.property.2.trans hc⟩, by fun_prop⟩

/-- Prefix restriction is measurable. Source: KM-OUTLINE-INT, §2, Rise. -/
theorem measurable_bridgePrefix {T c : ℝ≥0} (hT : (0 : ℝ) < T) (hc : c ≤ T)
    (x y : ℝ) : Measurable (bridgePrefix hT hc x y) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact (ContinuousMap.measurable_eval ⟨u.val, u.property.1, u.property.2.trans hc⟩).comp
    (measurable_brownianBridgePath hT x y)

/-- The centered bridge fluctuation on a suffix, built from future Brownian
increments. Source: KM-OUTLINE-INT, §2, Rise. -/
noncomputable def suffixNoise {T c : ℝ≥0} (hc : c < T) (w : 𝓦) :
    C(Set.Icc (c : ℝ) (T : ℝ), ℝ) :=
  brownianBridgePath (s := (c : ℝ)) (t := (T : ℝ)) hc 0 0 (brownianIncrementPath c w)

/-- The suffix fluctuation is measurable. Source: KM-OUTLINE-INT, §2, Rise. -/
theorem measurable_suffixNoise {T c : ℝ≥0} (hc : c < T) :
    Measurable (suffixNoise hc) := by
  apply (measurable_brownianBridgePath (s := (c : ℝ)) (t := (T : ℝ)) hc 0 0).comp
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact (ContinuousMap.measurable_eval (c + u)).sub (ContinuousMap.measurable_eval c)

/-- The suffix fluctuation subtracts its Brownian chord.
Source: KM-OUTLINE-INT, §2, Rise. -/
theorem suffixNoise_apply {T c : ℝ≥0} (hc : c < T) (w : 𝓦)
    (u : Set.Icc (c : ℝ) (T : ℝ)) :
    suffixNoise hc w u = w ⟨u.val, c.coe_nonneg.trans u.property.1⟩ - w c -
      (u.val - c) / ((T : ℝ) - c) * (w T - w c) := by
  have hu : c + NNReal.mk (u.val - c) (sub_nonneg.mpr u.property.1) =
      NNReal.mk u.val (c.coe_nonneg.trans u.property.1) := by
    apply NNReal.eq
    change (c : ℝ) + (u.val - c) = u.val
    ring
  have hT : c + NNReal.mk ((T : ℝ) - c) (sub_nonneg.mpr hc.le) = T := by
    apply NNReal.eq
    change (c : ℝ) + ((T : ℝ) - c) = T
    ring
  change (w (c + NNReal.mk (u.val - c) (sub_nonneg.mpr u.property.1)) - w c) -
    (u.val - c) / ((T : ℝ) - c) *
      (w (c + NNReal.mk ((T : ℝ) - c) (sub_nonneg.mpr hc.le)) - w c) +
        0 + (u.val - c) / ((T : ℝ) - c) * (0 - 0) = _
  rw [hu, hT]
  rw [show NNReal.mk u.val (c.coe_nonneg.trans u.property.1) =
    (⟨u.val, c.coe_nonneg.trans u.property.1⟩ : ℝ≥0) from rfl]
  ring

/-- Future increments have the original Brownian law, so the suffix
fluctuation has the centered free bridge law. Source: KM-OUTLINE-INT, §2, Rise. -/
theorem map_suffixNoise (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    {T c : ℝ≥0} (hc : c < T) :
    (W : Measure 𝓦).map (suffixNoise hc) =
      (brownianBridgeLaw (show (c : ℝ) < T from hc) 0 0 W :
        Measure C(Set.Icc (c : ℝ) (T : ℝ), ℝ)) := by
  have hm : Measurable (brownianIncrementPath c) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact (ContinuousMap.measurable_eval (c + u)).sub (ContinuousMap.measurable_eval c)
  change (W : Measure 𝓦).map (brownianBridgePath (s := (c : ℝ)) (t := (T : ℝ)) hc 0 0 ∘
    brownianIncrementPath c) = _
  rw [← Measure.map_map (measurable_brownianBridgePath (s := (c : ℝ)) (t := (T : ℝ)) hc 0 0) hm,
    map_brownianIncrementPath W hW c]
  rfl

private theorem indepFun_continuous_paths_of_eval
    {I J : Type*} [TopologicalSpace I] [LocallyCompactSpace I] [SecondCountableTopology I]
    [TopologicalSpace J] [LocallyCompactSpace J] [SecondCountableTopology J]
    {μ : Measure 𝓦} {X : 𝓦 → C(I, ℝ)} {Y : 𝓦 → C(J, ℝ)}
    (h : IndepFun (fun w u => X w u) (fun w v => Y w v) μ) : IndepFun X Y μ := by
  unfold IndepFun Kernel.IndepFun at h ⊢
  simp only [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  simpa only [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_comp,
    Function.comp_def] using h

/-- Centered suffix fluctuations are independent of the centered bridge
prefix: their Gaussian cross-covariances vanish. Source: KM-OUTLINE-INT, §2, Rise. -/
theorem indepFun_suffixNoise_bridgePrefix_zero (W : ProbabilityMeasure 𝓦)
    (hW : IsBrownianReal (fun u w => w u) (W : Measure 𝓦))
    {T c : ℝ≥0} (hT : (0 : ℝ) < T) (hc : c < T) :
    IndepFun (suffixNoise hc) (bridgePrefix hT hc.le 0 0) (W : Measure 𝓦) := by
  classical
  let r (u : Set.Icc (c : ℝ) (T : ℝ)) : ℝ≥0 := ⟨u.val, c.coe_nonneg.trans u.property.1⟩
  let θ (u : Set.Icc (c : ℝ) (T : ℝ)) : ℝ := (u.val - c) / ((T : ℝ) - c)
  let Z (u : Set.Icc (c : ℝ) (T : ℝ)) (w : 𝓦) :=
    w (r u) - w c - θ u * (w T - w c)
  let v (u : Set.Icc (0 : ℝ) (c : ℝ)) : ℝ≥0 := ⟨u.val, u.property.1⟩
  let P (u : Set.Icc (0 : ℝ) (c : ℝ)) (w : 𝓦) := w (v u) - u.val / T * w T
  have hG : IsGaussianProcess (Sum.elim Z P) (W : Measure 𝓦) := by
    apply hW.isGaussianProcess.of_isGaussianProcess
    rintro (u | u)
    · refine ⟨{r u, c, T},
        { toFun := fun z => z ⟨r u, by simp⟩ - z ⟨c, by simp⟩ -
            θ u * (z ⟨T, by simp⟩ - z ⟨c, by simp⟩)
          map_add' := by intros; dsimp; ring
          map_smul' := by intros; dsimp; ring }, fun _ => rfl⟩
    · refine ⟨{v u, T},
        { toFun := fun z => z ⟨v u, by simp⟩ - u.val / T * z ⟨T, by simp⟩
          map_add' := by intros; dsimp; ring
          map_smul' := by intros; dsimp; ring }, fun _ => rfl⟩
  have hLp (t : ℝ≥0) := (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hZ (u) : MemLp (Z u) 2 (W : Measure 𝓦) :=
    ((hLp (r u)).sub (hLp c)).sub (((hLp T).sub (hLp c)).const_mul (θ u))
  -- Every residual is uncorrelated with the past and with the terminal value.
  have hraw (u) (t : ℝ≥0) (ht : t ≤ c ∨ t = T) :
      cov[Z u, fun w => w t; (W : Measure 𝓦)] = 0 := by
    dsimp only [Z]
    rw [covariance_fun_sub_left (X := fun w => w (r u) - w c)
        (Y := fun w => θ u * (w T - w c))
        ((hLp _).sub (hLp _)) (((hLp _).sub (hLp _)).const_mul _) (hLp _),
      covariance_const_mul_left,
      covariance_fun_sub_left (hLp _) (hLp _) (hLp _),
      covariance_fun_sub_left (hLp _) (hLp _) (hLp _)]
    simp only [hW.covariance_fun_eval]
    rcases ht with ht | ht
    · have htr : t ≤ r u := ht.trans u.property.1
      have htT : t ≤ T := ht.trans hc.le
      rw [min_eq_right htr, min_eq_right ht, min_eq_right htT]
      ring
    · subst t
      rw [min_eq_left (show r u ≤ T from u.property.2), min_eq_left hc.le, min_self]
      change u.val - (c : ℝ) - θ u * ((T : ℝ) - c) = 0
      dsimp only [θ]
      rw [div_mul_cancel₀ _ (sub_pos.mpr (show (c : ℝ) < T from hc)).ne']
      ring
  have hcov (u) (t) : cov[Z u, P t; (W : Measure 𝓦)] = 0 := by
    dsimp only [P]
    rw [covariance_fun_sub_right (hZ u) (hLp _) ((hLp _).const_mul _),
      covariance_const_mul_right, hraw u (v t) (Or.inl t.property.2), hraw u T (Or.inr rfl)]
    ring
  have hi := hG.indepFun_of_covariance_eq_zero
    (fun u => (((ContinuousMap.measurable_eval (r u)).sub (ContinuousMap.measurable_eval c)).sub
      (((ContinuousMap.measurable_eval T).sub (ContinuousMap.measurable_eval c)).const_mul
        (θ u))).aemeasurable)
    (fun u => ((ContinuousMap.measurable_eval (v u)).sub
      ((ContinuousMap.measurable_eval T).const_mul (u.val / T))).aemeasurable) hcov
  apply indepFun_continuous_paths_of_eval
  convert hi using 1
  · funext w u
    exact suffixNoise_apply hc w u
  · funext w u
    change brownianBridgePath hT 0 0 w ⟨u.val, u.property.1, u.property.2.trans hc.le⟩ = P u w
    simp only [brownianBridgePath, ContinuousMap.coe_mk, sub_zero, add_zero, mul_zero, P, v]
    rfl

end PathLaws.BrownianBridgeGibbs
