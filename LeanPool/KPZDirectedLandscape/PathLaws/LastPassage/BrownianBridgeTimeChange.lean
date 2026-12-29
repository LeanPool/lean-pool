/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeDisintegrationAux
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteEvaluationExt

/-! The bridge-to-motion time change in DOV §2. -/

@[expose] public section

namespace PathLaws

open scoped NNReal

/-- The bridge time corresponding to a nonnegative motion time, DOV §2. -/
noncomputable def bridgeMotionTime {T : ℝ} (hT : 0 < T) : C(ℝ≥0, Set.Icc (0 : ℝ) T) :=
  ⟨fun r => ⟨T * r / (1 + r), by positivity, by
    have hd : (0 : ℝ) < 1 + r := by positivity
    rw [div_le_iff₀ hd]
    nlinarith [r.coe_nonneg]⟩, by
    apply Continuous.subtype_mk
    exact (continuous_const.mul NNReal.continuous_coe).div
      (continuous_const.add NNReal.continuous_coe) (by
        intro r
        exact (add_pos_of_pos_of_nonneg zero_lt_one r.val_nonneg).ne')⟩

/-- The rescaled bridge path in the DOV §2 bridge-to-motion correspondence. -/
noncomputable def bridgeToMotion {T : ℝ} (hT : 0 < T)
    (p : C(Set.Icc (0 : ℝ) T, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun r => (1 + r) / Real.sqrt T * p (bridgeMotionTime hT r), by
    exact ((continuous_const.add NNReal.continuous_coe).div_const _).mul
      (p.continuous.comp (bridgeMotionTime hT).continuous)⟩

/-- The DOV §2 bridge-to-motion map is continuous for compact-open topology. -/
theorem continuous_bridgeToMotion {T : ℝ} (hT : 0 < T) :
    Continuous (bridgeToMotion hT) := by
  -- Joint evaluation followed by currying gives compact-open continuity.
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : C(Set.Icc (0 : ℝ) T, ℝ) × ℝ≥0 =>
    (1 + q.2) / Real.sqrt T * q.1 (bridgeMotionTime hT q.2))
  exact (((continuous_const.add (NNReal.continuous_coe.comp continuous_snd)).div_const _).mul
    (Continuous.eval continuous_fst ((bridgeMotionTime hT).continuous.comp continuous_snd)))

/-- Common positive scaling preserves and reflects strict order at corresponding
 times in the DOV §2 bridge-to-motion correspondence. -/
theorem bridgeToMotion_lt_iff {T : ℝ} (hT : 0 < T)
    (p q : C(Set.Icc (0 : ℝ) T, ℝ)) (r : ℝ≥0) :
    bridgeToMotion hT p r < bridgeToMotion hT q r ↔
      p (bridgeMotionTime hT r) < q (bridgeMotionTime hT r) := by
  -- The multiplier is strictly positive at every nonnegative time.
  change (1 + (r : ℝ)) / Real.sqrt T * _ < (1 + (r : ℝ)) / Real.sqrt T * _ ↔ _
  exact mul_lt_mul_iff_right₀ (div_pos (show (0 : ℝ) < 1 + (r : ℝ) by positivity) (Real.sqrt_pos.2
    hT))

/-- The inverse time formula and path identity from DOV §2 hold before the
 pinned terminal time. -/
theorem bridgeToMotion_inverse {T : ℝ} (hT : 0 < T)
    (p : C(Set.Icc (0 : ℝ) T, ℝ)) (s : Set.Icc (0 : ℝ) T)
    (hs : (s : ℝ) < T) :
    p s = (T - s) / Real.sqrt T *
      bridgeToMotion hT p ⟨s / (T - s), div_nonneg s.property.1 (sub_pos.mpr hs).le⟩ := by
  -- The inverse clock sends s back to s.
  let r : ℝ≥0 := ⟨s / (T - s), div_nonneg s.property.1 (sub_pos.mpr hs).le⟩
  have ht : bridgeMotionTime hT r = s := by
    apply Subtype.ext
    change T * ((s : ℝ) / (T - s)) / (1 + (s : ℝ) / (T - s)) = s
    field_simp [ne_of_gt hT, ne_of_gt (sub_pos.mpr hs)]
    ring
  change p s = (T - s) / Real.sqrt T * ((1 + (r : ℝ)) / Real.sqrt T *
    p (bridgeMotionTime hT r))
  rw [ht]
  have hr : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  have hn : Real.sqrt T ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hT)
  change p s = (T - (s : ℝ)) / Real.sqrt T * ((1 + (s : ℝ) / (T - s)) / Real.sqrt T * p s)
  field_simp [hn, ne_of_gt (sub_pos.mpr hs)]
  rw [hr]
  ring

/-- The DOV §2 time change maps the centered bridge law to Brownian path law. -/
theorem bridgeToMotion_law {T : ℝ} (hT : 0 < T)
    (W : MeasureTheory.Measure C(ℝ≥0, ℝ))
    (hBM : ProbabilityTheory.IsPreBrownianReal (fun u w => w u) W) :
    W.map (fun w => bridgeToMotion hT (brownianBridgePath hT 0 0 w)) = W := by
  classical
  let X := fun w => bridgeToMotion hT (brownianBridgePath hT 0 0 w)
  have hX : Measurable X := (continuous_bridgeToMotion hT).measurable.comp
    (measurable_brownianBridgePath hT 0 0)
  have := hBM.isGaussianProcess.isProbabilityMeasure
  -- Continuous paths are determined by their finite evaluation laws.
  have hId : ProbabilityTheory.IdentDistrib X id W W := by
    apply identDistrib_continuous_of_fin_eval hX.aemeasurable measurable_id.aemeasurable
    intro n t
    -- Apply the diagonal linear map to the bridge Gaussian vector.
    let τ := fun i => bridgeMotionTime hT (t i)
    let a := fun i => (1 + (t i : ℝ)) / Real.sqrt T
    let Z := fun w i => brownianBridgePath hT 0 0 w (τ i)
    let A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearMap.pi fun i => a i • ContinuousLinearMap.proj i
    have hZ := hasGaussianLaw_brownianBridgePath_eval hT 0 0 W hBM τ
    have hG : ProbabilityTheory.HasGaussianLaw (fun w i => a i * Z w i) W := by
      convert hZ.1.map_fun A using 1
      funext w i
      rfl
    have hY : ProbabilityTheory.HasGaussianLaw (fun w i => w (t i)) W := by
      simpa only [one_mul, add_zero] using
        hasGaussianLaw_preBrownian_affine_eval hBM t (fun _ => 1) (fun _ => 0)
    refine ⟨hG.aemeasurable, hY.aemeasurable, ?_⟩
    -- Compare the centered means and the two covariance kernels.
    apply BridgeDisintegrationAux.gaussian_map_eq_of_mean_covariance hG hY
    · intro i
      rw [MeasureTheory.integral_const_mul, (hZ.2.1 i).2, hBM.integral_eval]
      simp only [sub_self, mul_zero, zero_add]
    · intro i j
      rw [ProbabilityTheory.covariance_const_mul_left,
        ProbabilityTheory.covariance_const_mul_right, hZ.2.2, hBM.covariance_fun_eval]
      have hi : (0 : ℝ) < 1 + (t i : ℝ) := by positivity
      have hj : (0 : ℝ) < 1 + (t j : ℝ) := by positivity
      have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
      have hroot : Real.sqrt T ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hT)
      -- The time change is increasing by cross-multiplication.
      have hm (i j : Fin n) (hij : t i ≤ t j) : (τ i : ℝ) ≤ (τ j : ℝ) := by
        change T * (t i : ℝ) / (1 + (t i : ℝ)) ≤
          T * (t j : ℝ) / (1 + (t j : ℝ))
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hh : (t i : ℝ) ≤ (t j : ℝ) := hij
        nlinarith only [hT, hh]
      simp only [sub_zero]
      -- In either ordering the bridge covariance scales to the Brownian minimum.
      rcases le_total (t i) (t j) with hij | hji
      · rw [min_eq_left (hm i j hij), min_eq_left hij]
        change a i * (a j * ((τ i : ℝ) - ((τ i : ℝ)) *
          ((τ j : ℝ)) / (T))) = (t i : ℝ)
        dsimp [a, τ, bridgeMotionTime]
        field_simp [hroot, ne_of_gt hT, ne_of_gt hi, ne_of_gt hj]
        rw [hs]
        ring
      · rw [min_eq_right (hm j i hji), min_eq_right hji]
        change a i * (a j * ((τ j : ℝ) - ((τ i : ℝ)) *
          ((τ j : ℝ)) / (T))) = (t j : ℝ)
        dsimp [a, τ, bridgeMotionTime]
        field_simp [hroot, ne_of_gt hT, ne_of_gt hi, ne_of_gt hj]
        rw [hs]
        ring
  simpa only [MeasureTheory.Measure.map_id] using hId.map_eq

/-- In DOV §2, a finite family is strictly ordered throughout the open bridge
 interval exactly when its transformed family is ordered at positive times. -/
theorem bridgeToMotion_family_order_iff {T : ℝ} (hT : 0 < T)
    {ι : Type*} [LT ι] (p : ι → C(Set.Icc (0 : ℝ) T, ℝ)) :
    (∀ i j, i < j → ∀ s : Set.Icc (0 : ℝ) T,
      0 < (s : ℝ) → (s : ℝ) < T → p i s < p j s) ↔
    (∀ i j, i < j → ∀ r : ℝ≥0, 0 < r →
      bridgeToMotion hT (p i) r < bridgeToMotion hT (p j) r) := by
  constructor
  · -- Positive motion times correspond to interior bridge times.
    intro hp i j hij r hr
    apply (bridgeToMotion_lt_iff hT (p i) (p j) r).2
    apply hp i j hij
    · change 0 < T * (r : ℝ) / (1 + (r : ℝ))
      exact div_pos (mul_pos hT (show (0 : ℝ) < r from hr)) (by positivity)
    · change T * (r : ℝ) / (1 + (r : ℝ)) < T
      rw [div_lt_iff₀ (show (0 : ℝ) < 1 + (r : ℝ) by positivity)]
      nlinarith only [hT]
  · -- The inverse clock covers every point of the open bridge interval.
    intro hp i j hij s hs hsT
    let r : ℝ≥0 := ⟨s / (T - s), div_nonneg hs.le (sub_pos.mpr hsT).le⟩
    have hr : 0 < r := div_pos hs (sub_pos.mpr hsT)
    have ht : bridgeMotionTime hT r = s := by
      apply Subtype.ext
      change T * ((s : ℝ) / (T - s)) / (1 + (s : ℝ) / (T - s)) = s
      field_simp [ne_of_gt hT, ne_of_gt (sub_pos.mpr hsT)]
      ring
    have h := (bridgeToMotion_lt_iff hT (p i) (p j) r).1 (hp i j hij r hr)
    simpa only [ht] using h

end PathLaws

end
