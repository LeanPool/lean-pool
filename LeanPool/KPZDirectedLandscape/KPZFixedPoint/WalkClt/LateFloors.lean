/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkClt.MarginalClt

/-! Mesh-dependent block lengths, with a second-moment bound for blocks of vanishing duration. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem mesh_tendsto_zero :
    Tendsto (fun ε : TASEP.Positive => ε.val) positiveAtZero (𝓝 (0 : ℝ)) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds

private instance : positiveAtZero.IsCountablyGenerated := by
  unfold positiveAtZero
  infer_instance

private theorem blockLength_tendsto_atTop {t : ℝ} (ht : 0 < t)
    {n : TASEP.Positive → ℕ}
    (hn : Tendsto (fun ε => ε.val * (n ε : ℝ)) positiveAtZero (𝓝 t)) :
    Tendsto n positiveAtZero atTop := by
  refine tendsto_atTop.2 fun N => ?_
  have hN : 0 < (N : ℝ) + 1 := by positivity
  filter_upwards [mesh_tendsto_zero.eventually_lt_const
    (show 0 < t / 2 / ((N : ℝ) + 1) by positivity),
    hn.eventually_const_lt (half_lt_self ht)] with ε hε hnε
  by_contra! h
  have hc : (n ε : ℝ) ≤ (N : ℝ) := by exact_mod_cast h.le
  have he : 0 < ε.val := ε.property
  have hsmall : ε.val * ((N : ℝ) + 1) < t / 2 := (lt_div_iff₀ hN).mp hε
  have hle : ε.val * (n ε : ℝ) ≤ ε.val * ((N : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left (hc.trans (by linarith)) he.le
  exact (not_lt_of_ge (hle.trans hsmall.le)) hnε

private theorem meshConstant_tendstoInMeasure {a : TASEP.Positive → ℝ} {b : ℝ}
    (ha : Tendsto a positiveAtZero (𝓝 b)) :
    TendstoInMeasure geometricSequence (fun ε (_ : ℕ → ℕ) => a ε) positiveAtZero
      (fun _ => b) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro d hd
  refine tendsto_const_nhds.congr' ?_
  have h := (ha.sub_const b).norm
  simp only [sub_self, norm_zero] at h
  filter_upwards [h.eventually_lt_const hd] with ε hε
  rw [show {x : ℕ → ℕ | d ≤ ‖a ε - b‖} = ∅ by
    ext w
    exact iff_false_intro (not_le.mpr hε), measureReal_empty]

private noncomputable def scaledPrefix (n : TASEP.Positive → ℕ) (ε : TASEP.Positive)
    (w : ℕ → ℕ) : ℝ :=
  Real.sqrt ε.val * geometricPrefix (n ε) w

private theorem scaledPrefix_measurable (n : TASEP.Positive → ℕ) (ε : TASEP.Positive) :
    Measurable (scaledPrefix n ε) :=
  (geometricPrefix_measurable (n ε)).const_mul _

private theorem scaledPrefix_eq (n : TASEP.Positive → ℕ) (ε : TASEP.Positive)
    (w : ℕ → ℕ) :
    Real.sqrt (ε.val * (n ε : ℝ)) * geometricNormalizedPrefix (n ε) w = scaledPrefix n ε w := by
  by_cases h : n ε = 0
  · simp [geometricNormalizedPrefix, scaledPrefix, geometricPrefix, h]
  · have hs : Real.sqrt (n ε : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero h))
    rw [geometricNormalizedPrefix, scaledPrefix, Real.sqrt_mul (le_of_lt ε.property),
      mul_assoc, ← mul_assoc (Real.sqrt (n ε : ℝ)), mul_inv_cancel₀ hs, one_mul]

private theorem scaledPrefix_tendsto_positive {t : ℝ} (ht : 0 < t)
    {n : TASEP.Positive → ℕ}
    (hn : Tendsto (fun ε => ε.val * (n ε : ℝ)) positiveAtZero (𝓝 t)) :
    TendstoInDistribution (scaledPrefix n) positiveAtZero (fun x : ℝ => Real.sqrt t * x)
      (fun _ => geometricSequence) (gaussianReal 0 2) := by
  have hclt : TendstoInDistribution (fun ε => geometricNormalizedPrefix (n ε)) positiveAtZero id
      (fun _ => geometricSequence) (gaussianReal 0 2) :=
    ⟨fun ε => (geometricNormalizedPrefix_measurable (n ε)).aemeasurable,
      measurable_id.aemeasurable, geometricPrefix_clt.tendsto.comp
        (blockLength_tendsto_atTop ht hn)⟩
  have hc := meshConstant_tendstoInMeasure ((Real.continuous_sqrt.tendsto t).comp hn)
  have h := hclt.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.2 * p.1) (by fun_prop) hc
    (fun _ => measurable_const.aemeasurable)
  exact h.congr (fun ε => ae_of_all _ (scaledPrefix_eq n ε)) (ae_of_all _ fun _ => rfl)

private theorem scaledPrefix_tendsto_zero {n : TASEP.Positive → ℕ}
    (hn : Tendsto (fun ε => ε.val * (n ε : ℝ)) positiveAtZero (𝓝 0)) :
    TendstoInDistribution (scaledPrefix n) positiveAtZero (fun _ : ℕ → ℕ => (0 : ℝ))
      (fun _ => geometricSequence) geometricSequence := by
  refine TendstoInMeasure.tendstoInDistribution_of_aemeasurable ?_
    (fun ε => (scaledPrefix_measurable n ε).aemeasurable) measurable_const.aemeasurable
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro d hd
  simp only [sub_zero]
  have h := (hn.const_mul (2 : ℝ)).div_const (d ^ 2)
  simp only [mul_zero, zero_div] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => by positivity) ?_
  intro ε
  have hp := measurePreserving_geometric_prefix (n ε)
  have hL2 : MemLp (geometricPrefix (n ε)) 2 geometricSequence := by
    rw [show geometricPrefix (n ε) = (fun w => geometricWalk w (n ε)) ∘
      (fun w : ℕ → ℕ => fun i : Fin (n ε) => w i.val) from funext (geometricPrefix_eq_walk (n ε))]
    exact (geometricWalk_memLp_two (n ε)).comp_measurePreserving hp
  have hi : Integrable (fun w => scaledPrefix n ε w ^ 2) geometricSequence :=
    (memLp_two_iff_integrable_sq (scaledPrefix_measurable n ε).aestronglyMeasurable).1
      (hL2.const_mul _)
  have he : (∫ w, scaledPrefix n ε w ^ 2 ∂geometricSequence) = 2 * (ε.val * (n ε : ℝ)) := by
    simp_rw [scaledPrefix, mul_pow, Real.sq_sqrt ε.property.le, integral_const_mul,
      geometricPrefix_eq_walk]
    rw [← integral_map hp.measurable.aemeasurable
      ((geometricWalk_measurable (n := n ε) (n ε)).pow_const 2).aestronglyMeasurable,
      hp.map_eq, geometricWalk_secondMoment]
    ring
  have htail : {w | d ≤ ‖scaledPrefix n ε w‖} = {w | d ^ 2 ≤ scaledPrefix n ε w ^ 2} := by
    ext w
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, sq_le_sq, abs_of_pos hd]
  change geometricSequence.real {w | d ≤ ‖scaledPrefix n ε w‖} ≤
    2 * (ε.val * (n ε : ℝ)) / d ^ 2
  rw [htail, le_div_iff₀ (sq_pos_of_pos hd), mul_comm, ← he]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi (d ^ 2)

/-- The law of the finite walk sum scaled by the square root of the mesh. -/
noncomputable def geometricScaledLaw (ε : TASEP.Positive) (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(geometricSteps n).map (fun w => Real.sqrt ε.val * geometricWalk w n),
    inferInstance⟩

private theorem scaledPrefix_law (n : TASEP.Positive → ℕ) (ε : TASEP.Positive) :
    geometricSequence.map (scaledPrefix n ε) = (geometricScaledLaw ε (n ε) : Measure ℝ) := by
  have h := measurePreserving_geometric_prefix (n ε)
  change geometricSequence.map (scaledPrefix n ε) =
    (geometricSteps (n ε)).map (fun w => Real.sqrt ε.val * geometricWalk w (n ε))
  rw [← h.map_eq, Measure.map_map ((geometricWalk_measurable (n ε)).const_mul _) h.measurable]
  congr 1
  funext w
  rw [Function.comp_apply, scaledPrefix, geometricPrefix_eq_walk]

theorem tendsto_geometricScaledLaw {t : ℝ} (ht : 0 ≤ t) (n : TASEP.Positive → ℕ)
    (hn : Tendsto (fun ε => ε.val * (n ε : ℝ)) positiveAtZero (𝓝 t)) :
    Tendsto (fun ε => geometricScaledLaw ε (n ε)) positiveAtZero
      (𝓝 ⟨gaussianReal 0 (Real.toNNReal (2 * t)), inferInstance⟩) := by
  by_cases h : t = 0
  · subst t
    have hc := (scaledPrefix_tendsto_zero hn).tendsto
    have hlim : (⟨geometricSequence.map (fun _ : ℕ → ℕ => (0 : ℝ)), inferInstance⟩ :
        ProbabilityMeasure ℝ) = ⟨gaussianReal 0 (Real.toNNReal (2 * 0)), inferInstance⟩ := by
      apply ProbabilityMeasure.toMeasure_injective
      change geometricSequence.map (fun _ : ℕ → ℕ => (0 : ℝ)) = _
      simp [Measure.map_const, gaussianReal_zero_var]
    rw [hlim] at hc
    apply hc.congr
    intro ε
    apply ProbabilityMeasure.toMeasure_injective
    exact scaledPrefix_law n ε
  · have hc := (scaledPrefix_tendsto_positive (lt_of_le_of_ne ht (Ne.symm h)) hn).tendsto
    have hlim : (⟨(gaussianReal 0 2).map (fun x : ℝ => Real.sqrt t * x), inferInstance⟩ :
        ProbabilityMeasure ℝ) = ⟨gaussianReal 0 (Real.toNNReal (2 * t)), inferInstance⟩ := by
      apply ProbabilityMeasure.toMeasure_injective
      change (gaussianReal 0 2).map (fun x : ℝ => Real.sqrt t * x) = _
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (mul_nonneg zero_le_two ht)]
      change Real.sqrt t ^ 2 * 2 = 2 * t
      rw [Real.sq_sqrt ht, mul_comm]
    rw [hlim] at hc
    apply hc.congr
    intro ε
    apply ProbabilityMeasure.toMeasure_injective
    exact scaledPrefix_law n ε

end KPZDirectedLandscape.KPZFixedPoint
