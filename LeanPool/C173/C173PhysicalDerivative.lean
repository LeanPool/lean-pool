/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173PhysicalFrozenDrift
public import LeanPool.C173.C173DerivativeFromMoments

/-! The weighted right generator derivative for the literal Gibbs-started additive diffusion. -/

@[expose] public section

open MeasureTheory ProbabilityTheory MvPolynomial Filter Set C173CollectiveCommutator
open scoped Topology NNReal

namespace C173

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- A past weight independent of the future scaled Brownian step may be carried
through differentiation of the actual polynomial observation at any interior time. -/
theorem physical_weighted_rightDerivative {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsPreBrownianReal (W i) μ)
    (hCoordinates : iIndepFun (fun i w t ↦ W i t w) μ)
    (K : ι → ι → ℝ) (g h : ι → ℝ) (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T)
    (y : Ω → ℝ → ι → ℝ) (hStart : HasLaw (fun w ↦ y w 0) (gibbsMeasure g h K T) μ)
    {H a : ℝ} (ha : 0 ≤ a) (haH : a < H)
    (hNoiseJoint : AEStronglyMeasurable (fun z : Ω × ℝ ↦ additiveNoise W T z.1 z.2)
      (μ.prod (volume.restrict (Ioc 0 H))))
    (hStateJoint : AEStronglyMeasurable (fun z : Ω × ℝ ↦ y z.1 z.2 + additiveNoise W T z.1 z.2)
      (μ.prod (volume.restrict (Ioc 0 H))))
    (hState : ∀ t ∈ Icc 0 H, AEStronglyMeasurable (fun w ↦ y w t + additiveNoise W T w t) μ)
    (hPath : ∀ᵐ w ∂μ, ContinuousOn (additiveNoise W T w) (Icc 0 H) ∧
      ∀ s ∈ Icc 0 H, ∀ i, HasDerivAt (fun v ↦ y w v i)
        (Pathwise.drift K g h (y w s + additiveNoise W T w s) i) s)
    {A : Ω → ℝ} (hA : HasAllMoments μ A)
    (hPast : ∀ b ∈ Ioc a H,
      IndepFun (fun w ↦ (A w, y w a + additiveNoise W T w a))
        (fun w ↦ additiveNoise W T w b - additiveNoise W T w a) μ)
    (p : Poly ι) :
    HasDerivWithinAt (fun s ↦ ∫ w, A w * eval (y w (a + s) + additiveNoise W T w (a + s)) p ∂μ)
      (∫ w, A w * eval (y w a + additiveNoise W T w a)
        (-(physicalOp T (ScalarExtractor.force K g h) p)) ∂μ) (Ici 0) 0 := by
  let X (t : ℝ) (w : Ω) := y w t + additiveNoise W T w t
  let Z (s : ℝ) (w : Ω) := additiveNoise W T w (a + s) - additiveNoise W T w a
  let R (s : ℝ) (w : Ω) := -(∫ t in a..a+s, quarticForce K g h (X t w))
  let B (i : ι) : Poly ι := -ScalarExtractor.force K g h i
  let δ : ℝ := min (H - a) 1
  have hδ : 0 < δ := lt_min (sub_pos.mpr haH) zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hscope (s : ℝ) (hs : s ∈ Ioo 0 δ) : a < a + s ∧ a + s ≤ H ∧ a + s - a ≤ 1 := by
    have hsH : s ≤ H - a := hs.2.le.trans (min_le_left _ _)
    have hsmall : s ≤ 1 := hs.2.le.trans hδ₁
    exact ⟨lt_add_of_pos_right a hs.1, by linarith, by linarith⟩
  have ha0 : a ∈ Icc 0 H := ⟨ha, haH.le⟩
  have hForceJoint : AEStronglyMeasurable (fun z : Ω × ℝ ↦ quarticForce K g h (X z.2 z.1))
      (μ.prod (volume.restrict (Ioc 0 H))) :=
    (continuous_quarticForce K g h).comp_aestronglyMeasurable hStateJoint
  have hXR := gibbsBrownian_uniformRadiusMoments hW g h K hg hT y hStart hNoiseJoint hState hPath
  have hXnorm (q : ℝ) (hq : 1 ≤ q) : Integrable (fun w ↦ ‖X a w‖ ^ q) μ := by
    obtain ⟨_, _, hNorm⟩ :=
      uniform_stateSupNorm_moments (fun t : Icc (0 : ℝ) H ↦ hState t t.property) hXR hq
    exact (hNorm ⟨a, ha0⟩).1
  have hZG (s : ℝ) (hs : s ∈ Ioo 0 δ) : ∃ v : ℝ≥0, (v : ℝ) = 2 * T * s ∧
      IndepFun (fun w ↦ (A w, X a w)) (Z s) μ ∧
      (∀ i, HasLaw (fun w ↦ Z s w i) (gaussianReal 0 v) μ) ∧ iIndepFun (fun i w ↦ Z s w i) μ := by
    obtain ⟨v, hv, hLaw, hIndep⟩ :=
      additiveNoise_increment_gaussian hW hCoordinates hT.le ha (hscope s hs).1.le
    refine ⟨v, by simpa only [add_sub_cancel_left] using hv,
      hPast (a + s) ⟨(hscope s hs).1, (hscope s hs).2.1⟩, hLaw, hIndep⟩
  have hZmeas (s : ℝ) (hs : s ∈ Ioo 0 δ) : AEStronglyMeasurable (Z s) μ := by
    obtain ⟨_, _, _, hZ, _⟩ := hZG s hs
    exact (AEMeasurable.of_eval fun i ↦ (hZ i).aemeasurable).aestronglyMeasurable
  have hRmeas (s : ℝ) (hs : s ∈ Ioo 0 δ) : AEStronglyMeasurable (R s) μ := by
    obtain ⟨hab, hb, _⟩ := hscope s hs
    exact (aestronglyMeasurable_physical_force_integral hW T K g h y ha hab.le hb hPath
      (hState a ha0) (hState (a+s) ⟨ha.trans hab.le, hb⟩)).neg
  let N (q : ℝ) := (Fintype.card ι : ℝ) * |Real.sqrt (2 * T)| ^ q * ∫ x, |x| ^ q ∂gaussianReal 0 1
  have hN (q : ℝ) : 0 ≤ N q := by
    dsimp [N]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hsde : ∀ s ∈ Icc 0 δ, ∀ᵐ w ∂μ, X (a + s) w - X a w = Z s w + R s w := by
    intro s hs
    filter_upwards [ae_physical_increment_eq_noise_sub_force W T K g h y hPath] with w hw
    have hb : a + s ≤ H := by linarith [hs.2.trans (min_le_left (H - a) 1)]
    have he := (hw ha (le_add_of_nonneg_right hs.1) hb).2
    rw [← additiveNoise_increment_eq_scaled] at he
    simpa only [X, Z, R, sub_eq_add_neg] using he
  have hZm : IncrementMomentScale μ δ (1 / 2) Z := by
    intro q hq
    refine ⟨N q, hN q, fun s hs ↦ ?_⟩
    have hcase := additiveNoise_increment_moment_bound hW T (lt_of_lt_of_le zero_lt_one hq)
      ha (hscope s hs).1.le
    simpa only [N, Z, add_sub_cancel_left, one_div_mul_eq_div] using hcase
  have hDR (q : ℝ) (hq : 1 ≤ q) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Ioo 0 δ,
      (Integrable (fun w ↦ ‖Z s w + R s w‖ ^ q) μ ∧
        (∫ w, ‖Z s w + R s w‖ ^ q ∂μ) ≤
          ((2 : ℝ) ^ q * (3 : ℝ) ^ (q - 1) * (N q + M)) * s ^ (q / 2)) ∧
      (Integrable (fun w ↦ ‖R s w‖ ^ q) μ ∧ (∫ w, ‖R s w‖ ^ q ∂μ) ≤ M * s ^ q) := by
    obtain ⟨M, hM, hforce⟩ := gibbsBrownian_forceMoments_uniform hW g h K hg hT y hStart hq
      hNoiseJoint hState hPath
    refine ⟨M, hM, fun s hs ↦ ?_⟩
    obtain ⟨hab, hb, hsmall⟩ := hscope s hs
    have hsub : Ioc a (a+s) ⊆ Ioc 0 H := fun _ ht ↦ ⟨ha.trans_lt ht.1, ht.2.trans hb⟩
    have hJoint := hForceJoint.mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_mono_set _ hsub))
    obtain ⟨hDi, hDb, hRi, hRb⟩ := physical_stateAndDrift_increments hW T K g h y hPath hState
      ha hab hb hsmall hq hM hJoint hforce
    have heq := (hsde s ⟨hs.1.le, hs.2.le⟩).mono fun _ hw ↦ congrArg (fun v : ι → ℝ ↦ ‖v‖ ^ q) hw
    refine ⟨⟨hDi.congr heq, ?_⟩, hRi, ?_⟩
    · rw [← integral_congr_ae heq]
      simpa only [N, X, add_sub_cancel_left] using hDb
    · simpa only [R, X, add_sub_cancel_left, mul_comm] using hRb
  have hDm : IncrementMomentScale μ δ (1 / 2) (fun s w ↦ Z s w + R s w) := by
    intro q hq
    obtain ⟨M, hM, hh⟩ := hDR q hq
    refine ⟨(2 : ℝ) ^ q * (3 : ℝ) ^ (q - 1) * (N q + M), by positivity, fun s hs ↦ ?_⟩
    simpa only [one_div_mul_eq_div] using (hh s hs).1
  have hRm : IncrementMomentScale μ δ 1 R := by
    intro q hq
    obtain ⟨M, hM, hh⟩ := hDR q hq
    exact ⟨M, hM, fun s hs ↦ by simpa only [one_mul] using (hh s hs).2⟩
  obtain ⟨L, hL, hf⟩ := physical_frozenDrift_second_moment hW g h K hg hT y hStart
    hNoiseJoint hState hPath hForceJoint
  have hFreeze : ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Ioo 0 δ,
      Integrable (fun w ↦ ‖R s w - s • fun i ↦ eval (X a w) (B i)‖ ^ (2 : ℕ)) μ ∧
      (∫ w, ‖R s w - s • fun i ↦ eval (X a w) (B i)‖ ^ (2 : ℕ) ∂μ) ≤ L * s ^ (3 : ℕ) := by
    refine ⟨L, hL, fun s hs ↦ ?_⟩
    have hB (w : Ω) : (fun i ↦ eval (X a w) (B i)) = -quarticForce K g h (X a w) := by
      funext i
      simp only [B, map_neg, Pi.neg_apply, quarticForce_eq_eval]
    obtain ⟨hab, hb, hsmall⟩ := hscope s hs
    simpa only [R, X, hB, add_sub_cancel_left, ← Real.rpow_natCast] using hf ha hab hb hsmall
  have hZ0 : Z 0 = 0 := by funext w; simp [Z]
  have hR0 : R 0 = 0 := by funext w; simp [R]
  have hDeriv := weightedDerivative_from_increment_moments hδ hδ₁ p B Z R hZ0 hR0 hA
    (hState a ha0) hXnorm hZmeas hRmeas hZG hZm hRm hDm hFreeze
  simp_rw [B, diffusionPolynomial_eq_neg_physicalOp] at hDeriv
  apply hDeriv.congr_of_eventuallyEq_of_mem _ (self_mem_Ici (a := (0 : ℝ)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with s hs₀ hs₁
  apply integral_congr_ae
  filter_upwards [hsde s ⟨hs₀, hs₁.le⟩] with w hw
  rw [sub_eq_iff_eq_add] at hw
  change A w * eval (X (a+s) w) p = A w * eval (X a w + (Z s w + R s w)) p
  rw [hw, add_comm (Z s w + R s w)]

end C173
