/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.HasWeakGradient
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mollification on the coordinate carrier
-/

public section

open MeasureTheory Filter Topology Metric
open scoped Convolution ContDiff ENNReal NNReal

namespace PLaplace

/-- Convolution with a normalized bump does not increase the `Lᵖ` norm for `1 ≤ p < ∞`. -/
theorem eLpNorm_mollify_le {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (ρ : ContDiffBump (0 : Fin n → ℝ))
    {f : (Fin n → ℝ) → E} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) p volume ≤
      eLpNorm f p volume := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hq1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp hp1
    rwa [ENNReal.toReal_one] at this
  have hq0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hq1
  have hρm : Measurable fun t => ‖ρ.normed volume t‖ₑ := ρ.continuous_normed.measurable.eNorm
  have hρ1 : ∫⁻ t, ‖ρ.normed volume t‖ₑ = 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal (ρ.integrable_normed (μ := volume))
      (Eventually.of_forall fun t => ρ.nonneg_normed t)
    rw [ρ.integral_normed, ENNReal.ofReal_one] at h
    rw [h]
    exact lintegral_congr fun t => Real.eNorm_of_nonneg (ρ.nonneg_normed t)
  have hfs : ∀ x, AEMeasurable (fun t => ‖f (x - t)‖ₑ) volume := fun x =>
    (hf.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_left_of_right_invariant volume x)).eNorm
  have hpt : ∀ x, ‖(ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x‖ₑ ^ p.toReal ≤
      ∫⁻ t, ‖ρ.normed volume t‖ₑ * ‖f (x - t)‖ₑ ^ p.toReal := by
    intro x
    have h1 : ‖(ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x‖ₑ ≤
        ∫⁻ t, ‖ρ.normed volume t‖ₑ * ‖f (x - t)‖ₑ := by
      rw [convolution_def]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
      refine lintegral_congr fun t => ?_
      rw [ContinuousLinearMap.lsmul_apply, eNorm_smul]
    have hb : 0 ≤ 1 - 1 / p.toReal := by
      rw [sub_nonneg]
      exact (div_le_one hq0).2 hq1
    have h2 := ENNReal.lintegral_mul_norm_pow_le (μ := volume)
      (f := fun t => ‖ρ.normed volume t‖ₑ * ‖f (x - t)‖ₑ ^ p.toReal)
      (g := fun t => ‖ρ.normed volume t‖ₑ)
      (hρm.aemeasurable.mul ((hfs x).pow_const p.toReal)) hρm.aemeasurable
      (p := 1 / p.toReal) (q := 1 - 1 / p.toReal) (by positivity) hb (by ring)
    have hint : ∀ t, (‖ρ.normed volume t‖ₑ * ‖f (x - t)‖ₑ ^ p.toReal) ^ (1 / p.toReal) *
        ‖ρ.normed volume t‖ₑ ^ (1 - 1 / p.toReal) = ‖ρ.normed volume t‖ₑ * ‖f (x - t)‖ₑ := by
      intro t
      have hs : 1 / p.toReal + (1 - 1 / p.toReal) = 1 := by ring
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq0.ne', ENNReal.rpow_one, mul_right_comm,
        ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hb, hs, ENNReal.rpow_one]
    simp only [hint, hρ1, ENNReal.one_rpow, mul_one] at h2
    calc ‖(ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x‖ₑ ^ p.toReal
        ≤ ((∫⁻ t, ‖ρ.normed volume t‖ₑ * ‖f (x - t)‖ₑ ^ p.toReal) ^ (1 / p.toReal)) ^
            p.toReal :=
          ENNReal.rpow_le_rpow (h1.trans h2) hq0.le
      _ = ∫⁻ t, ‖ρ.normed volume t‖ₑ * ‖f (x - t)‖ₑ ^ p.toReal := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have hmeas : AEMeasurable (Function.uncurry fun x t =>
      ‖ρ.normed volume t‖ₑ * ‖f (x - t)‖ₑ ^ p.toReal) (volume.prod volume) :=
    (hρm.comp measurable_snd).aemeasurable.mul
      ((hf.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)).eNorm.pow_const p.toReal)
  have hlin : ∫⁻ x, ‖(ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x‖ₑ ^ p.toReal ≤
      ∫⁻ x, ‖f x‖ₑ ^ p.toReal := by
    calc ∫⁻ x, ‖(ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x‖ₑ ^ p.toReal
        ≤ ∫⁻ x, ∫⁻ t, ‖ρ.normed volume t‖ₑ * ‖f (x - t)‖ₑ ^ p.toReal := lintegral_mono hpt
      _ = ∫⁻ t, ∫⁻ x, ‖ρ.normed volume t‖ₑ * ‖f (x - t)‖ₑ ^ p.toReal :=
          lintegral_lintegral_swap hmeas
      _ = ∫⁻ t, ‖ρ.normed volume t‖ₑ * ∫⁻ x, ‖f x‖ₑ ^ p.toReal := by
          refine lintegral_congr fun t => ?_
          rw [lintegral_const_mul' _ _ eNorm_ne_top,
            lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ ^ p.toReal) t]
      _ = ∫⁻ x, ‖f x‖ₑ ^ p.toReal := by
          rw [lintegral_mul_const _ hρm, hρ1, one_mul]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
      (AEStronglyMeasurable.convolution (L := ContinuousLinearMap.lsmul ℝ ℝ)
        ρ.continuous_normed.aestronglyMeasurable hf),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf]
  exact ENNReal.rpow_le_rpow hlin (by positivity)

/-- Mollifying a continuous compactly supported function converges in `Lᵖ`, `p < ∞`. -/
theorem tendsto_mollify_of_continuous {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ≥0∞} (hp : p ≠ ⊤)
    {ρ : ℕ → ContDiffBump (0 : Fin n → ℝ)} (hρ : Tendsto (fun k => (ρ k).rOut) atTop (𝓝 0))
    {g : (Fin n → ℝ) → E} (hgc : HasCompactSupport g) (hg : Continuous g) :
    Tendsto (fun k => eLpNorm
      ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g - g) p volume)
      atTop (𝓝 0) := by
  have hLc : IsCompact (cthickening 1 (tsupport g)) := hgc.isCompact.cthickening
  have hc_top : volume (cthickening 1 (tsupport g)) ^ (1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hLc.measure_lt_top.ne
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hF : Tendsto (fun η : ℝ => ENNReal.ofReal η * volume (cthickening 1 (tsupport g)) ^
      (1 / p.toReal)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ => ENNReal.ofReal η) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hc_top)
  obtain ⟨η, hηε, hη⟩ := ((hF.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  have hη0 : (0 : ℝ) < η := hη
  obtain ⟨δ, hδ, hgδ⟩ :=
    Metric.uniformContinuous_iff.1 (hgc.uniformContinuous_of_continuous hg) η hη0
  filter_upwards [hρ.eventually (gt_mem_nhds (lt_min hδ one_pos))] with k hk
  have hkδ : (ρ k).rOut < δ := lt_of_lt_of_le hk (min_le_left _ _)
  have hk1 : (ρ k).rOut < 1 := lt_of_lt_of_le hk (min_le_right _ _)
  have hm : Continuous ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
    (ρ k).hasCompactSupport_normed.continuous_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (ρ k).continuous_normed hg.locallyIntegrable
  have hgL : ∀ x, x ∉ cthickening 1 (tsupport g) → g x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (self_subset_cthickening _ h)
  have hmL : ∀ x, x ∉ cthickening 1 (tsupport g) →
      ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x = 0 := by
    intro x hx
    have h0 : ∀ y ∈ ball x (ρ k).rOut, g y = g x := by
      intro y hy
      rw [hgL x hx]
      refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
      refine mem_cthickening_of_dist_le x y 1 _ h ?_
      rw [dist_comm]
      exact (mem_ball.1 hy).le.trans hk1.le
    rw [(ρ k).normed_convolution_eq_right h0, hgL x hx]
  have hbound : ∀ x, dist (((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
      (g x) ≤ η := fun x =>
    (ρ k).dist_normed_convolution_le hg.aestronglyMeasurable fun y hy =>
      (hgδ (lt_trans (mem_ball.1 hy) hkδ)).le
  refine (eLpNorm_sub_le_of_dist_bdd volume hp hLc.measurableSet.nullMeasurableSet hη0.le
    (hm.sub hg).aestronglyMeasurable hbound ?_ ?_).trans hηε.le
  · intro x hx
    by_contra h
    exact hx (hmL x h)
  · intro x hx
    by_contra h
    exact hx (hgL x h)

/-- Mollifying an `Lᵖ` function with bumps of outer radii tending to zero
converges to the function in `Lᵖ` for `1 ≤ p < ∞`. -/
theorem tendsto_mollify {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {ρ : ℕ → ContDiffBump (0 : Fin n → ℝ)} (hρ : Tendsto (fun k => (ρ k).rOut) atTop (𝓝 0))
    {f : (Fin n → ℝ) → E} (hf : MemLp f p volume) :
    Tendsto (fun k => eLpNorm
      ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f - f) p volume)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have ha : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hb : 0 < ε / 2 / 2 := ENNReal.half_pos ha.ne'
  obtain ⟨g, hgc, hfg, hg, hgm⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le hp hb.ne'
  filter_upwards [ENNReal.tendsto_nhds_zero.1
    (tendsto_mollify_of_continuous hp hρ hgc hg) (ε / 2) ha] with k hk
  have hfg_loc : LocallyIntegrable (f - g) volume := (hf.sub hgm).locallyIntegrable hp1
  have hg_loc : LocallyIntegrable g volume := hg.locallyIntegrable
  have hex1 : ConvolutionExists ((ρ k).normed volume) (f - g)
      (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    (ρ k).hasCompactSupport_normed.convolutionExists_left (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ k).continuous_normed hfg_loc
  have hex2 : ConvolutionExists ((ρ k).normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    (ρ k).hasCompactSupport_normed.convolutionExists_left (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ k).continuous_normed hg_loc
  have hsplit : (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f - f =
      (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g) +
        ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g - g) + (g - f) := by
    have h := hex1.distrib_add hex2
    rw [sub_add_cancel] at h
    rw [h]
    abel
  have hY : eLpNorm ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g)) p
      volume ≤ ε / 2 / 2 :=
    (eLpNorm_mollify_le hp1 hp (ρ k) (hf.sub hgm).aestronglyMeasurable).trans hfg
  have hgf : eLpNorm (g - f) p volume ≤ ε / 2 / 2 := by
    rw [eLpNorm_sub_comm]
    exact hfg
  rw [hsplit]
  calc eLpNorm ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g) +
        ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g - g) + (g - f)) p volume
      ≤ eLpNorm ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g)) p volume +
          eLpNorm ((ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g - g) p volume +
          eLpNorm (g - f) p volume :=
        (eLpNorm_add_le hp1).trans (add_le_add (eLpNorm_add_le hp1) le_rfl)
    _ ≤ ε / 2 / 2 + ε / 2 + ε / 2 / 2 := add_le_add (add_le_add hY hk) hgf
    _ = ε := by
        rw [add_comm (ε / 2 / 2) (ε / 2), add_assoc, ENNReal.add_halves, ENNReal.add_halves]

/-- A mollification of a function vanishing off `K` vanishes off the `rOut`-thickening of `K`. -/
theorem mollify_eq_zero {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ : ContDiffBump (0 : Fin n → ℝ)) (K : Set (Fin n → ℝ))
    (h : (Fin n → ℝ) → E) (hK : ∀ y, y ∉ K → h y = 0) {x : Fin n → ℝ}
    (hx : x ∉ thickening ρ.rOut K) :
    (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x = 0 := by
  have h0 : ∀ t, ContinuousLinearMap.lsmul ℝ ℝ (ρ.normed volume t) (h (x - t)) = 0 := by
    intro t
    by_cases ht : ρ.normed volume t = 0
    · simp [ht]
    · have ht' : t ∈ ball (0 : Fin n → ℝ) ρ.rOut := by
        rw [← ρ.support_normed_eq (μ := volume)]
        exact ht
      have hxt : x - t ∉ K := fun hK => hx (mem_thickening_iff.2 ⟨x - t, hK, by
        rw [dist_eq_norm, sub_sub_cancel]
        exact mem_ball_zero_iff.1 ht'⟩)
      simp [hK _ hxt]
  simp only [convolution_def, h0, integral_zero]

/-- If the bump has outer radius at most `r`, mollification of a function vanishing
off `K` vanishes outside the closed `r`-thickening of `K`. -/
theorem mollify_eq_zero_of_notMem_cthickening {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (ρ : ContDiffBump (0 : Fin n → ℝ)) {K : Set (Fin n → ℝ)} {h : (Fin n → ℝ) → E}
    (hK : ∀ s, s ∉ K → h s = 0) {r : ℝ} (hr : ρ.rOut ≤ r) {x : Fin n → ℝ}
    (hx : x ∉ cthickening r K) :
    (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x = 0 :=
  mollify_eq_zero ρ K h hK fun h' =>
    hx (thickening_subset_cthickening _ _ (thickening_mono hr K h'))

/-- The topological support of the mollification lies in the closed thickening of
`K` by the bump’s outer radius when the function vanishes off `K`. -/
theorem tsupport_mollify_subset {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ : ContDiffBump (0 : Fin n → ℝ)) {K : Set (Fin n → ℝ)}
    {h : (Fin n → ℝ) → E} (hK : ∀ s, s ∉ K → h s = 0) :
    tsupport (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) ⊆
      cthickening ρ.rOut K :=
  closure_minimal (fun x hx => by
    by_contra h'
    exact hx (mollify_eq_zero_of_notMem_cthickening ρ hK le_rfl h')) isClosed_cthickening

/-- The derivative of the mollification of `φ` at a point `x` whose closed `rOut`-ball lies in
`Q` is the mollification of the weak gradient `Φ`: the derivative falls on the kernel, and the
reflected kernel is a test function in `Q`. -/
theorem fderiv_mollify {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} {Φ : (Fin n → ℝ) → (Fin n → ℝ)} (hW : HasWeakGradient Q φ Φ)
    (hφQ : ∀ y, y ∉ (Q : Set (Fin n → ℝ)) → φ y = 0)
    (hΦQ : ∀ y, y ∉ (Q : Set (Fin n → ℝ)) → Φ y = 0)
    (hφloc : LocallyIntegrable φ volume) (hΦloc : LocallyIntegrable Φ volume)
    (ρ : ContDiffBump (0 : Fin n → ℝ)) (x : Fin n → ℝ)
    (hx : closedBall x ρ.rOut ⊆ (Q : Set (Fin n → ℝ))) (i : Fin n) :
    fderiv ℝ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x (Pi.single i 1) =
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Φ) x i := by
  have hρs : ContDiff ℝ ∞ (ρ.normed volume) := ρ.contDiff_normed (n := ⊤)
  -- the reflected kernel `ψ s = ρ (x - s)` is a test function in `Q`
  have hψs : ContDiff ℝ ∞ fun s => ρ.normed volume (x - s) :=
    hρs.comp (contDiff_const.sub contDiff_id)
  have hψsupp : tsupport (fun s => ρ.normed volume (x - s)) ⊆ closedBall x ρ.rOut := by
    refine closure_minimal (fun s hs => ?_) isClosed_closedBall
    have h1 : x - s ∈ ball (0 : Fin n → ℝ) ρ.rOut := by
      rw [← ρ.support_normed_eq (μ := volume)]
      exact hs
    rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm] at h1
    exact mem_closedBall.2 h1.le
  have hψc : HasCompactSupport fun s => ρ.normed volume (x - s) :=
    (isCompact_closedBall x ρ.rOut).of_isClosed_subset (isClosed_tsupport _) hψsupp
  have hdψ : ∀ s, fderiv ℝ (fun s => ρ.normed volume (x - s)) s (Pi.single i 1) =
      -fderiv ℝ (ρ.normed volume) (x - s) (Pi.single i 1) := by
    intro s
    have h1 : HasFDerivAt (ρ.normed volume) (fderiv ℝ (ρ.normed volume) (x - s)) (x - s) :=
      (hρs.differentiable (by simp) (x - s)).hasFDerivAt
    have h2 : HasFDerivAt (fun s : Fin n → ℝ => x - s)
        (-ContinuousLinearMap.id ℝ (Fin n → ℝ)) s :=
      (hasFDerivAt_id s).const_sub x
    have h3 : HasFDerivAt (fun s => ρ.normed volume (x - s))
        ((fderiv ℝ (ρ.normed volume) (x - s)).comp (-ContinuousLinearMap.id ℝ (Fin n → ℝ))) s :=
      h1.comp s h2
    rw [h3.fderiv]
    simp
  have hwk := (hW i _ hψs hψc (hψsupp.trans hx)).2.2
  -- the derivative of the mollification
  have hd := ρ.hasCompactSupport_normed.hasFDerivAt_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (hρs.of_le (by simp)) hφloc x
  have hI := (ρ.hasCompactSupport_normed.fderiv ℝ).convolutionExists_left
    (L := (ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin n → ℝ))
    (hρs.continuous_fderiv (by simp)) hφloc x
  rw [hd.fderiv, convolution_def, ContinuousLinearMap.integral_apply hI]
  simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hsub1 := integral_sub_left_eq_self (fun s => fderiv ℝ (ρ.normed volume) (x - s)
    (Pi.single i 1) * φ s) volume x
  simp only [sub_sub_cancel] at hsub1
  rw [hsub1]
  -- the value side
  have h2 : ∫ s, fderiv ℝ (ρ.normed volume) (x - s) (Pi.single i 1) * φ s =
      -∫ s in (Q : Set (Fin n → ℝ)),
        φ s * fderiv ℝ (fun s => ρ.normed volume (x - s)) s (Pi.single i 1) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Q : Set (Fin n → ℝ)))
      (fun s hs => by rw [hφQ s hs, mul_zero]), ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [hdψ s]
    ring
  -- the gradient side
  have h4 : ∫ s in (Q : Set (Fin n → ℝ)), Φ s i * ρ.normed volume (x - s) =
      ∫ s, ρ.normed volume (x - s) * Φ s i := by
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := (Q : Set (Fin n → ℝ))) (fun s hs => by rw [hΦQ s hs]; simp))
    exact integral_congr_ae (Eventually.of_forall fun s => mul_comm _ _)
  have hVex := (ρ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) ρ.continuous_normed hΦloc x
  have h5 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integral_comp_comm
    hVex
  rw [convolution_def]
  simp only [ContinuousLinearMap.proj_apply, ContinuousLinearMap.lsmul_apply, Pi.smul_apply,
    smul_eq_mul] at h5 ⊢
  rw [← h5]
  have hsub2 := integral_sub_left_eq_self (fun s => ρ.normed volume (x - s) * Φ s i) volume x
  simp only [sub_sub_cancel] at hsub2
  rw [hsub2, h2, hwk, neg_neg, h4]

/-- If `f` is integrable on `L` and the mollifications of a continuous compactly supported `g`
all vanish off `L`, then `∫_S f (ρⱼ ⋆ g) → ∫_S f g`. -/
theorem tendsto_setIntegral_mul_mollify {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g) {ρ : ℕ → ContDiffBump (0 : Fin n → ℝ)}
    (hρ : Tendsto (fun j => (ρ j).rOut) atTop (𝓝 0)) {S L : Set (Fin n → ℝ)}
    (hLm : MeasurableSet L) (hf : IntegrableOn f L)
    (hL : ∀ j x, x ∉ L → ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x = 0)
    (hgL : ∀ x, x ∉ L → g x = 0) :
    Tendsto (fun j => ∫ x in S,
      f x * ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) atTop
      (𝓝 (∫ x in S, f x * g x)) := by
  have hfi : Integrable (L.indicator f) volume := (integrable_indicator_iff hLm).2 hf
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hgc
  have hcont : ∀ j, Continuous
      ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) := fun j =>
    (ρ j).hasCompactSupport_normed.continuous_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (ρ j).continuous_normed hg.locallyIntegrable
  have hb : ∀ j x,
      ‖((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ ≤ M := by
    intro j x
    rw [convolution_def]
    calc ‖∫ t, ContinuousLinearMap.lsmul ℝ ℝ ((ρ j).normed volume t) (g (x - t))‖
        ≤ ∫ t, M * (ρ j).normed volume t :=
          norm_integral_le_of_norm_le ((ρ j).integrable_normed.const_mul M)
            (Eventually.of_forall fun t => by
              rw [ContinuousLinearMap.lsmul_apply, norm_smul,
                Real.norm_of_nonneg ((ρ j).nonneg_normed t), mul_comm]
              exact mul_le_mul_of_nonneg_right (hM _) ((ρ j).nonneg_normed t))
      _ = M := by rw [integral_const_mul, (ρ j).integral_normed, mul_one]
  have e1 : (fun j => ∫ x in S,
      f x * ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) =
      fun j => ∫ x in S,
        L.indicator f x * ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
    funext j
    congr 1
    funext x
    by_cases hx : x ∈ L
    · rw [Set.indicator_of_mem hx]
    · rw [hL j x hx, mul_zero, mul_zero]
  have e2 : ∫ x in S, f x * g x = ∫ x in S, L.indicator f x * g x := by
    congr 1
    funext x
    by_cases hx : x ∈ L
    · rw [Set.indicator_of_mem hx]
    · rw [hgL x hx, mul_zero, mul_zero]
  rw [e1, e2]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖L.indicator f x‖ * M)
    (fun j => (hfi.aestronglyMeasurable.mul (hcont j).aestronglyMeasurable).restrict)
    (hfi.norm.mul_const M).restrict (fun j => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x =>
      (ContDiffBump.convolution_tendsto_right_of_continuous hρ hg x).const_mul _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb j x) (norm_nonneg _)

section L1Estimate

open ContinuousLinearMap Set
open scoped Pointwise

/-- The weak-gradient identity turns the derivative of a mollification into the mollification
of the weak gradient: `∫ V(t) ∂ᵢψ(y - t) dt = ∫ Gᵢ(t) ψ(y - t) dt`. -/
theorem weakGradient_convolution_identity {n : ℕ} {V : (Fin n → ℝ) → ℝ} {G : Fin n → (Fin n → ℝ)
    → ℝ}
    (hW : ∀ (i : Fin n) (φ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, V x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, G i x * φ x)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (y : Fin n → ℝ) (i : Fin n) :
    ∫ t, V t * fderiv ℝ ψ (y - t) (Pi.single i 1) = ∫ t, G i t * ψ (y - t) := by
  have hφ : ContDiff ℝ ∞ (fun t => ψ (y - t)) := hψ.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport (fun t => ψ (y - t)) :=
    hψc.comp_homeomorph (Homeomorph.subLeft y)
  have hd : ∀ t, fderiv ℝ (fun t => ψ (y - t)) t (Pi.single i 1) =
      -fderiv ℝ ψ (y - t) (Pi.single i 1) := by
    intro t
    have h1 : HasFDerivAt ψ (fderiv ℝ ψ (y - t)) (y - t) :=
      ((hψ.differentiable (by simp)) (y - t)).hasFDerivAt
    have h2 : HasFDerivAt (fun t => ψ (y - t))
        ((fderiv ℝ ψ (y - t)).comp (-ContinuousLinearMap.id ℝ (Fin n → ℝ))) t :=
      h1.comp t ((hasFDerivAt_id t).const_sub y)
    rw [h2.fderiv]
    simp
  have h := hW i _ hφ hφc
  simp_rw [hd, mul_neg, integral_neg] at h
  exact neg_injective h

/-- The directional derivative of a mollification `V ⋆ ψ`. -/
theorem fderiv_convolution_apply {n : ℕ} {V : (Fin n → ℝ) → ℝ} (hV : LocallyIntegrable V volume)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (y e : Fin n → ℝ) :
    (V ⋆[(lsmul ℝ ℝ).precompR (Fin n → ℝ), volume] fderiv ℝ ψ) y e =
      ∫ t, V t * fderiv ℝ ψ (y - t) e := by
  rw [convolution_precompR_apply _ hV (hψc.fderiv ℝ) (hψ.continuous_fderiv one_ne_zero) y e,
    convolution_def]
  simp

/-- A real linear functional on `ℝⁿ` in coordinates. -/
theorem clm_apply_eq_sum {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) (t : Fin n → ℝ) :
    L t = ∑ i, t i * L (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single t]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Young's inequality for `L¹` against a probability density. -/
theorem lintegral_enorm_convolution_le {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : Measurable F)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : Continuous ψ) (hψ1 : ∫⁻ x, ‖ψ x‖ₑ = 1) :
    ∫⁻ x, ‖(F ⋆[lsmul ℝ ℝ, volume] ψ) x‖ₑ ≤ ∫⁻ x, ‖F x‖ₑ := by
  calc ∫⁻ x, ‖(F ⋆[lsmul ℝ ℝ, volume] ψ) x‖ₑ
      ≤ ∫⁻ x, ∫⁻ t, ‖F t‖ₑ * ‖ψ (x - t)‖ₑ := by
        refine lintegral_mono fun x => ?_
        rw [convolution_def]
        refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
        simp
    _ = ∫⁻ t, ∫⁻ x, ‖F t‖ₑ * ‖ψ (x - t)‖ₑ := by
        refine lintegral_lintegral_swap ?_
        exact ((hF.comp measurable_snd).eNorm.mul
          (hψ.measurable.comp measurable_sub).eNorm).aemeasurable
    _ = ∫⁻ t, ‖F t‖ₑ := by
        refine lintegral_congr fun t => ?_
        rw [lintegral_const_mul (‖F t‖ₑ) (f := fun x => ‖ψ (x - t)‖ₑ)
          ((hψ.measurable.comp (measurable_sub_const t)).eNorm),
          lintegral_sub_right_eq_self (fun x => ‖ψ x‖ₑ) t, hψ1, mul_one]

/-- A normed bump function has total `L¹` mass one. -/
theorem lintegral_enorm_normed_bump {n : ℕ} (ρ : ContDiffBump (0 : Fin n → ℝ)) :
    ∫⁻ x, ‖ρ.normed volume x‖ₑ = 1 := by
  have h : ∀ x, ‖ρ.normed volume x‖ₑ = ENNReal.ofReal (ρ.normed volume x) := fun x => by
    rw [← ofReal_norm, Real.norm_of_nonneg (ρ.nonneg_normed x)]
  simp_rw [h]
  rw [← ofReal_integral_eq_lintegral_ofReal ρ.integrable_normed
    (Eventually.of_forall ρ.nonneg_normed), ρ.integral_normed, ENNReal.ofReal_one]

/-- The translation estimate for a mollification `w = V ⋆ ψ`:
`∫ |w(x - t) - w(x)| dx ≤ ‖t‖ ∑ᵢ ∫ |Gᵢ|`. -/
theorem lintegral_enorm_sub_translate_le_of_smooth_kernel {n : ℕ} {V : (Fin n → ℝ) → ℝ} {G : Fin
    n → (Fin n → ℝ) → ℝ}
    (hV : Integrable V volume) (hGm : ∀ i, Measurable (G i))
    (hGi : ∀ i, Integrable (G i) volume)
    (hW : ∀ (i : Fin n) (φ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, V x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, G i x * φ x)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫⁻ x, ‖ψ x‖ₑ = 1) (t : Fin n → ℝ) :
    ∫⁻ x, ‖(V ⋆[lsmul ℝ ℝ, volume] ψ) (x - t) - (V ⋆[lsmul ℝ ℝ, volume] ψ) x‖ₑ ≤
      ‖t‖ₑ * ∑ i, ∫⁻ x, ‖G i x‖ₑ := by
  set w := V ⋆[lsmul ℝ ℝ, volume] ψ with hw_def
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  set D := V ⋆[(lsmul ℝ ℝ).precompR (Fin n → ℝ), volume] fderiv ℝ ψ with hD_def
  have hD : ∀ y, HasFDerivAt w (D y) y := fun y =>
    hψc.hasFDerivAt_convolution_right _ hV.locallyIntegrable hψ1' y
  have hDc : Continuous D := (hψc.fderiv ℝ).continuous_convolution_right _ hV.locallyIntegrable
    (hψ1'.continuous_fderiv one_ne_zero)
  set H : Fin n → (Fin n → ℝ) → ℝ := fun i => G i ⋆[lsmul ℝ ℝ, volume] ψ with hH_def
  have hHc : ∀ i, Continuous (H i) := fun i =>
    hψc.continuous_convolution_right _ (hGi i).locallyIntegrable hψ.continuous
  have hDH : ∀ y i, D y (Pi.single i 1) = H i y := by
    intro y i
    rw [hD_def, fderiv_convolution_apply hV.locallyIntegrable hψ1' hψc,
        weakGradient_convolution_identity hW hψ hψc]
    simp [H, convolution_def]
  have hDt : ∀ y, ‖D y t‖ₑ ≤ ‖t‖ₑ * ∑ i, ‖H i y‖ₑ := by
    intro y
    rw [clm_apply_eq_sum, Finset.mul_sum]
    refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [eNorm_mul, hDH]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm t i)
  have hseg : ∀ x, ‖w (x - t) - w x‖ₑ ≤
      ∫⁻ r in Ioc (0 : ℝ) 1, ‖t‖ₑ * ∑ i, ‖H i (x - r • t)‖ₑ := by
    intro x
    have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ => w (x - r • t)) (D (x - r • t) (-t)) r := by
      intro r _
      have hc : HasDerivAt (fun r : ℝ => x - r • t) (-t) r := by
        simpa using ((hasDerivAt_id r).smul_const t).const_sub x
      exact (hD (x - r • t)).comp_hasDerivAt r hc
    have hcont : Continuous (fun r : ℝ => D (x - r • t) (-t)) :=
      (hDc.comp (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply
        continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 1)
    simp only [one_smul, zero_smul, sub_zero] at hftc
    rw [← hftc, intervalIntegral.integral_of_le zero_le_one]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun r => ?_)
    rw [map_neg, eNorm_neg]
    exact hDt _
  calc ∫⁻ x, ‖w (x - t) - w x‖ₑ
      ≤ ∫⁻ x, ∫⁻ r in Ioc (0 : ℝ) 1, ‖t‖ₑ * ∑ i, ‖H i (x - r • t)‖ₑ := lintegral_mono hseg
    _ = ∫⁻ r in Ioc (0 : ℝ) 1, ∫⁻ x, ‖t‖ₑ * ∑ i, ‖H i (x - r • t)‖ₑ := by
        refine lintegral_lintegral_swap ?_
        refine Measurable.aemeasurable ?_
        refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
        exact ((hHc i).measurable.comp
          (measurable_fst.sub (measurable_snd.smul measurable_const))).eNorm
    _ = ∫⁻ r in Ioc (0 : ℝ) 1, ‖t‖ₑ * ∑ i, ∫⁻ x, ‖H i x‖ₑ := by
        refine lintegral_congr fun r => ?_
        have hm : ∀ i, Measurable (fun x => ‖H i (x - r • t)‖ₑ) := fun i =>
          ((hHc i).measurable.comp (measurable_sub_const _)).eNorm
        rw [lintegral_const_mul (‖t‖ₑ) (f := fun x => ∑ i, ‖H i (x - r • t)‖ₑ)
          (Finset.measurable_sum _ fun i _ => hm i),
          lintegral_finsetSum (f :=fun i x => ‖H i (x - r • t)‖ₑ) _ fun i _ => hm i]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        exact lintegral_sub_right_eq_self (fun x => ‖H i x‖ₑ) (r • t)
    _ = ‖t‖ₑ * ∑ i, ∫⁻ x, ‖H i x‖ₑ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    _ ≤ ‖t‖ₑ * ∑ i, ∫⁻ x, ‖G i x‖ₑ := by
        gcongr ‖t‖ₑ * ?_
        exact Finset.sum_le_sum fun i _ => lintegral_enorm_convolution_le (hGm i) hψ.continuous hψ1

/-- The translation estimate in `L¹` for a function with an integrable weak gradient on `ℝⁿ`:
`∫ |V(x - t) - V(x)| dx ≤ ‖t‖ ∑ᵢ ∫ |Gᵢ|`. -/
theorem lintegral_enorm_sub_translate_le_of_weakGradient {n : ℕ} {V : (Fin n → ℝ) → ℝ} {G : Fin
    n → (Fin n → ℝ) → ℝ}
    (hV : Integrable V volume) (hGm : ∀ i, Measurable (G i))
    (hGi : ∀ i, Integrable (G i) volume)
    (hW : ∀ (i : Fin n) (φ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, V x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, G i x * φ x)
    (t : Fin n → ℝ) :
    ∫⁻ x, ‖V (x - t) - V x‖ₑ ≤ ‖t‖ₑ * ∑ i, ∫⁻ x, ‖G i x‖ₑ := by
  set h : (Fin n → ℝ) → ℝ := fun x => V (x - t) - V x with hh_def
  have hh : Integrable h volume := (hV.comp_sub_right t).sub hV
  let φ : ℕ → ContDiffBump (0 : Fin n → ℝ) := fun k =>
    ⟨1 / ((k : ℝ) + 1), 2 / ((k : ℝ) + 1), by positivity, by gcongr; norm_num⟩
  have hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 : ℝ)
    simp only [mul_zero] at this
    refine this.congr fun k => ?_
    simp only [φ]
    ring
  have h'φ : ∀ᶠ k in atTop, (φ k).rOut ≤ 2 * (φ k).rIn :=
    Eventually.of_forall fun k => by simp only [φ]; ring_nf; exact le_rfl
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    hφ h'φ hh.locallyIntegrable
  have hkey : ∀ k x, ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] h) x =
      (V ⋆[lsmul ℝ ℝ, volume] (φ k).normed volume) (x - t) -
        (V ⋆[lsmul ℝ ℝ, volume] (φ k).normed volume) x := by
    intro k x
    set ψ := (φ k).normed volume
    have hψc : HasCompactSupport ψ := (φ k).hasCompactSupport_normed
    have hψcont : Continuous ψ := (φ k).continuous_normed
    rw [convolution_lsmul_swap, convolution_def, convolution_def]
    have i1 : Integrable (fun y => V y * ψ (x - t - y)) volume := by
      have := hψc.convolutionExists_right (lsmul ℝ ℝ) hV.locallyIntegrable hψcont (x - t)
      unfold ConvolutionExistsAt at this
      simpa using this
    have i2 : Integrable (fun y => V y * ψ (x - y)) volume := by
      have := hψc.convolutionExists_right (lsmul ℝ ℝ) hV.locallyIntegrable hψcont x
      unfold ConvolutionExistsAt at this
      simpa using this
    have i1' : Integrable (fun y => ψ (x - y) * V (y - t)) volume := by
      refine (i1.comp_sub_right t).congr (Eventually.of_forall fun y => ?_)
      simp only
      rw [mul_comm, show x - t - (y - t) = x - y by abel]
    calc ∫ y, ψ (x - y) • h y = ∫ y, (ψ (x - y) * V (y - t) - V y * ψ (x - y)) := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          simp only [hh_def, smul_eq_mul]
          ring
      _ = (∫ y, ψ (x - y) * V (y - t)) - ∫ y, V y * ψ (x - y) := integral_sub i1' i2
      _ = _ := by
          simp only [lsmul_apply, smul_eq_mul]
          congr 1
          · rw [← integral_add_right_eq_self (fun y => ψ (x - y) * V (y - t)) t]
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            simp only [add_sub_cancel_right]
            rw [mul_comm, show x - (y + t) = x - t - y by abel]
  have hmeas : ∀ k, Measurable
      (fun x => ‖((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] h) x‖ₑ) := fun k =>
    ((φ k).hasCompactSupport_normed.continuous_convolution_left _ (φ k).continuous_normed
      hh.locallyIntegrable).measurable.eNorm
  calc ∫⁻ x, ‖h x‖ₑ
      = ∫⁻ x, liminf (fun k => ‖((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] h) x‖ₑ) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with x hx
        exact ((continuous_eNorm.tendsto _).comp hx).liminf_eq.symm
    _ ≤ liminf (fun k => ∫⁻ x, ‖((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] h) x‖ₑ) atTop :=
        lintegral_liminf_le hmeas
    _ ≤ ‖t‖ₑ * ∑ i, ∫⁻ x, ‖G i x‖ₑ := by
        refine liminf_le_of_frequently_le' (Eventually.of_forall fun k => ?_).frequently
        simp_rw [hkey k]
        exact lintegral_enorm_sub_translate_le_of_smooth_kernel hV hGm hGi hW (φ k).contDiff_normed
          (φ k).hasCompactSupport_normed (lintegral_enorm_normed_bump (φ k)) t

/-- The mollification estimate: `∫ |V ⋆ ψ - V| ≤ r ∑ᵢ ∫ |Gᵢ|` for the normed bump `ψ` of
outer radius `r`. -/
theorem lintegral_enorm_sub_mollify_le_of_weakGradient {n : ℕ} {V : (Fin n → ℝ) → ℝ} {G : Fin n
    → (Fin n → ℝ) → ℝ}
    (hVm : Measurable V) (hV : Integrable V volume) (hGm : ∀ i, Measurable (G i))
    (hGi : ∀ i, Integrable (G i) volume)
    (hW : ∀ (i : Fin n) (φ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, V x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, G i x * φ x)
    (ρ : ContDiffBump (0 : Fin n → ℝ)) :
    ∫⁻ x, ‖(V ⋆[lsmul ℝ ℝ, volume] ρ.normed volume) x - V x‖ₑ ≤
      ENNReal.ofReal ρ.rOut * ∑ i, ∫⁻ x, ‖G i x‖ₑ := by
  set ψ := ρ.normed volume with hψ_def
  have hψc : HasCompactSupport ψ := ρ.hasCompactSupport_normed
  have hψcont : Continuous ψ := ρ.continuous_normed
  set B := ∑ i, ∫⁻ x, ‖G i x‖ₑ with hB_def
  have hpt : ∀ x, ‖(V ⋆[lsmul ℝ ℝ, volume] ψ) x - V x‖ₑ ≤
      ∫⁻ t, ‖V (x - t) - V x‖ₑ * ‖ψ t‖ₑ := by
    intro x
    have i1 : Integrable (fun t => V (x - t) * ψ t) volume := by
      have := hψc.convolutionExists_right (lsmul ℝ ℝ) hV.locallyIntegrable hψcont x
      unfold ConvolutionExistsAt at this
      refine (this.comp_sub_left x).congr (Eventually.of_forall fun t => ?_)
      simp
    have i2 : Integrable (fun t => V x * ψ t) volume := ρ.integrable_normed.const_mul _
    have heq : (V ⋆[lsmul ℝ ℝ, volume] ψ) x - V x = ∫ t, (V (x - t) - V x) * ψ t := by
      rw [convolution_eq_swap]
      simp only [lsmul_apply, smul_eq_mul]
      simp_rw [sub_mul]
      rw [integral_sub i1 i2, integral_const_mul, hψ_def, ρ.integral_normed, mul_one]
    rw [heq]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
    rw [eNorm_mul]
  calc ∫⁻ x, ‖(V ⋆[lsmul ℝ ℝ, volume] ψ) x - V x‖ₑ
      ≤ ∫⁻ x, ∫⁻ t, ‖V (x - t) - V x‖ₑ * ‖ψ t‖ₑ := lintegral_mono hpt
    _ = ∫⁻ t, ∫⁻ x, ‖V (x - t) - V x‖ₑ * ‖ψ t‖ₑ :=
        lintegral_lintegral_swap (Measurable.aemeasurable
          (((hVm.comp measurable_sub).sub (hVm.comp measurable_fst)).eNorm.mul
            (hψcont.measurable.comp measurable_snd).eNorm))
    _ = ∫⁻ t, (∫⁻ x, ‖V (x - t) - V x‖ₑ) * ‖ψ t‖ₑ := lintegral_congr fun t =>
        lintegral_mul_const _ (((hVm.comp (measurable_sub_const t)).sub hVm).eNorm)
    _ ≤ ∫⁻ t, ENNReal.ofReal ρ.rOut * B * ‖ψ t‖ₑ := by
        refine lintegral_mono fun t => ?_
        by_cases ht : ψ t = 0
        · simp [ht]
        · have htb : t ∈ ball (0 : Fin n → ℝ) ρ.rOut := by
            rw [← ρ.support_normed_eq (μ := volume)]
            exact ht
          gcongr
          refine (lintegral_enorm_sub_translate_le_of_weakGradient hV hGm hGi hW t).trans ?_
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.1 htb).le
    _ = ENNReal.ofReal ρ.rOut * B := by
        rw [lintegral_const_mul _ hψcont.measurable.eNorm, lintegral_enorm_normed_bump, mul_one]

end L1Estimate

end PLaplace
