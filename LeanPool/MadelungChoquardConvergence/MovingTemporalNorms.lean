/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.BoostedAlignment
public import LeanPool.MadelungChoquardConvergence.BoostedWeightTransfer
public import LeanPool.MadelungChoquardConvergence.MovingRadialSummation

/-! # Spatial norms of the carrier-aligned temporal changes -/

@[expose] public section

namespace C19Madelung

open Complex Set LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining Stage1Native.SharedAction
noncomputable section

theorem moving_sample_matter_increment_of_rate {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (k : ℝ) {h mesh : ℝ}
    (hh : 0 < h) (hm : 0 < mesh) (stable : 0 ≤ centeredPhaseRateSq h 361)
    (n : ℕ) (i : CubicSite) {M : ℝ}
    (hc : ∀ r ∈ Icc (slowSampleTime h mesh (n + 1) - h * mesh ^ 2)
        (slowSampleTime h mesh (n + 1) + h * mesh ^ 2),
      ‖boostedTimeRate A freq k r (samplePoint mesh i)‖ ≤ M) :
    let z := carrierStep h
    let ref := movingChoquardSamples A V freq k h mesh z
    ‖centeredAlignedIncrement z (fun j => (ref j).1) n i‖ ≤ M * h * mesh ^ 4 := by
  intro z ref
  let p := movingMatterSamples A freq k h mesh
  let τ := slowSampleTime h mesh (n + 1)
  let s := h * mesh ^ 2
  have hs : 0 < s := by dsimp only [s]; positivity
  have hp : slowSampleTime h mesh n = τ - s := by
    dsimp only [τ, s]
    rw [slowSampleTime_next]
    ring
  have hn : slowSampleTime h mesh (n + 2) = τ + s := slowSampleTime_next h mesh (n + 1)
  let f := fun t => boostedMatter A freq k t (samplePoint mesh i)
  have hdiff (r : ℝ) : HasDerivAt f (boostedTimeRate A freq k r (samplePoint mesh i)) r :=
    boostedMatter_time_derivative A (profile.matterSmooth.differentiable (by norm_num)) freq k r _
  have hL : τ - s ∈ Icc (τ - s) (τ + s) := left_mem_Icc.mpr (by linarith)
  have hR : τ + s ∈ Icc (τ - s) (τ + s) := right_mem_Icc.mpr (by linarith)
  have hb := (convex_Icc (𝕜 := ℝ) (τ - s) (τ + s)).norm_image_sub_le_of_norm_deriv_le
    (fun r _ => (hdiff r).differentiableAt)
    (fun r hr => by rw [(hdiff r).deriv]; exact hc r hr) hL hR
  rw [show τ + s - (τ - s) = 2 * s by ring, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 *
    s)] at hb
  have hu := (carrier_exact h stable).unit
  obtain ⟨_, hi⟩ := moving_sample_carrier_alignment A V freq k h mesh hu n i
  change centeredAlignedIncrement z (fun j => (ref j).1) n i =
    z ^ (n + 1) * (mesh ^ 2 : ℝ) * ((p (n + 2) i - p n i) / 2) at hi
  rw [hi, show p (n + 2) i = f (τ + s) by unfold p f movingMatterSamples; rw [hn],
      show p n i = f (τ - s) by unfold p f movingMatterSamples; rw [hp]]
  rw [norm_mul, norm_mul, norm_pow, hu, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg mesh), norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (by norm_num)) (sq_nonneg
    mesh)).trans_eq
    (by dsimp only [s]; ring)

theorem moving_sample_matter_temporal_norms {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (k T : ℝ) (hT : 0 ≤ T) :
    ∃ L ≥ 0, ∀ {h δ : ℝ}, 0 < h → 0 < δ → δ ≤ 1 → h ≤ δ ^ 2 →
      0 ≤ centeredPhaseRateSq h 361 →
      ∀ n : ℕ, slowSampleTime h (δ ^ 2) (n + 1) ≤ T →
        let z := carrierStep h
        let ref := movingChoquardSamples A V freq k h (δ ^ 2) z
        SpatialBound 3 (centeredAlignedIncrement z (fun j => (ref j).1) n) (h * δ ^ 6 * L) ∧
        SpatialBound 2 (fun i => centeredAlignedMean z (fun j => (ref j).1) n i -
          (ref (n + 1)).1 i) (h ^ 2 * δ ^ 9 * L) := by
  have hC : 0 ≤ C := by
    have h := profile.matterDecay 0
    simpa [macroTaxicab] using (abs_nonneg _).trans h
  let J (j : ℕ) := phaseDerivativeCap (-boostFrequency freq k) j *
    (max 1 |2 * kinetic * k|) ^ j * (20 * C) * (1 + (T + 1) * macroTaxicab (boostVelocity k) + 3)
      ^ 2
  have hJ (j : ℕ) : 0 ≤ J j := by
    dsimp only [J]
    have := phaseDerivativeCap_nonneg (-boostFrequency freq k) j
    positivity
  let L := max (24 * J 1) (150 * J 2)
  have hL : 0 ≤ L := (mul_nonneg (by norm_num) (hJ 1)).trans (le_max_left _ _)
  refine ⟨L, hL, ?_⟩
  intro h δ hh hd hd₁ hstep hstable n hwin z ref
  let m := δ ^ 2
  let τ := slowSampleTime h m (n + 1)
  have hτ : 0 ≤ τ := by unfold τ slowSampleTime; positivity
  have htick : h * m ^ 2 ≤ 1 :=
    (mul_le_of_le_one_left (sq_nonneg m) (hstep.trans (pow_le_one₀ hd.le hd₁))).trans
      (pow_le_one₀ (sq_nonneg δ) (pow_le_one₀ hd.le hd₁))
  have hTickR (r : ℝ) (hr : r ∈ Icc (τ - h * m ^ 2) (τ + h * m ^ 2)) : |r| ≤ T + 1 := by
    apply abs_le.mpr
    exact ⟨by linarith only [hτ, hT, htick, hr.1], by linarith only [hwin, htick, hr.2]⟩
  have htaylor (j : ℕ) (r : ℝ) (hr : r ∈ Icc (τ - h * m ^ 2) (τ + h * m ^ 2)) (i : CubicSite) :
      let x := samplePoint m i
      let y := x - r • boostVelocity k
      (phaseDerivativeCap (-boostFrequency freq k) j * (max 1 |2 * kinetic * k|) ^ j) *
        (20 * C / (1 + macroTaxicab y) ^ 2) ≤ J j / (1 + m * latticeTaxicab i) ^ 2 := by
    intro x y
    have hs := shifted_boost_ray_weight x k r 0 (T + 1) 1 (20 * C) (hTickR r hr)
      (by simp) (by positivity) 2 0
    simp only [zero_smul, add_zero, mul_one] at hs
    change _ ≤ _ / (1 + macroTaxicab (samplePoint m i)) ^ 2 at hs
    have htax : macroTaxicab (samplePoint m i) = m * latticeTaxicab i := samplePoint_taxicab _
      (sq_nonneg δ) i
    rw [htax] at hs
    have hcap := phaseDerivativeCap_nonneg (-boostFrequency freq k) j
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by dsimp only [J]; ring)
  have h3 (i : CubicSite) :
      ‖centeredAlignedIncrement z (fun j => (ref j).1) n i‖ ≤
        J 1 * h * δ ^ 8 / (1 + m * latticeTaxicab i) ^ 2 := by
    have hb := moving_sample_matter_increment_of_rate profile k hh (sq_pos_of_pos hd) hstable n i
      (M := J 1 / (1 + m * latticeTaxicab i) ^ 2) (fun r hr => by
        exact (boosted_time_rate_weight profile k r (samplePoint m i)).trans
          (by simpa only [pow_one, mul_assoc] using htaylor 1 r hr i))
    exact hb.trans_eq (by dsimp only [m]; ring)
  have h2 (i : CubicSite) :
      ‖centeredAlignedMean z (fun j => (ref j).1) n i - (ref (n + 1)).1 i‖ ≤
        J 2 * h ^ 2 * δ ^ 12 / (1 + m * latticeTaxicab i) ^ 2 := by
    have hb := moving_sample_matter_centering profile k hh (sq_pos_of_pos hd) hstable n i
      (M := J 2 / (1 + m * latticeTaxicab i) ^ 2) (fun r hr => by
        obtain ⟨hw, _⟩ := boosted_time_second_weights profile k r (samplePoint m i)
        refine hw.trans ?_
        exact (le_of_eq (by ring)).trans (htaylor 2 r hr i))
    exact hb.trans_eq (by dsimp only [m]; ring)
  constructor
  · have hpos := hJ 1
    have hb := spatial_bound_of_radial_sample δ (J 1 * h * δ ^ 8) hd hd₁ (by positivity)
      3 2 2 (by decide) (by decide) (by decide) _ h3
    refine hb.mono ?_
    rw [show 24 * (J 1 * h * δ ^ 8) / δ ^ 2 = h * δ ^ 6 * (24 * J 1) by field_simp [hd.ne']]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  · have hpos := hJ 2
    have hb := moving_defect_l2_of_radial δ (J 2 * h ^ 2) hd hd₁ (by positivity) _ h2
    refine hb.mono ?_
    rw [show 150 * (J 2 * h ^ 2) * δ ^ 9 = h ^ 2 * δ ^ 9 * (150 * J 2) by ring]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

end
end C19Madelung
