/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.BoostedStencilSecond
public import LeanPool.MadelungChoquardConvergence.BoostedProductRays
public import LeanPool.MadelungChoquardConvergence.BoostedWeightTransfer

/-! # Area stiffness of the same native moving samples -/

@[expose] public section

namespace C19Madelung

open Complex Finset Set LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining
  Stage1Native.SharedAction
noncomputable section

theorem moving_sample_area_norm {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (k T : ℝ) (hT : 0 ≤ T) :
    ∃ G ≥ 0, ∀ {h δ : ℝ}, 0 ≤ h → 0 < δ → δ ≤ 1 →
      ∀ {z : ℂ}, ‖z‖ = 1 → ∀ n, slowSampleTime h (δ ^ 2) n ≤ T →
      let ref := movingChoquardSamples A V freq k h (δ ^ 2) z
      SpatialBound 3 (stencil infiniteC19 (fun i => (ref n).2 i * (ref n).1 i)) (G * δ ^ 6) := by
  have hC : 0 ≤ C := by
    have hh := profile.matterDecay 0
    simpa [macroTaxicab] using (abs_nonneg _).trans hh
  let Q := 1 + T * macroTaxicab (boostVelocity k) + 3
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    have := macroTaxicab_nonneg (boostVelocity k)
    positivity
  let J := ∑ d : C19Neighbor, phaseDerivativeCap (k * (c19Coord 0 d : ℝ)) 2
  have hJ : 0 ≤ J := sum_nonneg fun _ _ => phaseDerivativeCap_nonneg _ _
  let K := 48 * J * (20 * C * Q ^ 2)
  let P := 48 * J * (960 * C ^ 2 * Q ^ 2)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  let G := 24 * (19 * K + P)
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  refine ⟨G, hG, ?_⟩
  intro h δ hh hd hd₁ z hz n hwin ref
  let m := δ ^ 2
  let e := m ^ 2
  let τ := slowSampleTime h m n
  let u := boostedMatter A freq k τ
  let v := boostedPotential V k τ
  let f := fun y => (v y : ℂ) * u y
  let samp := fun g : MacroPoint → ℂ => fun i => g (samplePoint m i)
  have hm : 0 < m := sq_pos_of_pos hd
  have hm₁ : m ≤ 1 := pow_le_one₀ hd.le hd₁
  have heu : 0 ≤ e := sq_nonneg _
  have he : e ≤ 1 := pow_le_one₀ hm.le hm₁
  have hτ : |τ| ≤ T := by
    rw [abs_of_nonneg (by unfold τ slowSampleTime; positivity)]
    exact hwin
  have hVSmooth : ContDiff ℝ 4 v := by
    unfold v boostedPotential translatedProfile
    exact profile.regulatorSmooth.comp (by fun_prop)
  have hu : ContDiff ℝ 4 u := boostedMatter_space_smooth A profile.matterSmooth freq k τ
  have hf : ContDiff ℝ 4 f := (ofRealCLM.contDiff.comp hVSmooth).mul hu
  have hbound (g : MacroPoint → ℂ) (hg : ContDiff ℝ 4 g) (S : ℝ) (hS : 0 ≤ S)
      (hD : ∀ x d r, ‖iteratedDeriv 2 (macroRay g x d) r‖ ≤
        phaseDerivativeCap (k * (c19Coord 0 d : ℝ)) 2 *
          (S / (1 + macroTaxicab (x - τ • boostVelocity k + r • offsetVector d)) ^ 2))
      (i : CubicSite) :
      ‖scaledStencil infiniteC19 e (samp g) i‖ ≤ (48 * J * (S * Q ^ 2)) / (1 + m * latticeTaxicab
        i) ^ 2 := by
    let x := samplePoint m i
    have hlocal (d : C19Neighbor) (s : ℝ) (hs : s ∈ Icc (-m) m) :
        ‖iteratedDeriv 2 (macroRay g x d) s‖ ≤ (J * (S * Q ^ 2)) / (1 + m * latticeTaxicab i) ^ 2
          := by
      have hw := shifted_boost_ray_weight x k τ s T 1 S hτ ((abs_le.mpr hs).trans hm₁) hS 2 d
      simp only [mul_one] at hw
      dsimp only [x] at hw
      have htax : macroTaxicab (samplePoint m i) = m * latticeTaxicab i := samplePoint_taxicab _
        hm.le i
      rw [htax] at hw
      have hja : phaseDerivativeCap (k * (c19Coord 0 d : ℝ)) 2 ≤ J := by
        dsimp only [J]
        exact single_le_sum
          (fun j _ => phaseDerivativeCap_nonneg (k * (c19Coord 0 j : ℝ)) 2) (mem_univ d)
      refine (hD x d s).trans ((mul_le_mul hja hw (by positivity) hJ).trans_eq ?_)
      dsimp only [Q]
      ring
    exact (scaledStiffness_of_ray_second m _ hm g (hg.of_le (by norm_num)) i hlocal).trans_eq (by
      ring)
  let a := fun i => (ref n).2 i * (ref n).1 i
  have hall (i : CubicSite) : ‖stencil infiniteC19 a i‖ ≤
      ((19 * K + P) * δ ^ 8) / (1 + m * latticeTaxicab i) ^ 2 := by
    have hKp := hbound u hu (20 * C) (by positivity)
      (fun x d r => boosted_matter_ray_weight profile k τ x d r 2 (by decide)) i
    have hPp := hbound f hf (960 * C ^ 2) (by positivity)
      (fun x d r => boosted_product_ray_weight profile k τ x d r 2 le_rfl) i
    have ha : a = fun j => z ^ n * (e : ℝ) * ((19 : ℂ) * samp u j + (e : ℝ) * samp f j) := by
      funext j
      change regulator e (fun l => v (samplePoint m l)) j *
        (z ^ n * ((e : ℝ) * samp u j)) = _
      unfold regulator samp f
      push_cast
      ring
    rw [ha, stencil_scale, stencil_add, stencil_scale, stencil_scale,
      stencil_eq_scaled _ (pow_ne_zero 2 hm.ne') (samp u),
      stencil_eq_scaled _ (pow_ne_zero 2 hm.ne') (samp f)]
    rw [show z ^ n * (e : ℝ) * (19 * ((e : ℝ) * scaledStencil infiniteC19 e (samp u) i) +
        (e : ℝ) * ((e : ℝ) * scaledStencil infiniteC19 e (samp f) i)) =
      (z ^ n * ((e : ℝ) : ℂ) ^ 2) * (19 * scaledStencil infiniteC19 e (samp u) i+
        (e : ℝ) * scaledStencil infiniteC19 e (samp f) i) by ring,
      norm_mul, norm_mul, norm_pow, norm_pow, hz, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg heu]
    have hsum : ‖19 * scaledStencil infiniteC19 e (samp u) i +
        (e : ℝ) * scaledStencil infiniteC19 e (samp f) i‖ ≤ (19 * K + P) / (1 + m * latticeTaxicab
          i) ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg heu,
        show ‖(19 : ℂ)‖ = 19 by norm_num]
      have hPp' := (mul_le_mul_of_nonneg_left hPp heu).trans
        (mul_le_of_le_one_left (by positivity) he)
      refine (add_le_add (mul_le_mul_of_nonneg_left hKp (by norm_num)) hPp').trans_eq ?_
      dsimp only [K, P]
      ring
    exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg e)).trans_eq (by dsimp only [e, m]; ring)
  have hg := spatial_bound_of_radial_sample δ ((19 * K + P) * δ ^ 8) hd hd₁ (by positivity)
    3 2 2 (by decide) (by decide) (by decide) _ hall
  convert hg using 1
  dsimp only [G]
  field_simp [hd.ne']

end
end C19Madelung
