/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.BoostedStencilSecond
public import LeanPool.MadelungChoquardConvergence.BoostedWeightTransfer
public import LeanPool.MadelungChoquardConvergence.BoostedProductRays
public import LeanPool.MadelungChoquardConvergence.MovingWindow

/-! # Actual bond and area-stencil norms of the moving reference -/

@[expose] public section

namespace C19Madelung

open Complex Finset Set LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining
  Stage1Native.SharedAction
noncomputable section

private theorem moving_matter_spatial_edge (m M : ℝ) (hm : 0 < m)
    (f : MacroPoint → ℂ) (hf : ContDiff ℝ 1 f) (i : CubicSite) (d : C19Neighbor)
    (hM : ∀ s ∈ Icc 0 m, ‖iteratedDeriv 1 (macroRay f (samplePoint m i) d) s‖ ≤ M) :
    ‖edge (fun j => f (samplePoint m j)) i d‖ ≤ M * m := by
  let r := macroRay f (samplePoint m i) d
  have hs : ContDiff ℝ 1 r := hf.comp (by fun_prop)
  have hL : (0 : ℝ) ∈ Icc 0 m := left_mem_Icc.mpr hm.le
  have hR : m ∈ Icc (0 : ℝ) m := right_mem_Icc.mpr hm.le
  have hb := (convex_Icc (𝕜 := ℝ) 0 m).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hs.differentiable (by norm_num) t)
    (fun t ht => by simpa only [iteratedDeriv_one] using hM t ht) hL hR
  have hv : r m = f (samplePoint m (infiniteC19.neighbor i d)) := by
    unfold r macroRay
    congr 1
    funext j
    change m * (i j : ℝ) + m * (c19Coord j d : ℝ) = m * ((i j + c19Coord j d : ℤ) : ℝ)
    push_cast
    ring
  have h0 : r 0 = f (samplePoint m i) := by simp [r, macroRay]
  rw [hv, h0, sub_zero, Real.norm_eq_abs, abs_of_pos hm] at hb
  exact hb

private theorem moving_bond_scale {f : Profile CubicSite} {N : ℕ} {M : ℝ}
    (z : ℂ) (h : BondBound N f M) : BondBound N (fun i => z * f i) (‖z‖ * M) := by
  intro j
  have he (i : CubicSite) :
      edgeDifference infiniteC19 (fun i => z * f i) i j = z * edgeDifference infiniteC19 f i j := by
    unfold edgeDifference
    ring
  exact (h j).mul_const z |>.of_site_norm_le (fun i => by rw [he])

/-- The native moving Ψ and χ samples have third-norm bond changes
at fourth order in the weak mesh parameter, uniformly over the horizon. -/
theorem moving_sample_bond_norms {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (k T : ℝ) (hT : 0 ≤ T) :
    ∃ L ≥ 0, ∀ {h δ : ℝ}, 0 ≤ h → 0 < δ → δ ≤ 1 →
      ∀ {z : ℂ}, ‖z‖ = 1 → ∀ n, slowSampleTime h (δ ^ 2) n ≤ T →
      let ref := movingChoquardSamples A V freq k h (δ ^ 2) z
      BondBound 3 (ref n).1 (L * δ ^ 4) ∧
      BondBound 3 (fun i => (ref n).2 i - 19) (L * δ ^ 4) := by
  have hC : 0 ≤ C := by
    have hh := profile.matterDecay 0
    simpa [macroTaxicab] using (abs_nonneg _).trans hh
  let Q := 1 + T * macroTaxicab (boostVelocity k) + 3
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    have := macroTaxicab_nonneg (boostVelocity k)
    positivity
  let J := ∑ d : C19Neighbor, phaseDerivativeCap (k * (c19Coord 0 d : ℝ)) 1
  have hJ : 0 ≤ J := sum_nonneg fun _ _ => phaseDerivativeCap_nonneg _ _
  let L := 24 * (J * 20 * C * Q ^ 2 + C * Q ^ 2)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨L, hL, ?_⟩
  intro h δ hh hd hd₁ z hz n hwin ref
  let m := δ ^ 2
  let τ := slowSampleTime h m n
  let p := fun i => boostedMatter A freq k τ (samplePoint m i)
  let v := fun i => ((boostedPotential V k τ (samplePoint m i) : ℝ) : ℂ)
  have hm : 0 < m := sq_pos_of_pos hd
  have hm₁ : m ≤ 1 := pow_le_one₀ hd.le hd₁
  have hτ : |τ| ≤ T := by
    rw [abs_of_nonneg (by unfold τ slowSampleTime; positivity)]
    exact hwin
  have hψ (i : CubicSite) (d : C19Neighbor) :
      ‖edge p i d‖ ≤ (J * 20 * C * Q ^ 2) * m / (1 + m * latticeTaxicab i) ^ 2 := by
    let x := samplePoint m i
    have hb := moving_matter_spatial_edge m (J * 20 * C * Q ^ 2 / (1 + m * latticeTaxicab i) ^ 2) hm
      (boostedMatter A freq k τ)
      ((boostedMatter_space_smooth A profile.matterSmooth freq k τ).of_le (by norm_num)) i d
    have hcap (s : ℝ) (hs : s ∈ Icc (0 : ℝ) m) :
        ‖iteratedDeriv 1 (macroRay (boostedMatter A freq k τ) x d) s‖ ≤
          J * 20 * C * Q ^ 2 / (1 + m * latticeTaxicab i) ^ 2 := by
      have ha : |s| ≤ 1 := (abs_of_nonneg hs.1 ▸ hs.2).trans hm₁
      have ht := shifted_boost_ray_weight x k τ s T 1 (20 * C) hτ ha (by positivity) 2 d
      simp only [mul_one] at ht
      dsimp only [x] at ht
      have htax : macroTaxicab (samplePoint m i) = m * latticeTaxicab i := samplePoint_taxicab _
        hm.le i
      rw [htax] at ht
      have hJlim : phaseDerivativeCap (k * (c19Coord 0 d : ℝ)) 1 ≤ J := by
        dsimp only [J]
        exact single_le_sum
          (fun j _ => phaseDerivativeCap_nonneg (k * (c19Coord 0 j : ℝ)) 1) (mem_univ d)
      refine (boosted_matter_ray_weight profile k τ x d s 1 (by decide)).trans ?_
      exact (mul_le_mul hJlim ht (by positivity) hJ).trans_eq (by dsimp only [Q]; ring)
    exact (hb hcap).trans_eq (by ring)
  have hχ (i : CubicSite) (d : C19Neighbor) :
      ‖edge v i d‖ ≤ (C * Q ^ 2) * m / (1 + m * latticeTaxicab i) ^ 2 := by
    let x := samplePoint m i
    have hreg : ContDiff ℝ 4 (boostedPotential V k τ) := by
      unfold boostedPotential translatedProfile
      exact profile.regulatorSmooth.comp (by fun_prop)
    have hc := moving_matter_spatial_edge m (C * Q ^ 2 / (1 + m * latticeTaxicab i) ^ 2) hm
      (fun y => (boostedPotential V k τ y : ℂ)) ((ofRealCLM.contDiff.comp hreg).of_le (by norm_num))
        i d
    have hcap (s : ℝ) (hs : s ∈ Icc (0 : ℝ) m) :
        ‖iteratedDeriv 1 (macroRay (fun y => (boostedPotential V k τ y : ℂ)) x d) s‖ ≤
          C * Q ^ 2 / (1 + m * latticeTaxicab i) ^ 2 := by
      let f := spatialLine V (x - τ • boostVelocity k) d
      have hline : macroRay (fun y => (boostedPotential V k τ y : ℂ)) x d =
          fun r => (f r : ℂ) := by
        funext r
        unfold macroRay boostedPotential translatedProfile f spatialLine
        abel_nf
      have hf : ContDiff ℝ 1 f := (profile.regulatorSmooth.of_le (by norm_num)).comp (by fun_prop)
      rw [hline, show iteratedDeriv 1 (fun r => (f r : ℂ)) s = ((iteratedDeriv 1 f s : ℝ) : ℂ) from
        iteratedDeriv_linear ofRealCLM f 1 hf s, Complex.norm_real, Real.norm_eq_abs,
        iteratedDeriv_one]
      have ha : |s| ≤ 1 := (abs_of_nonneg hs.1 ▸ hs.2).trans hm₁
      refine (profile.firstRegulator (x - τ • boostVelocity k) d s ha).trans ?_
      have hY : x - (x - τ • boostVelocity k) = τ • boostVelocity k := sub_sub_cancel _ _
      have ht := shifted_radial_weight x (x - τ • boostVelocity k) (T * macroTaxicab (boostVelocity
        k)) C
        (by rw [hY, macroTaxicab_smul]; exact mul_le_mul_of_nonneg_right hτ (macroTaxicab_nonneg _))
        hC 2
      dsimp only [x] at ht
      have htax : macroTaxicab (samplePoint m i) = m * latticeTaxicab i := samplePoint_taxicab _
        hm.le i
      rw [htax] at ht
      refine ht.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
      apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by
        have := macroTaxicab_nonneg (boostVelocity k)
        positivity) (by dsimp only [Q]; linarith) _) hC
    exact (hc hcap).trans_eq (by ring)
  have h3ψ (d : C19Neighbor) : SpatialBound 3 (fun i => edge p i d) (24 * (J * 20 * C * Q ^ 2)) :=
    by
    have H := spatial_bound_of_radial_sample δ ((J * 20 * C * Q ^ 2) * m) hd hd₁ (by positivity)
      3 2 2 (by decide) (by decide) (by decide) _ (fun i => hψ i d)
    convert H using 1
    dsimp only [m]
    field_simp [hd.ne']
  have h3χ (d : C19Neighbor) : SpatialBound 3 (fun i => edge v i d) (24 * (C * Q ^ 2)) := by
    have H := spatial_bound_of_radial_sample δ ((C * Q ^ 2) * m) hd hd₁ (by positivity)
      3 2 2 (by decide) (by decide) (by decide) _ (fun i => hχ i d)
    convert H using 1
    dsimp only [m]
    field_simp [hd.ne']
  have hmScale : ‖((m ^ 2 : ℝ) : ℂ)‖ = δ ^ 4 := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg m), m]
    ring
  have hp : (ref n).1 = fun i => (z ^ n * ((m ^ 2 : ℝ) : ℂ)) * p i := by
    funext i
    change z ^ n * ((m ^ 2 : ℝ) * p i) = _
    ring
  have hv : (fun i => (ref n).2 i - 19) = fun i => ((m ^ 2 : ℝ) : ℂ) * v i := by
    funext i
    change regulator (m ^ 2) (fun j => boostedPotential V k τ (samplePoint m j)) i - 19 = _
    unfold regulator v
    push_cast
    ring
  constructor
  · rw [hp]
    have H := moving_bond_scale (z ^ n * ((m ^ 2 : ℝ) : ℂ)) h3ψ
    rw [norm_mul, norm_pow, hz, one_pow, one_mul, hmScale] at H
    have hPlus : 0 ≤ δ ^ 4 * (C * Q ^ 2) := by positivity
    exact fun d => (H d).mono (by dsimp only [L]; linarith only [hPlus])
  · rw [hv]
    have H := moving_bond_scale ((m ^ 2 : ℝ) : ℂ) h3χ
    rw [hmScale] at H
    have hPlus : 0 ≤ δ ^ 4 * (J * 20 * C * Q ^ 2) := by positivity
    exact fun d => (H d).mono (by dsimp only [L]; linarith only [hPlus])

end
end C19Madelung
