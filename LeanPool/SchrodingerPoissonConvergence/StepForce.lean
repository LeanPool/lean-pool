/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.StepSpatial

/-! # The two remaining native force rows on one spatial layer -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex LeanDirac Stage1Native.SharedAction
noncomputable section

private def matterCubic (p b : ℂ) : ℂ := (↑(normSq p + normSq b) : ℂ) * p
private def regulatorMixed (p b : ℂ) : ℂ := (↑(normSq p) : ℂ) * b
private def flatForce (b : ℂ) : ℂ :=
  (↑(C19Core.CoarseGraining.calibrationWell (normSq (19 + b))) : ℂ) * (19 + b)

/-- Full nonlinear force differences with the reciprocal leading onsite
    terms removed. The resulting profiles still use the native C19 bonds. -/
def onsiteCompensatedForces (p b u v : Profile CubicSite) : Profile CubicSite × Profile CubicSite :=
  (fun i => matterSource (fun j => p j + u j) (fun j => 19 + b j + v j) i -
    matterSource p (fun j => 19 + b j) i - leadingMatterForce (p i) (b i) (u i) (v i),
   fun i => regulatorSource (fun j => p j + u j) (fun j => 19 + b j + v j) i -
    regulatorSource p (fun j => 19 + b j) i - leadingRegulatorForce (p i) (u i))

private theorem compensated_force_rows (p b u v : Profile CubicSite) (i : CubicSite) :
    (onsiteCompensatedForces p b u v).1 i =
      (areaForceDifference p b u v).1 i - (matterCubic (p i + u i) (b i + v i) - matterCubic (p i)
        (b i)) ∧
    (onsiteCompensatedForces p b u v).2 i =
      (areaForceDifference p b u v).2 i -
        (regulatorMixed (p i + u i) (b i + v i) - regulatorMixed (p i) (b i)) -
        (flatForce (b i + v i) - flatForce (b i)) := by
  obtain ⟨hψ, hχ⟩ := native_source_difference_area_split p b u v i
  dsimp only at hψ hχ
  constructor
  · unfold onsiteCompensatedForces
    dsimp only
    rw [hψ]
    have hρ (x : ℂ) : normSq (19 + x) = 361 + 38 * x.re + normSq x := by
      simp [normSq_apply]; ring
    rw [show (19 + b i + v i : ℂ) = 19 + (b i + v i) by ring, hρ, hρ]
    simp only [leadingMatterForce, matterCubic, add_re]
    push_cast
    ring
  · unfold onsiteCompensatedForces
    dsimp only
    rw [hχ]
    simp only [regulatorMixed, flatForce, leadingRegulatorForce, add_assoc]
    push_cast
    ring

namespace SpatialBound

theorem sub_sq {f g : Profile CubicSite} {A B : ℝ}
    (hf : SpatialBound 2 f A) (hg : SpatialBound 2 g B) : SpatialBound 2 (fun i => f i - g i) (A +
      B) :=
  sq_of_norm_add hf hg fun i => norm_sub_le (f i) (g i)

end SpatialBound

/-- One-layer control of all force remainders after subtracting the
    reciprocal leading onsite interaction. χ errors enter by their bond
    energy; no spatial ℓ² assumption on the χ field is used. -/
theorem onsite_compensated_forces_from_bonds (p b u v : Profile CubicSite)
    {P A B U K : ℝ} (hP : 0 < P) (hP₁ : P ≤ 1) (hA : 0 < A) (hB : 0 < B)
    (hK : 0 < K) (hKP : K ≤ P)
    (hp : ∀ i, ‖p i‖ ≤ P) (hb : ∀ i, ‖b i‖ ≤ P)
    (dp : BondBound 3 p P) (db : BondBound 3 b P)
    (hS : SpatialBound 3 (stencil infiniteC19 (fun i => (19 + b i) * p i)) P)
    (hp₃ : SpatialBound 3 p A) (hb₆ : SpatialBound 6 b B) (hu₂ : SpatialBound 2 u U)
    (hfaru : Filter.Tendsto u Filter.cofinite (nhds 0))
    (hfarv : Filter.Tendsto v Filter.cofinite (nhds 0))
    (hu : Summable (fun i => bondPair infiniteC19 u u i))
    (hv : Summable (fun i => bondPair infiniteC19 v v i))
    (hU : totalBondSq u ≤ (K / 3) ^ 2) (hV : totalBondSq v ≤ (K / 3) ^ 2) :
    SpatialBound 2 (onsiteCompensatedForces p b u v).1 (22 * P * K + (11 * P ^ 2 * U + 3 * P * (A
      * K))) ∧
    SpatialBound 2 (onsiteCompensatedForces p b u v).2
      (7 * P * K + (6 * P ^ 2 * U + P * (A * K)) + 20 * P ^ 2 * (B ^ 2 * K + K ^ 2 * K)) := by
  have hu₆ : SpatialBound 6 u K :=
    (sixth_bound_from_energy (show 0 ≤ K / 3 by positivity) hfaru hu hU).mono (by linarith only
      [hK])
  have hv₆ : SpatialBound 6 v K :=
    (sixth_bound_from_energy (show 0 ≤ K / 3 by positivity) hfarv hv hV).mono (by linarith only
      [hK])
  have hsu (i : CubicSite) := (hu₆.site_le (by decide) i).trans hKP
  have hsv (i : CubicSite) := (hv₆.site_le (by decide) i).trans hKP
  obtain ⟨haψ, haχ⟩ := reciprocal_area_force_from_energy p b u v hP hP₁ hK hKP hp hb
    dp db hS hfaru hfarv hu hv hU hV
  obtain ⟨hcψ, hcχ⟩ := onsite_cubic_spatial_bounds p b u v hA hK hp hb hsu hsv hp₃ hu₂ hv₆
  have hw := flat_well_spatial_weak b v hP₁ hB hK hb hsv hb₆ hv₆
  have hw' : SpatialBound 2 (fun i => flatForce (b i + v i) - flatForce (b i))
      (20 * P ^ 2 * (B ^ 2 * K + K ^ 2 * K)) := by
    simpa only [flatForce, ← add_assoc] using hw
  constructor
  · apply (haψ.sub_sq hcψ).of_site_norm_le
    intro i
    rw [(compensated_force_rows p b u v i).1]
    exact le_rfl
  · apply ((haχ.sub_sq hcχ).sub_sq hw').of_site_norm_le
    intro i
    rw [(compensated_force_rows p b u v i).2]
    exact le_rfl

private theorem normalized_force_algebra (t a b d L : ℂ) (ht : t ≠ 0) :
    (t * (a - b) - d) / t - L = (a - b - L) - d / t := by
  rw [sub_div, mul_div_cancel_left₀ _ ht]
  ring

/-- The exact input minus its leading interaction consists of the native
    force remainders and the defect of the reference. -/
theorem normalized_live_force_split (h : ℝ) (hh : h ≠ 0) (live ref : History) (n : ℕ) :
    let p := (ref (n + 1)).1
    let b := fun i => (ref (n + 1)).2 i - 19
    let u := fun i => (live (n + 1)).1 i - p i
    let v := fun i => (live (n + 1)).2 i - (ref (n + 1)).2 i
    (fun i => matterErrorInput h live ref n i / (h : ℂ) ^ 2 -
        leadingMatterForce (p i) (b i) (u i) (v i)) =
      (fun i => (onsiteCompensatedForces p b u v).1 i - matterStepDefect h ref n i / (h : ℂ) ^ 2) ∧
    (fun i => regulatorErrorInput h live ref n i / (h : ℂ) ^ 2 -
        leadingRegulatorForce (p i) (u i)) =
      (fun i => (onsiteCompensatedForces p b u v).2 i - regulatorStepDefect h ref n i / (h : ℂ) ^
        2) := by
  intro p b u v
  have e₁ : (fun i => p i + u i) = (live (n + 1)).1 := by
    funext i
    dsimp only [u]
    ring
  have e₂ : (fun i => 19 + b i + v i) = (live (n + 1)).2 := by
    funext i
    dsimp only [b, v]
    ring
  have e₃ : (fun i => 19 + b i) = (ref (n + 1)).2 := by
    funext i
    dsimp only [b]
    ring
  have hh' : (h : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh)
  constructor
  · funext i
    have h (i : CubicSite) : (onsiteCompensatedForces p b u v).1 i =
        matterSource (live (n + 1)).1 (live (n + 1)).2 i - matterSource (ref (n + 1)).1 (ref (n +
          1)).2 i -
          leadingMatterForce (p i) (b i) (u i) (v i) := by
      unfold onsiteCompensatedForces
      dsimp only
      rw [e₁, e₂, e₃]
    rw [h]
    exact normalized_force_algebra _ _ _ _ _ hh'
  · funext i
    have h (i : CubicSite) : (onsiteCompensatedForces p b u v).2 i =
        regulatorSource (live (n + 1)).1 (live (n + 1)).2 i - regulatorSource (ref (n + 1)).1 (ref
          (n + 1)).2 i -
          leadingRegulatorForce (p i) (u i) := by
      unfold onsiteCompensatedForces
      dsimp only
      rw [e₁, e₂, e₃]
    rw [h]
    exact normalized_force_algebra _ _ _ _ _ hh'

/-- Bound the leading matter term on the middle or aligned layer from
    the same two norms that the link energy controls. -/
theorem leading_matter_spatial (p b u v : Profile CubicSite) {P A U K : ℝ}
    (hP : 0 ≤ P) (hA : 0 < A) (hK : 0 < K) (hb : ∀ i, ‖b i + v i‖ ≤ P)
    (hp : SpatialBound 3 p A) (hu : SpatialBound 2 u U) (hv : SpatialBound 6 v K) :
    SpatialBound 2 (fun i => leadingMatterForce (p i) (b i) (u i) (v i))
      (38 * (P * U + A * K)) := by
  let f (i : CubicSite) := b i + v i
  have hf := SpatialBound.mul_bounded_left hP hb hu
  have hprod := SpatialBound.mul_three_six hA hK hp hv
  rw [mul_add]
  refine SpatialBound.sq_of_norm_add (hf.scale_real (by norm_num : 0 ≤ (38 : ℝ)))
    (hprod.scale_real (by norm_num : 0 ≤ (38 : ℝ))) (fun i => ?_)
  have he : leadingMatterForce (p i) (b i) (u i) (v i) =
      (-38 : ℂ) * ((↑(f i).re : ℂ) * u i + (↑(v i).re : ℂ) * p i) := by
    simp only [leadingMatterForce, f, add_re, ofReal_add]
    ring
  rw [he]
  simp only [norm_mul, show ‖(-38 : ℂ)‖ = 38 by norm_num,
    show ‖(↑(38 : ℝ) : ℂ)‖ = 38 by norm_num]
  have habs (a w : ℂ) : ‖(↑a.re : ℂ) * w‖ ≤ ‖a‖ * ‖w‖ := by
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_re_le_norm a) (norm_nonneg w)
  have h := (norm_add_le _ _).trans (add_le_add (habs (f i) (u i)) (habs (v i) (p i)))
  calc
    _ ≤ 38 * (‖f i‖ * ‖u i‖ + ‖v i‖ * ‖p i‖) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

/-- Instantiate the spatial force estimates on the exact middle layer.
    Each normalized reference defect is carried through with coefficient one. -/
theorem live_middle_force_from_bonds (h : ℝ) (hh : h ≠ 0) (live ref : History) (n : ℕ)
    {P A B U K Dp Dc : ℝ} (hP : 0 < P) (hP₁ : P ≤ 1) (hA : 0 < A) (hB : 0 < B)
    (hK : 0 < K) (hKP : K ≤ P) :
    let p := (ref (n + 1)).1
    let b := fun i => (ref (n + 1)).2 i - 19
    let u := fun i => (live (n + 1)).1 i - p i
    let v := fun i => (live (n + 1)).2 i - (ref (n + 1)).2 i
    (∀ i, ‖p i‖ ≤ P) → (∀ i, ‖b i‖ ≤ P) → BondBound 3 p P → BondBound 3 b P →
    SpatialBound 3 (stencil infiniteC19 (fun i => (19 + b i) * p i)) P →
    SpatialBound 3 p A → SpatialBound 6 b B → SpatialBound 2 u U →
    Filter.Tendsto u Filter.cofinite (nhds 0) → Filter.Tendsto v Filter.cofinite (nhds 0) →
    Summable (fun i => bondPair infiniteC19 u u i) → Summable (fun i => bondPair infiniteC19 v v
      i) →
    totalBondSq u ≤ (K / 3) ^ 2 → totalBondSq v ≤ (K / 3) ^ 2 →
    SpatialBound 2 (fun i => matterStepDefect h ref n i / (h : ℂ) ^ 2) Dp →
    SpatialBound 2 (fun i => regulatorStepDefect h ref n i / (h : ℂ) ^ 2) Dc →
    SpatialBound 2 (fun i => matterErrorInput h live ref n i / (h : ℂ) ^ 2 -
      leadingMatterForce (p i) (b i) (u i) (v i)) (22 * P * K + (11 * P ^ 2 * U + 3 * P * (A * K))
        + Dp) ∧
    SpatialBound 2 (fun i => regulatorErrorInput h live ref n i / (h : ℂ) ^ 2 -
      leadingRegulatorForce (p i) (u i)) (7 * P * K + (6 * P ^ 2 * U + P * (A * K)) + 20 * P ^ 2 *
        (B ^ 2 * K + K ^ 2 * K) + Dc) := by
  intro p b u v hp hb dp db hS hp₃ hb₆ hu₂ hfaru hfarv hu hv hU hV hDp hDc
  obtain ⟨hp₀, hc₀⟩ := onsite_compensated_forces_from_bonds p b u v hP hP₁ hA hB hK hKP
    hp hb dp db hS hp₃ hb₆ hu₂ hfaru hfarv hu hv hU hV
  obtain ⟨hpSplit, hcSplit⟩ := normalized_live_force_split h hh live ref n
  exact ⟨hpSplit.symm ▸ hp₀.sub_sq hDp, hcSplit.symm ▸ hc₀.sub_sq hDc⟩

private theorem re_product_bound (f g : Profile CubicSite) {F G : ℝ} (hF : 0 ≤ F)
    (hf : ∀ i, ‖f i‖ ≤ F) (hg : SpatialBound 2 g G) :
    SpatialBound 2 (fun i => (↑(f i).re : ℂ) * g i) (F * G) := by
  refine (SpatialBound.mul_bounded_left hF hf hg).of_site_norm_le ?_
  intro i
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_re_le_norm _) (norm_nonneg _)

private theorem re_product_bound_rev (f g : Profile CubicSite) {F G : ℝ} (hG : 0 ≤ G)
    (hf : SpatialBound 2 f F) (hg : ∀ i, ‖g i‖ ≤ G) :
    SpatialBound 2 (fun i => (↑(f i).re : ℂ) * g i) (G * F) := by
  refine (SpatialBound.mul_bounded_left hG hg hf).of_site_norm_le ?_
  intro i
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, mul_comm ‖g i‖]
  exact mul_le_mul_of_nonneg_right (abs_re_le_norm _) (norm_nonneg _)

private theorem real_pair_bound (f g : Profile CubicSite) {F G : ℝ} (hF : 0 ≤ F)
    (hf : ∀ i, ‖f i‖ ≤ F) (hg : SpatialBound 2 g G) :
    SpatialBound 2 (fun i => (↑(realPair (f i) (g i)) : ℂ)) (F * G) := by
  refine (SpatialBound.mul_bounded_left hF hf hg).of_site_norm_le ?_
  intro i
  rw [norm_real, Real.norm_eq_abs, norm_mul]
  exact abs_realPair_le _ _

/-- Spatial force-centering bound. It uses the exact offsets between the
    native middle layer and the carrier-aligned segment used by the work
    identity. The χ amplitude itself only enters as a pointwise bound. -/
theorem leading_force_centering_spatial (a b u v ar br ur vr : Profile CubicSite)
    {P U Da Db Du Dv : ℝ} (hP : 0 ≤ P) (hDb : 0 ≤ Db) (hu₂ : SpatialBound 2 u U)
    (hda : SpatialBound 2 (fun i => ar i - a i) Da)
    (hdb : ∀ i, ‖br i - b i‖ ≤ Db)
    (hdu : SpatialBound 2 (fun i => ur i - u i) Du)
    (hdv : SpatialBound 2 (fun i => vr i - v i) Dv)
    (ha : ∀ i, ‖a i‖ ≤ P) (har : ∀ i, ‖ar i‖ ≤ P)
    (hu : ∀ i, ‖u i‖ ≤ P) (hur : ∀ i, ‖ur i‖ ≤ P)
    (hvr : ∀ i, ‖vr i‖ ≤ P) (hbrv : ∀ i, ‖br i + vr i‖ ≤ P) :
    SpatialBound 2 (fun i => leadingMatterForce (ar i) (br i) (ur i) (vr i) -
        leadingMatterForce (a i) (b i) (u i) (v i))
      (38 * (P * Du + (Db + Dv) * U + P * Da + P * Dv)) ∧
    SpatialBound 2 (fun i => leadingRegulatorForce (ar i) (ur i) - leadingRegulatorForce (a i) (u
      i))
      (19 * (2 * (P * Du) + 2 * (P * Da) + (2 * P) * Du)) := by
  let f₁ i := (↑(br i + vr i).re : ℂ) * (ur i - u i)
  let f₂ i := (↑((br i - b i) + (vr i - v i)).re : ℂ) * u i
  let f₃ i := (↑(vr i).re : ℂ) * (ar i - a i)
  let f₄ i := (↑(vr i - v i).re : ℂ) * a i
  have h₁ : SpatialBound 2 f₁ (P * Du) := re_product_bound _ _ hP hbrv hdu
  have h₂ : SpatialBound 2 f₂ ((Db + Dv) * U) := re_product_bound _ _ (add_nonneg hDb hdv.1)
    (fun i => (norm_add_le _ _).trans (add_le_add (hdb i) (hdv.site_le (by decide) i))) hu₂
  have h₃ : SpatialBound 2 f₃ (P * Da) := re_product_bound _ _ hP hvr hda
  have h₄ : SpatialBound 2 f₄ (P * Dv) := re_product_bound_rev _ _ hP hdv ha
  let g₁ i := (↑(realPair (ar i) (ur i - u i)) : ℂ)
  let g₂ i := (↑(realPair (u i) (ar i - a i)) : ℂ)
  let g₃ i := (↑(realPair (ur i + u i) (ur i - u i)) : ℂ)
  have hg₁ : SpatialBound 2 g₁ (P * Du) := real_pair_bound _ _ hP har hdu
  have hg₂ : SpatialBound 2 g₂ (P * Da) := real_pair_bound _ _ hP hu hda
  have hg₃ : SpatialBound 2 g₃ ((2 * P) * Du) := real_pair_bound _ _ (by positivity)
    (fun i => (norm_add_le _ _).trans (by linarith only [hu i, hur i])) hdu
  have hf := (((h₁.add_sq h₂).add_sq h₃).add_sq h₄).mul_const (-38 : ℂ)
  have hg := (((hg₁.scale_real (by norm_num : 0 ≤ (2 : ℝ))).add_sq
    (hg₂.scale_real (by norm_num : 0 ≤ (2 : ℝ)))).add_sq hg₃).mul_const (-19 : ℂ)
  constructor
  · refine (by simpa only [show ‖(-38 : ℂ)‖ = 38 by norm_num] using hf :
      SpatialBound 2 (fun i => (-38 : ℂ) * (((f₁ + f₂) + f₃) + f₄) i) (38 * (P * Du + (Db + Dv) *
        U + P * Da + P * Dv)))
      |>.of_site_norm_le (fun i => ?_)
    have eq : leadingMatterForce (ar i) (br i) (ur i) (vr i) -
        leadingMatterForce (a i) (b i) (u i) (v i) = (-38 : ℂ) * (((f₁ + f₂) + f₃) + f₄) i := by
      simp only [leadingMatterForce, f₁, f₂, f₃, f₄, Pi.add_apply, add_re, sub_re, ofReal_add,
        ofReal_sub]
      ring
    exact (congrArg norm eq).le
  · have hReg : SpatialBound 2 (fun i => (-19 : ℂ) * ((2 * g₁ i + 2 * g₂ i) + g₃ i))
        (19 * (2 * (P * Du) + 2 * (P * Da) + (2 * P) * Du)) := by
      simpa only [show ‖(-19 : ℂ)‖ = 19 by norm_num, Pi.add_apply, ofReal_ofNat] using hg
    refine hReg.of_site_norm_le (fun i => ?_)
    have eq : leadingRegulatorForce (ar i) (ur i) - leadingRegulatorForce (a i) (u i) =
        (-19 : ℂ) * ((2 * g₁ i + 2 * g₂ i) + g₃ i) := by
      have hr : normSq (ar i + ur i) - normSq (ar i) - (normSq (a i + u i) - normSq (a i)) =
        2 * realPair (ar i) (ur i - u i) + 2 * realPair (u i) (ar i - a i) + realPair (ur i + u i)
          (ur i - u i) := by
        simp [normSq_apply, realPair, mul_re]; ring
      simp only [leadingRegulatorForce, g₁, g₂, g₃]
      rw [← mul_sub, ← ofReal_sub, hr]
      push_cast
      rfl
    exact (congrArg norm eq).le

end
end C19SchrodingerPoisson
