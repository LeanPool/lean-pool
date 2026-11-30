/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixGap
public import LeanPool.Hilbert16.Proof.Analysis.HalfOrbitClock

/-! # Transport of saddle branch routes by a positive change of speed

Source: §2.3, lines 232–249 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
The same balls, rays and compact corridors can be retained; only rates and travel
windows change. Bounds on a corridor suffice for a common travel window.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.SeparatrixGap

private theorem reciprocal_integral_bounds {a b K : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hK : 0 < K) (hint : IntervalIntegrable (fun x ↦ (f x)⁻¹) MeasureTheory.volume a b)
    (hbound : ∀ x ∈ Icc a b, 1 ≤ f x ∧ f x ≤ K) :
    (b - a) / K ≤ (∫ x in a..b, (f x)⁻¹) ∧ (∫ x in a..b, (f x)⁻¹) ≤ b - a := by
  have hl := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ K⁻¹)
      MeasureTheory.volume a b) hint
    (fun x hx ↦ (inv_le_inv₀ hK (zero_lt_one.trans_le (hbound x hx).1)).mpr (hbound x hx).2)
  have hu := intervalIntegral.integral_mono_on hab hint
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ))
      MeasureTheory.volume a b)
    (fun x hx ↦ inv_le_one_of_one_le₀ (hbound x hx).1)
  exact ⟨by simpa [intervalIntegral.integral_const, div_eq_mul_inv] using hl,
    by simpa [intervalIntegral.integral_const] using hu⟩

/-- Positive changes of speed preserve both actual hit relations on fixed geometric
routes, after enlarging their travel windows.

Source: §2.3, lines 232–249, in particular `dt₀ = h_T dt`. This expands the time-change
step without reconstructing saddle charts or requiring uniform bounds on entire tails.

Proof: choose K≥1 bounding h on the compact corridor. Keep the equilibrium, ball, ray
and corridor; multiply the rate by h at the equilibrium and use time window
(timeMin/(K+1), timeMax+1). The supplied derivative identity gives the two eigenvectors
and preserves opposite signs. The field identity preserves zeros and regular points.
For each old hit separately, adjoin its limiting equilibrium to its half-orbit image.
This set is compact and lies in D. Thus h has an upper bound there, and halfOrbitClock
provides an increasing bijective clock θ(s)=∫₀ˢ1/h(γ(u))du and inverse ψ. Compose γ
with ψ. The chain rule and the field identity give the new ODE. The infinite end,
normalized ray, initial section point and absence of other hits are preserved by ψ.
On the finite corridor segment 1/K≤1/h≤1, hence its new duration τ satisfies
T/K≤τ≤T. Therefore timeMin/(K+1)<τ<timeMax+1. Monotonicity sends the old tail and
corridor time intervals onto their new counterparts. This proves both hit transfers;
the incoming case uses θ(T), and the outgoing case uses -θ(-T). -/
theorem branchRoutePositiveTimeChange
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {W : Set Q} {V V' : Q → Hilbert16Target.Plane → Hilbert16Target.Plane}
    {Ω : Set (Q × Hilbert16Target.Plane)} {S : SignedSection}
    (B : BranchRoute W V Ω S) (U : Set Q) (hUW : U ⊆ W)
    (D : Set Hilbert16Target.Plane) (hΩD : Ω ⊆ univ ×ˢ D)
    (h : Hilbert16Target.Plane → ℝ) (hh : ContinuousOn h D)
    (hpos : ∀ z ∈ D, 1 ≤ h z)
    (hfield : ∀ q ∈ U, ∀ z ∈ D, V' q z = h z • V q z)
    (hjet : ∀ q ∈ U, fderiv ℝ (V' q) (B.equilibrium q) =
      h (B.equilibrium q) • fderiv ℝ (V q) (B.equilibrium q)) :
    ∃ B' : BranchRoute U V' (U ×ˢ D) S,
      B'.equilibrium = B.equilibrium ∧ B'.ray = B.ray ∧
      B'.rate = (fun q ↦ h (B.equilibrium q) * B.rate q) ∧
      (∀ q ∈ U, ∀ s, IsUnstableHit B q s → IsUnstableHit B' q s) ∧
      (∀ q ∈ U, ∀ s, IsStableHit B q s → IsStableHit B' q s) := by
  classical
  by_cases hU : U.Nonempty
  swap
  · let B' : BranchRoute U V' (U ×ˢ D) S := {
      B with
      equilibrium_smooth := B.equilibrium_smooth.mono hUW
      equilibrium_zero := fun q hq ↦ (hU ⟨q, hq⟩).elim
      ball_in_domain := fun q hq ↦ (hU ⟨q, hq⟩).elim
      ball_avoids_section := fun q hq ↦ B.ball_avoids_section q (hUW hq)
      ray_continuous := B.ray_continuous.mono hUW
      ray_unit := fun q hq ↦ B.ray_unit q (hUW hq)
      rate := fun q ↦ h (B.equilibrium q) * B.rate q
      rate_continuous := fun q hq ↦ (hU ⟨q, hq⟩).elim
      eigenvector := fun q hq ↦ (hU ⟨q, hq⟩).elim
      opposite_eigenvalue := fun q hq ↦ (hU ⟨q, hq⟩).elim
      corridor_in_domain := fun q hq ↦ (hU ⟨q, hq⟩).elim
      corridor_regular := fun q hq ↦ (hU ⟨q, hq⟩).elim }
    exact ⟨B', rfl, rfl, rfl, fun q hq ↦ (hU ⟨q, hq⟩).elim,
      fun q hq ↦ (hU ⟨q, hq⟩).elim⟩
  obtain ⟨q₀, hq₀⟩ := hU
  have heD (q) (hq : q ∈ U) : B.equilibrium q ∈ D :=
    (hΩD (B.ball_in_domain q (hUW hq) _ (Metric.mem_ball_self B.radius_pos))).2
  have hcD : B.corridor ⊆ D := fun z hz ↦
    (hΩD (B.corridor_in_domain q₀ (hUW hq₀) z hz)).2
  obtain ⟨K₀, hK₀⟩ := B.corridor_compact.bddAbove_image (hh.mono hcD)
  let K := max K₀ 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcK (z) (hz : z ∈ B.corridor) : h z ≤ K :=
    (hK₀ (mem_image_of_mem h hz)).trans (le_max_left _ _)
  have hepos (q) (hq : q ∈ U) : 0 < h (B.equilibrium q) :=
    zero_lt_one.trans_le (hpos _ (heD q hq))
  let B' : BranchRoute U V' (U ×ˢ D) S := {
    B with
    equilibrium_smooth := B.equilibrium_smooth.mono hUW
    equilibrium_zero := fun q hq ↦ by
      rw [hfield q hq _ (heD q hq), B.equilibrium_zero q (hUW hq), smul_zero]
    ball_in_domain := fun q hq z hz ↦
      ⟨hq, (hΩD (B.ball_in_domain q (hUW hq) z hz)).2⟩
    ball_avoids_section := fun q hq ↦ B.ball_avoids_section q (hUW hq)
    ray_continuous := B.ray_continuous.mono hUW
    ray_unit := fun q hq ↦ B.ray_unit q (hUW hq)
    rate := fun q ↦ h (B.equilibrium q) * B.rate q
    rate_continuous := (hh.comp (B.equilibrium_smooth.continuousOn.mono hUW)
      (fun q hq ↦ heD q hq)).mul (B.rate_continuous.mono hUW)
    eigenvector := fun q hq ↦ by
      rw [hjet q hq]
      simp only [smul_apply, B.eigenvector q (hUW hq), smul_smul]
    opposite_eigenvalue := fun q hq ↦ by
      obtain ⟨r, w, hr, hw, he⟩ := B.opposite_eigenvalue q (hUW hq)
      refine ⟨h (B.equilibrium q) * r, w, ?_, hw, ?_⟩
      · have hp := mul_pos (hepos q hq) (hepos q hq)
        nlinarith [mul_neg_of_pos_of_neg hp hr]
      · rw [hjet q hq]
        simp only [smul_apply, he, smul_smul]
    corridor_in_domain := fun q hq z hz ↦ ⟨hq, hcD hz⟩
    corridor_regular := fun q hq z hz ↦ by
      rw [hfield q hq z (hcD hz)]
      exact smul_ne_zero (ne_of_gt (zero_lt_one.trans_le (hpos z (hcD hz))))
        (B.corridor_regular q (hUW hq) z hz)
    timeMin := B.timeMin / (K + 1)
    timeMax := B.timeMax + 1
    timeMin_pos := div_pos B.timeMin_pos (by linarith)
    timeMin_lt_max := by
      have hd : B.timeMin / (K + 1) ≤ B.timeMin :=
        (div_le_self B.timeMin_pos.le (by dsimp [K]; linarith [le_max_right K₀ 1]))
      linarith [B.timeMin_lt_max] }
  refine ⟨B', rfl, rfl, rfl, ?_, ?_⟩
  · intro q hq s hs
    rcases hs with ⟨hs, T, γ, hT, hγ, hzero, hlim, hray, htail, hcorr, hno⟩
    have hTpos : 0 < T := B.timeMin_pos.trans hT.1
    have hγD : MapsTo γ (Iic 0) D := by
      intro t ht
      by_cases hle : t ≤ -T
      · exact (hΩD (B.ball_in_domain q (hUW hq) _ (htail t hle).1)).2
      · exact hcD (hcorr t ⟨le_of_not_ge hle, ht⟩)
    obtain ⟨M, ψ, R⟩ := halfOrbitClock D (V q) h hh hpos γ (B.equilibrium q)
      (heD q hq) (Iic 0) (Or.inr rfl) hγ hγD
      ⟨fun heq ↦ False.elim (by
        have hn := congrArg (fun A : Set ℝ ↦ (1 : ℝ) ∈ A) heq
        norm_num at hn), fun _ ↦ hlim⟩
    let θ := fun t ↦ ∫ u in (0 : ℝ)..t, (h (γ u))⁻¹
    let τ := -θ (-T)
    have hψ0 : ψ 0 = 0 := R.inverse_zero
    have hψD (t) (ht : t ≤ 0) : γ (ψ t) ∈ D := hγD (R.inverse_bij.mapsTo ht)
    have hseg : Icc (-T) 0 ⊆ Iic 0 := fun _ ht ↦ ht.2
    have hint : IntervalIntegrable (fun u ↦ (h (γ u))⁻¹) MeasureTheory.volume (-T) 0 :=
      ((hh.comp hγ.continuousOn hγD).inv₀
        (fun t ht ↦ (zero_lt_one.trans_le (hpos _ (hγD ht))).ne')).mono
        (by simpa only [uIcc_of_le (neg_nonpos.mpr hTpos.le)] using hseg) |>.intervalIntegrable
    have hb : T / K ≤ τ ∧ τ ≤ T := by
      have he : τ = ∫ u in -T..0, (h (γ u))⁻¹ := by
        dsimp [τ, θ]
        rw [intervalIntegral.integral_symm, neg_neg]
      rw [he]
      simpa only [zero_sub, neg_neg] using
        reciprocal_integral_bounds (neg_nonpos.mpr hTpos.le) hK hint
          (fun t ht ↦ ⟨hpos _ (hγD ht.2), hcK _ (hcorr t ht)⟩)
    have hτ : τ ∈ Ioo B'.timeMin B'.timeMax := by
      constructor
      · change B.timeMin / (K + 1) < τ
        have hlt : B.timeMin / (K + 1) < T / K :=
          (div_lt_div_iff₀ (by linarith : 0 < K + 1) hK).mpr (by nlinarith [hT.1])
        exact hlt.trans_le hb.1
      · change τ < B.timeMax + 1
        linarith [hT.2]
    refine ⟨hs, τ, γ ∘ ψ, hτ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have hd := R.orbit t ht
      simpa only [Function.comp_apply, hfield q hq _ (hψD t ht)] using hd
    · exact R.initial.trans hzero
    · exact hlim.comp (R.ends atBot (Or.inr ⟨rfl, Subset.rfl⟩)).2.1
    · exact hray.comp (R.ends atBot (Or.inr ⟨rfl, Subset.rfl⟩)).2.1
    · intro t ht
      have ht0 : t ≤ 0 := ht.trans (neg_nonpos.mpr
        (B'.timeMin_pos.trans hτ.1).le)
      have hψ : ψ t ≤ -T := by
        have hθ : t ≤ θ (-T) := by simpa [τ] using ht
        simpa only [R.left_inv (-T) (neg_nonpos.mpr hTpos.le)] using
          R.inverse_strictMono.monotoneOn ht0
            (R.primitive_bij.mapsTo (by linarith : -T ≤ 0)) hθ
      exact htail _ hψ
    · intro t ht
      have hψ : -T ≤ ψ t := by
        have hθ : θ (-T) ≤ t := by simpa [τ] using ht.1
        simpa only [R.left_inv (-T) (neg_nonpos.mpr hTpos.le)] using
          R.inverse_strictMono.monotoneOn
            (R.primitive_bij.mapsTo (by linarith : -T ≤ 0)) ht.2 hθ
      exact hcorr _ ⟨hψ, R.inverse_bij.mapsTo ht.2⟩
    · intro t ht
      apply hno
      simpa only [hψ0] using R.inverse_strictMono ht.le (show (0 : ℝ) ∈ Iic 0 by norm_num) ht
  · intro q hq s hs
    rcases hs with ⟨hs, T, γ, hT, hγ, hzero, hlim, hray, htail, hcorr, hno⟩
    have hTpos : 0 < T := B.timeMin_pos.trans hT.1
    have hγD : MapsTo γ (Ici 0) D := by
      intro t ht
      by_cases hle : T ≤ t
      · exact (hΩD (B.ball_in_domain q (hUW hq) _ (htail t hle).1)).2
      · exact hcD (hcorr t ⟨ht, le_of_not_ge hle⟩)
    obtain ⟨M, ψ, R⟩ := halfOrbitClock D (V q) h hh hpos γ (B.equilibrium q)
      (heD q hq) (Ici 0) (Or.inl rfl) hγ hγD
      ⟨fun _ ↦ hlim, fun heq ↦ False.elim (by
        have hn := congrArg (fun A : Set ℝ ↦ (1 : ℝ) ∈ A) heq
        norm_num at hn)⟩
    let θ := fun t ↦ ∫ u in (0 : ℝ)..t, (h (γ u))⁻¹
    let τ := θ T
    have hψ0 : ψ 0 = 0 := R.inverse_zero
    have hψD (t) (ht : 0 ≤ t) : γ (ψ t) ∈ D := hγD (R.inverse_bij.mapsTo ht)
    have hseg : Icc 0 T ⊆ Ici 0 := fun _ ht ↦ ht.1
    have hint : IntervalIntegrable (fun u ↦ (h (γ u))⁻¹) MeasureTheory.volume 0 T :=
      ((hh.comp hγ.continuousOn hγD).inv₀
        (fun t ht ↦ (zero_lt_one.trans_le (hpos _ (hγD ht))).ne')).mono
        (by simpa only [uIcc_of_le (hTpos.le)] using hseg) |>.intervalIntegrable
    have hb : T / K ≤ τ ∧ τ ≤ T := by
      simpa only [τ, θ, sub_zero] using
        reciprocal_integral_bounds hTpos.le hK hint
          (fun t ht ↦ ⟨hpos _ (hγD ht.1), hcK _ (hcorr t ht)⟩)
    have hτ : τ ∈ Ioo B'.timeMin B'.timeMax := by
      constructor
      · change B.timeMin / (K + 1) < τ
        have hlt : B.timeMin / (K + 1) < T / K :=
          (div_lt_div_iff₀ (by linarith : 0 < K + 1) hK).mpr (by nlinarith [hT.1])
        exact hlt.trans_le hb.1
      · change τ < B.timeMax + 1
        linarith [hT.2]
    refine ⟨hs, τ, γ ∘ ψ, hτ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have hd := R.orbit t ht
      simpa only [Function.comp_apply, hfield q hq _ (hψD t ht)] using hd
    · exact R.initial.trans hzero
    · exact hlim.comp (R.ends atTop (Or.inl ⟨rfl, Subset.rfl⟩)).2.1
    · exact hray.comp (R.ends atTop (Or.inl ⟨rfl, Subset.rfl⟩)).2.1
    · intro t ht
      have ht0 : 0 ≤ t := (le_of_lt (B'.timeMin_pos.trans hτ.1)).trans ht
      have hψ : T ≤ ψ t := by
        have hθ : θ T ≤ t := ht
        simpa only [R.left_inv T hTpos.le] using
          R.inverse_strictMono.monotoneOn
            (R.primitive_bij.mapsTo hTpos.le) ht0 hθ
      exact htail _ hψ
    · intro t ht
      have hψ : ψ t ≤ T := by
        have hθ : t ≤ θ T := ht.2
        simpa only [R.left_inv T hTpos.le] using
          R.inverse_strictMono.monotoneOn ht.1
            (R.primitive_bij.mapsTo hTpos.le) hθ
      exact hcorr _ ⟨R.inverse_bij.mapsTo ht.1, hψ⟩
    · intro t ht
      apply hno
      simpa only [hψ0] using R.inverse_strictMono (show (0 : ℝ) ∈ Ici 0 by norm_num) ht.le ht

end Hilbert16.SeparatrixGap
