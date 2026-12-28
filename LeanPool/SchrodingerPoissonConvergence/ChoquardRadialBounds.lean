/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Order.Compact

/-! # Integral bounds for radial shooting segments

The radial fluxes are `p = r² u'` and `q = r² w'`.
The regularity at zero is expressed by vanishing flux and continuity.
The derivative identities only use strictly positive radii.
-/

@[expose] public section

namespace C19SchrodingerPoisson

open Set MeasureTheory intervalIntegral
noncomputable section

/-- Regular radial shooting data on a finite initial segment. -/
structure ChoquardRadialSegment (R : ℝ) (u w p q : ℝ → ℝ) : Prop where
  uContinuous : ContinuousOn u (Icc 0 R)
  wContinuous : ContinuousOn w (Icc 0 R)
  pContinuous : ContinuousOn p (Icc 0 R)
  qContinuous : ContinuousOn q (Icc 0 R)
  wZero : w 0 = 0
  pZero : p 0 = 0
  qZero : q 0 = 0
  uRate : ∀ r ∈ Ioo 0 R, HasDerivAt u (p r / r ^ 2) r
  wRate : ∀ r ∈ Ioo 0 R, HasDerivAt w (q r / r ^ 2) r
  pRate : ∀ r ∈ Ioo 0 R, HasDerivAt p (r ^ 2 * (w r - 1) * u r) r
  qRate : ∀ r ∈ Ioo 0 R, HasDerivAt q (r ^ 2 * (u r) ^ 2) r

namespace ChoquardRadialSegment

variable {R : ℝ} {u w p q : ℝ → ℝ}

theorem matter_flux_integral (H : ChoquardRadialSegment R u w p q) {r : ℝ}
    (hr : r ∈ Icc 0 R) : p r = ∫ s in 0..r, s ^ 2 * (w s - 1) * u s := by
  have hsub : Icc 0 r ⊆ Icc 0 R := Icc_subset_Icc_right hr.2
  have hcont : ContinuousOn (fun s => s ^ 2 * (w s - 1) * u s) (Icc 0 r) :=
    (((continuous_id.pow 2).continuousOn.mul
      ((H.wContinuous.mono hsub).sub continuousOn_const))).mul (H.uContinuous.mono hsub)
  simpa only [H.pZero, sub_zero] using
    (integral_eq_sub_of_hasDerivAt_of_le hr.1 (H.pContinuous.mono hsub)
      (fun s hs => H.pRate s (Ioo_subset_Ioo_right hr.2 hs))
      (hcont.intervalIntegrable_of_Icc hr.1)).symm

theorem potential_flux_integral (H : ChoquardRadialSegment R u w p q) {r : ℝ}
    (hr : r ∈ Icc 0 R) : q r = ∫ s in 0..r, s ^ 2 * (u s) ^ 2 := by
  have hsub : Icc 0 r ⊆ Icc 0 R := Icc_subset_Icc_right hr.2
  have hcont : ContinuousOn (fun s => s ^ 2 * (u s) ^ 2) (Icc 0 r) :=
    (continuous_id.pow 2).continuousOn.mul ((H.uContinuous.mono hsub).pow 2)
  simpa only [H.qZero, sub_zero] using
    (integral_eq_sub_of_hasDerivAt_of_le hr.1 (H.qContinuous.mono hsub)
      (fun s hs => H.qRate s (Ioo_subset_Ioo_right hr.2 hs))
      (hcont.intervalIntegrable_of_Icc hr.1)).symm

theorem potential_flux_nonneg (H : ChoquardRadialSegment R u w p q) {r : ℝ}
    (hr : r ∈ Icc 0 R) : 0 ≤ q r := by
  rw [H.potential_flux_integral hr]
  exact integral_nonneg hr.1 (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The potential never reverses while the regular radial solution exists. -/
theorem potential_monotone (H : ChoquardRadialSegment R u w p q) : MonotoneOn w (Icc 0 R) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun r => q r / r ^ 2)
    (convex_Icc _ _) H.wContinuous ?_ ?_
  · rw [interior_Icc]
    exact fun r hr => (H.wRate r hr).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun r hr => div_nonneg (H.potential_flux_nonneg (Ioo_subset_Icc_self hr)) (sq_nonneg _)

private theorem integral_radial_square (k r : ℝ) :
    ∫ s in 0..r, k * s ^ 2 = k * r ^ 3 / 3 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  ring

/-- If the matter amplitude stays between zero and its central value
    `a`, the potential bounds require only the radius and that value. -/
theorem potential_upper (H : ChoquardRadialSegment R u w p q) (a : ℝ)
    (hua : ∀ r ∈ Icc 0 R, 0 ≤ u r ∧ u r ≤ a) {r : ℝ} (hr : r ∈ Icc 0 R) :
    0 ≤ w r ∧ w r ≤ a ^ 2 * r ^ 2 / 6 ∧ q r ≤ a ^ 2 * r ^ 3 / 3 := by
  have hq (t : ℝ) (ht : t ∈ Icc 0 R) : q t ≤ a ^ 2 * t ^ 3 / 3 := by
    have hsub : Icc 0 t ⊆ Icc 0 R := Icc_subset_Icc_right ht.2
    have hu : ContinuousOn (fun s => s ^ 2 * (u s) ^ 2) (Icc 0 t) :=
      (continuous_id.pow 2).continuousOn.mul ((H.uContinuous.mono hsub).pow 2)
    have ha' : Continuous (fun s : ℝ => a ^ 2 * s ^ 2) := continuous_const.mul (continuous_id.pow 2)
    rw [H.potential_flux_integral ht, ← integral_radial_square (a ^ 2) t]
    apply integral_mono_on ht.1 (hu.intervalIntegrable_of_Icc ht.1) (ha'.intervalIntegrable 0 t)
    intro s hs
    rw [mul_comm (a ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hua s (hsub hs)).1 (hua s (hsub hs)).2 2) (sq_nonneg s)
  have hw₀ : 0 ≤ w r := by
    simpa only [H.wZero] using H.potential_monotone ⟨le_rfl, hr.1.trans hr.2⟩ hr hr.1
  have hwBound : MonotoneOn (fun t => a ^ 2 * t ^ 2 / 6 - w t) (Icc 0 R) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => a ^ 2 * t / 3 - q t / t ^ 2)
      (convex_Icc _ _)
      ((((continuous_id.pow 2).const_mul (a ^ 2)).div_const 6).continuousOn.sub H.wContinuous) ?_ ?_
    · rw [interior_Icc]
      intro t ht
      have hpow : HasDerivAt (fun z : ℝ => z ^ 2) (2 * t) t := by
        have hd := (hasDerivAt_id t).mul (hasDerivAt_id t)
        change HasDerivAt (fun z : ℝ => z * z) ((1 : ℝ) * t + t * 1) t at hd
        convert hd using 1
        · funext z; ring
        · ring
      have hd := (((hpow.const_mul (a ^ 2)).div_const 6).sub (H.wRate t ht))
      have heq : a ^ 2 * (2 * t) / 6 - q t / t ^ 2 = a ^ 2 * t / 3 - q t / t ^ 2 := by ring
      exact (heq ▸ hd).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      have h := (div_le_iff₀ (sq_pos_of_pos ht.1)).mpr (show q t ≤ a ^ 2 * t / 3 * t ^ 2 by
        convert hq t (Ioo_subset_Icc_self ht) using 1
        ring)
      exact sub_nonneg.mpr h
  have hw' := hwBound ⟨le_rfl, hr.1.trans hr.2⟩ hr hr.1
  have hwStart : (fun t : ℝ => a ^ 2 * t ^ 2 / 6 - w t) 0 = 0 := by simp [H.wZero]
  rw [hwStart] at hw'
  exact ⟨hw₀, by linarith only [hw'], hq r hr⟩

/-- The matter flux has a uniform lower bound on every segment on which
    the wave remains nonnegative and bounded by its central value. -/
theorem matter_flux_lower (H : ChoquardRadialSegment R u w p q) (a : ℝ)
    (hua : ∀ r ∈ Icc 0 R, 0 ≤ u r ∧ u r ≤ a) {r : ℝ} (hr : r ∈ Icc 0 R) :
    -a * r ^ 3 / 3 ≤ p r := by
  have hsub : Icc 0 r ⊆ Icc 0 R := Icc_subset_Icc_right hr.2
  have hp : ContinuousOn (fun s => s ^ 2 * (w s - 1) * u s) (Icc 0 r) :=
    (((continuous_id.pow 2).continuousOn.mul
      ((H.wContinuous.mono hsub).sub continuousOn_const))).mul (H.uContinuous.mono hsub)
  have ha' : Continuous (fun s : ℝ => -a * s ^ 2) := continuous_const.mul (continuous_id.pow 2)
  rw [H.matter_flux_integral hr, ← integral_radial_square (-a) r]
  apply integral_mono_on hr.1 (ha'.intervalIntegrable 0 r) (hp.intervalIntegrable_of_Icc hr.1)
  intro s hs
  have hsu := hua s (hsub hs)
  have hw := (H.potential_upper a hua (hsub hs)).1
  calc
    -a * s ^ 2 = s ^ 2 * (-a) := by ring
    _ ≤ s ^ 2 * ((w s - 1) * u s) := mul_le_mul_of_nonneg_left
      (by nlinarith only [hsu.2, mul_nonneg hw hsu.1]) (sq_nonneg s)
    _ = _ := by ring

private theorem shooting_signal_monotone_on_prefix {R T : ℝ} {u f F : ℝ → ℝ}
    (hT : T ∈ Icc 0 R) (hc : ContinuousOn f (Icc 0 R)) (hC : ContinuousOn F (Icc 0 R))
    (hF₀ : F 0 = 0)
    (hf : ∀ r ∈ Ioo 0 R, HasDerivAt f (F r / r ^ 2) r)
    (hF : ∀ r ∈ Ioo 0 R, HasDerivAt F (r ^ 2 * u r * f r) r)
    (hu : ∀ r ∈ Icc 0 R, 0 ≤ u r) (hpositive : ∀ r ∈ Ioo 0 T, 0 ≤ f r) :
    f 0 ≤ f T := by
  have hsub : Icc 0 T ⊆ Icc 0 R := Icc_subset_Icc_right hT.2
  have hinner : Ioo 0 T ⊆ Ioo 0 R := Ioo_subset_Ioo_right hT.2
  have hFn : MonotoneOn F (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun r => r ^ 2 * u r * f r)
      (convex_Icc _ _) (hC.mono hsub) ?_ ?_
    · rw [interior_Icc]
      exact fun r hr => (hF r (hinner hr)).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun r hr => mul_nonneg (mul_nonneg (sq_nonneg _) (hu r (hsub (Ioo_subset_Icc_self hr))))
        (hpositive r hr)
  have hFpos (r : ℝ) (hr : r ∈ Icc 0 T) : 0 ≤ F r := by
    rw [← hF₀]
    exact hFn ⟨le_rfl, hT.1⟩ hr hr.1
  have hfn : MonotoneOn f (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun r => F r / r ^ 2)
      (convex_Icc _ _) (hc.mono hsub) ?_ ?_
    · rw [interior_Icc]
      exact fun r hr => (hf r (hinner hr)).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun r hr => div_nonneg (hFpos r (Ioo_subset_Icc_self hr)) (sq_nonneg _)
  exact hfn ⟨le_rfl, hT.1⟩ ⟨hT.1, le_rfl⟩ hT.1

private theorem shooting_signal_preserves_sign {R : ℝ} {u f F : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 R)) (hC : ContinuousOn F (Icc 0 R))
    (h₀ : 0 < f 0) (hF₀ : F 0 = 0)
    (hf : ∀ r ∈ Ioo 0 R, HasDerivAt f (F r / r ^ 2) r)
    (hF : ∀ r ∈ Ioo 0 R, HasDerivAt F (r ^ 2 * u r * f r) r)
    (hu : ∀ r ∈ Icc 0 R, 0 ≤ u r) :
    ∀ r ∈ Icc 0 R, f 0 ≤ f r := by
  have hpos : ∀ r ∈ Icc 0 R, 0 < f r := by
    intro r hr
    by_contra! hbad
    let I := Icc (0 : ℝ) R
    let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
    let bad : Set I := {s | f s ≤ 0}
    have hclosed : IsClosed bad := isClosed_le hc.domRestrict continuous_const
    have hcompact : IsCompact ((Subtype.val : I → ℝ) '' bad) :=
      hclosed.isCompact.image continuous_subtype_val
    have hnonempty : (((Subtype.val : I → ℝ) '' bad)).Nonempty := ⟨r, ⟨⟨r, hr⟩, hbad, rfl⟩⟩
    obtain ⟨T, ht⟩ := hcompact.exists_isLeast hnonempty
    obtain ⟨z, hz, rfl⟩ := ht.1
    have hposBefore (s : ℝ) (hs : s ∈ Ioo 0 z.val) : 0 ≤ f s := by
      by_contra! hh
      have hsi : s ∈ I := ⟨hs.1.le, hs.2.le.trans z.property.2⟩
      exact (not_le_of_gt hs.2) (ht.2 ⟨⟨s, hsi⟩, hh.le, rfl⟩)
    have hcomp := shooting_signal_monotone_on_prefix z.property hc hC hF₀ hf hF hu hposBefore
    exact (not_le_of_gt h₀) (hcomp.trans hz)
  exact fun r hr => shooting_signal_monotone_on_prefix hr hc hC hF₀ hf hF hu
    (fun t ht => (hpos t (Ioo_subset_Icc_self (Ioo_subset_Ioo_right hr.2 ht))).le)

/-- The sign of the shooting comparison `u+w-1` stays on its initial
    side while the matter profile is nonnegative. The same statement
    treats small and large central amplitudes by the sign of `σ`. -/
theorem signed_shooting_comparison (H : ChoquardRadialSegment R u w p q) (σ : ℝ)
    (hσ : 0 < σ * (u 0 - 1)) (hu : ∀ r ∈ Icc 0 R, 0 ≤ u r) {r : ℝ}
    (hr : r ∈ Icc 0 R) : σ * (u 0 - 1) ≤ σ * (u r + w r - 1) := by
  let f := fun r => σ * (u r + w r - 1)
  let F := fun r => σ * (p r + q r)
  have hc : ContinuousOn f (Icc 0 R) := ((H.uContinuous.add H.wContinuous).sub
    continuousOn_const).const_mul _
  have hC : ContinuousOn F (Icc 0 R) := (H.pContinuous.add H.qContinuous).const_mul _
  have h₀ : f 0 = σ * (u 0 - 1) := by simp [f, H.wZero]
  have hF₀ : F 0 = 0 := by simp [F, H.pZero, H.qZero]
  have hf (t : ℝ) (ht : t ∈ Ioo 0 R) : HasDerivAt f (F t / t ^ 2) t := by
    have hd := (((H.uRate t ht).add (H.wRate t ht)).sub_const 1).const_mul σ
    have heq : σ * (p t / t ^ 2 + q t / t ^ 2) = F t / t ^ 2 := by dsimp only [F]; ring
    exact heq ▸ hd
  have hF (t : ℝ) (ht : t ∈ Ioo 0 R) : HasDerivAt F (t ^ 2 * u t * f t) t := by
    have hd := ((H.pRate t ht).add (H.qRate t ht)).const_mul σ
    have heq : σ * (t ^ 2 * (w t - 1) * u t + t ^ 2 * (u t) ^ 2) = t ^ 2 * u t * f t := by
      dsimp only [f]
      ring
    exact heq ▸ hd
  simpa only [h₀] using shooting_signal_preserves_sign hc hC (h₀.symm ▸ hσ) hF₀ hf hF hu r hr

end ChoquardRadialSegment
end
end C19SchrodingerPoisson
