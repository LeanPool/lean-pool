/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardRadialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # A finite-radius comparison for small shooting amplitudes -/

@[expose] public section

namespace C19SchrodingerPoisson

open Set
noncomputable section

private theorem positive_endpoint_contradiction {a k : ℝ} (hk : 0 < k)
    {y v D : ℝ → ℝ}
    (hY : ∀ t ∈ Icc a (a + Real.pi / k), HasDerivAt y (v t) t)
    (hV : ∀ t ∈ Icc a (a + Real.pi / k), HasDerivAt v (D t) t)
    (hineq : ∀ t ∈ Ioo a (a + Real.pi / k), D t + k ^ 2 * y t ≤ 0)
    (hleft : 0 < y a) (hright : 0 < y (a + Real.pi / k)) : False := by
  let b := a + Real.pi / k
  have hab : a ≤ b := by dsimp [b]; linarith only [div_pos Real.pi_pos hk]
  let α := fun t : ℝ => k * (t - a)
  let F := fun t : ℝ => v t * Real.sin (α t) - y t * k * Real.cos (α t)
  have hF (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt F ((D t + k ^ 2 * y t) * Real.sin (α t)) t := by
    have hα : HasDerivAt α k t := by
      have hd := ((hasDerivAt_id t).sub_const a).const_mul k
      change HasDerivAt α (k * 1) t at hd
      rwa [mul_one] at hd
    have hs : HasDerivAt (fun z => Real.sin (α z)) (Real.cos (α t) * k) t :=
      (Real.hasDerivAt_sin (α t)).comp t hα
    have hc : HasDerivAt (fun z => Real.cos (α z)) (-Real.sin (α t) * k) t :=
      (Real.hasDerivAt_cos (α t)).comp t hα
    have h₁ := (hV t ht).mul hs
    have h₂ := ((hY t ht).mul_const k).mul hc
    have heq : D t * Real.sin (α t) + v t * (Real.cos (α t) * k) -
        ((v t * k) * Real.cos (α t) + (y t * k) * (-Real.sin (α t) * k)) =
        (D t + k ^ 2 * y t) * Real.sin (α t) := by ring
    exact heq ▸ h₁.sub h₂
  have hmon : AntitoneOn F (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t => (D t + k ^ 2 * y t) * Real.sin (α t)) (convex_Icc _ _)
      (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
    · rw [interior_Icc]
      exact fun t ht => (hF t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      have hL : 0 ≤ α t := mul_nonneg hk.le (sub_nonneg.mpr ht.1.le)
      have hR : α t ≤ Real.pi := by
        have htr : t < a + Real.pi / k := ht.2
        have h : t - a ≤ Real.pi / k := by linarith only [htr]
        have hh := (le_div_iff₀ hk).mp h
        simpa only [α, mul_comm k] using hh
      exact mul_nonpos_of_nonpos_of_nonneg (hineq t ht) (Real.sin_nonneg_of_nonneg_of_le_pi hL hR)
  have haα : α a = 0 := by simp [α]
  have hbα : α b = Real.pi := by
    dsimp [α, b]
    field_simp [hk.ne']
    ring
  have h := hmon ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  change v b * Real.sin (α b) - y b * k * Real.cos (α b) ≤
    v a * Real.sin (α a) - y a * k * Real.cos (α a) at h
  rw [haα, hbα, Real.sin_zero, Real.sin_pi, Real.cos_zero, Real.cos_pi] at h
  exact (not_le_of_gt (mul_pos hright hk))
    (by linarith only [h, mul_pos hleft hk])

/-- A central amplitude below one cannot remain positive for an entire
    interval of the comparison length `π/√(1-u(0))` at positive radius.
    This is an analytic obstruction for the normalized 3D shot. -/
theorem choquard_subcritical_segment {R : ℝ} {u w p q : ℝ → ℝ}
    (H : ChoquardRadialSegment R u w p q)
    (hbelow : u 0 < 1) (hnonneg : ∀ r ∈ Icc 0 R, 0 ≤ u r)
    (a : ℝ) (ha : 0 < a) (hb : a + Real.pi / Real.sqrt (1 - u 0) < R) :
    ¬ (0 < u a ∧ 0 < u (a + Real.pi / Real.sqrt (1 - u 0))) := by
  intro hpos
  let k := Real.sqrt (1 - u 0)
  let b := a + Real.pi / k
  have hk : 0 < k := Real.sqrt_pos.2 (sub_pos.2 hbelow)
  have hk₂ : k ^ 2 = 1 - u 0 := Real.sq_sqrt (by linarith only [hbelow])
  have hsub (t : ℝ) (ht : t ∈ Icc a b) : t ∈ Ioo 0 R :=
    ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  let y := fun t => t * u t
  let v := fun t => u t + p t / t
  let D := fun t => t * (w t - 1) * u t
  have hY (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt y (v t) t := by
    have ht₀ := (hsub t ht).1
    have hd := (hasDerivAt_id t).mul (H.uRate t (hsub t ht))
    have heq : 1 * u t + t * (p t / t ^ 2) = v t := by
      dsimp only [v]
      field_simp [ht₀.ne']
    exact heq ▸ hd
  have hV (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt v (D t) t := by
    have ht₀ := (hsub t ht).1
    have hd := (H.uRate t (hsub t ht)).add
      ((H.pRate t (hsub t ht)).div (hasDerivAt_id t) ht₀.ne')
    have heq : p t / t ^ 2 + (t ^ 2 * (w t - 1) * u t * t - p t * 1) / t ^ 2 = D t := by
      dsimp only [D]
      field_simp [ht₀.ne']
      ring
    exact heq ▸ hd
  have hi (t : ℝ) (ht : t ∈ Ioo a b) : D t + k ^ 2 * y t ≤ 0 := by
    have htR := hsub t (Ioo_subset_Icc_self ht)
    have hW := H.signed_shooting_comparison (-1) (by nlinarith only [hbelow])
      hnonneg (Ioo_subset_Icc_self htR)
    have hw : w t - u 0 ≤ 0 := by linarith only [hW, hnonneg t (Ioo_subset_Icc_self htR)]
    change t * (w t - 1) * u t + k ^ 2 * (t * u t) ≤ 0
    rw [hk₂]
    have heq : t * (w t - 1) * u t + (1 - u 0) * (t * u t) = t * u t * (w t - u 0) := by ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg htR.1.le (hnonneg t (Ioo_subset_Icc_self htR))) hw
  have hb₀ : 0 < b := by dsimp only [b]; exact add_pos ha (div_pos Real.pi_pos hk)
  exact positive_endpoint_contradiction hk hY hV hi (mul_pos ha hpos.1) (mul_pos hb₀ hpos.2)

end
end C19SchrodingerPoisson
