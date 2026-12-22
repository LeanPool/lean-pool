/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Row.Decay

/-! # Derivative control from positivity and a local second derivative bound -/

@[expose] public section

open Set Real
namespace LiYau

theorem positive_slope {f g h : ℝ → ℝ} {a b t r M : ℝ} (p : 0 < r)
    (l : a ≤ t - r) (u : t + r ≤ b) (m : 0 ≤ M)
    (q : ∀ s ∈ Icc a b, 0 ≤ f s) (d : ∀ s ∈ Icc a b, HasDerivAt f (g s) s)
    (e : ∀ s ∈ Icc a b, HasDerivAt g (h s) s) (k : ∀ s ∈ Icc a b, |h s| ≤ M) :
    |g t| ≤ f t / r + M*r := by
  have i : t ∈ Icc a b := ⟨by linarith,by linarith⟩
  have c : ContinuousOn f (Icc a b) := fun s hs => (d s hs).continuousAt.continuousWithinAt
  have j (s) (hs : s ∈ Icc (t-r) (t+r)) : |g t - g s| ≤ M*r := by
    have z := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := h) (fun v hv => (e v hv).hasDerivWithinAt)
      (fun v hv => by rw [Real.norm_eq_abs]; exact k v hv)
      (Icc_subset_Icc l u hs) i
    simp only [Real.norm_eq_abs] at z
    exact z.trans (mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith [hs.2],by linarith [hs.1]⟩) m)
  apply abs_le.mpr
  constructor
  · have v : Icc t (t+r) ⊆ Icc a b := Icc_subset_Icc i.1 u
    obtain ⟨s,hs,z⟩ := exists_hasDerivAt_eq_slope f g (by linarith : t < t+r)
      (c.mono v) (fun s hs => d s (v (Ioo_subset_Icc_self hs)))
    rw [add_sub_cancel_left] at z
    have y := (abs_le.mp (j s ⟨by linarith [hs.1],hs.2.le⟩)).1
    have w := div_le_div_of_nonneg_right
      (show -f t ≤ f (t+r)-f t by linarith [q _ (v ⟨by linarith,le_rfl⟩)]) p.le
    rw [neg_div,← z] at w
    linarith
  have v : Icc (t-r) t ⊆ Icc a b := Icc_subset_Icc l i.2
  obtain ⟨s,hs,z⟩ := exists_hasDerivAt_eq_slope f g (by linarith : t-r < t)
    (c.mono v) (fun s hs => d s (v (Ioo_subset_Icc_self hs)))
  rw [sub_sub_cancel] at z
  have y := (abs_le.mp (j s ⟨hs.1.le,by linarith [hs.2]⟩)).2
  have w := div_le_div_of_nonneg_right
    (sub_le_self (f t) (q _ (v ⟨le_rfl,by linarith⟩))) p.le
  rw [← z] at w
  linarith

end LiYau
