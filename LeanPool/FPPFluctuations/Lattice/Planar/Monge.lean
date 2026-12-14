/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Planar.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convex penalties, attained min-plus composition, and the converse for difference kernels. -/

public section

namespace FPPLattice

open Set

/-- A convex function of the difference is a Monge kernel (aperture.tex l.608, "by convexity"). -/
theorem isMonge_comp_sub {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) :
    IsMonge fun a X : ℝ => φ (X - a) := by
  intro a₁ a₂ X₁ X₂ ha hX
  let l := X₁ - a₂
  let r := X₂ - a₁
  have hlr : 0 < r - l := by dsimp [l, r]; linarith
  let t := (a₂ - a₁) / (r - l)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha.le) hlr.le
  have ht' : 0 ≤ 1 - t := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hlr).2
    dsimp [l, r]
    linarith
  have hmul : t * (r - l) = a₂ - a₁ := (div_mul_cancel₀ _ hlr.ne')
  have e₁ : (1 - t) * l + t * r = X₁ - a₁ := calc
    _ = l + t * (r - l) := by ring
    _ = _ := by rw [hmul]; dsimp [l]; ring
  have e₂ : t * l + (1 - t) * r = X₂ - a₂ := calc
    _ = r - t * (r - l) := by ring
    _ = _ := by rw [hmul]; dsimp [r]; ring
  have h₁ := hφ.2 (mem_univ l) (mem_univ r) ht' ht (by ring)
  have h₂ := hφ.2 (mem_univ l) (mem_univ r) ht ht' (by ring)
  simp only [smul_eq_mul, e₁] at h₁
  simp only [smul_eq_mul, e₂] at h₂
  dsimp only
  calc
    _ ≤ ((1 - t) * φ l + t * φ r) + (t * φ l + (1 - t) * φ r) := add_le_add h₁ h₂
    _ = _ := by change _ = φ r + φ l; ring

/-- Monge kernels are preserved by min-plus composition with attained minima (aperture.tex
l.608). -/
theorem isMonge_of_isMinPlus {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]
    {K₁ : α → β → ℝ} {K₂ : β → γ → ℝ} {M : α → γ → ℝ} (h₁ : IsMonge K₁) (h₂ : IsMonge K₂)
    (hle : ∀ x y z, M x z ≤ K₁ x y + K₂ y z) (hatt : ∀ x z, ∃ y, M x z = K₁ x y + K₂ y z) :
    IsMonge M := by
  intro x₁ x₂ z₁ z₂ hx hz
  obtain ⟨u, hu⟩ := hatt x₁ z₂
  obtain ⟨v, hv⟩ := hatt x₂ z₁
  rw [hu, hv]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have h := h₂ u v z₁ z₂ huv hz
    linarith only [hle x₁ u z₁, hle x₂ v z₂, h]
  · linarith only [hle x₁ u z₁, hle x₂ u z₂]
  · have h := h₁ x₁ x₂ v u hx hvu
    linarith only [hle x₁ v z₁, hle x₂ u z₂, h]

private theorem monge_comp_sub_midpoint {H : ℝ → ℝ}
    (hM : IsMonge fun a b : ℝ => H (b - a)) (x y : ℝ) :
    H ((x + y) / 2) + H ((x + y) / 2) ≤ H x + H y := by
  suffices ordered : ∀ p q : ℝ, p < q →
      H ((p + q) / 2) + H ((p + q) / 2) ≤ H p + H q by
    rcases lt_trichotomy x y with h | rfl | h
    · exact ordered x y h
    · rw [show (x + x) / 2 = x by ring]
    · simpa only [add_comm y x, add_comm (H y) (H x)] using ordered y x h
  intro p q hpq
  let s := (p + q) / 2
  let d := (q - p) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have h := hM 0 d s (s + d) hd (lt_add_of_pos_right _ hd)
  change H (s - 0) + H (s + d - d) ≤ H (s + d - 0) + H (s - d) at h
  have hp : s - d = p := by dsimp [s, d]; ring
  have hq : s + d = q := by dsimp [s, d]; ring
  simp only [sub_zero, add_sub_cancel_right] at h
  rw [hp, hq, add_comm (H q) (H p)] at h
  exact h

/-- A continuous Monge function of `b − a` is convex (aperture.tex l.608, "taking equal increments
of `a, b`"). -/
theorem convexOn_of_isMonge_comp_sub {H : ℝ → ℝ} (hH : Continuous H)
    (hM : IsMonge fun a b : ℝ => H (b - a)) : ConvexOn ℝ univ H := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  -- Subtract the endpoint chord and maximize on the interval of interpolation parameters.
  let f (t : ℝ) := H ((1 - t) * x + t * y) - ((1 - t) * H x + t * H y)
  have hfc : Continuous f := by dsimp [f]; fun_prop
  have hzero : f 0 = 0 := by simp [f]
  have hone : f 1 = 0 := by simp [f]
  have hmid (u v : ℝ) : f ((u + v) / 2) + f ((u + v) / 2) ≤ f u + f v := by
    have h := monge_comp_sub_midpoint hM ((1 - u) * x + u * y) ((1 - v) * x + v * y)
    rw [show (((1 - u) * x + u * y) + ((1 - v) * x + v * y)) / 2 =
      (1 - (u + v) / 2) * x + ((u + v) / 2) * y by ring] at h
    dsimp only [f]
    linarith only [h]
  obtain ⟨t, ht, hmax⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_isMaxOn
    ⟨0, ⟨le_rfl, zero_le_one⟩⟩ hfc.continuousOn
  have hbound := isMaxOn_iff.mp hmax
  have hft : f t ≤ 0 := by
    -- Reflect the nearer endpoint across the maximizer so that both inputs are in the interval.
    by_cases h : t ≤ 1 / 2
    · have h₂ : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      have hm := hmid 0 (2 * t)
      rw [show (0 + 2 * t) / 2 = t by ring, hzero] at hm
      rw [zero_add] at hm
      have hsum : f t + f t ≤ f t := hm.trans (hbound _ h₂)
      linarith only [hsum]
    · have h₂ : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      have hm := hmid 1 (2 * t - 1)
      rw [show (1 + (2 * t - 1)) / 2 = t by ring, hone] at hm
      rw [zero_add] at hm
      have hsum : f t + f t ≤ f t := hm.trans (hbound _ h₂)
      linarith only [hsum]
  have hf : f b ≤ 0 := (hbound b ⟨hb, by linarith⟩).trans hft
  have ea : 1 - b = a := by linarith
  rwa [show f b = H (a • x + b • y) - (a • H x + b • H y) by simp only [f, ea, smul_eq_mul],
    sub_nonpos] at hf

end FPPLattice
