/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Gate.Defs
import LeanPool.FPPFluctuations.Gate.Curves
import LeanPool.FPPFluctuations.Gate.Net
import LeanPool.FPPFluctuations.Gate.Coords
import Mathlib.Topology.Order.Compact

/-! # The first circle hit of a near-minimizing tail -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Gate

open Strip

private theorem gate_exists_first_radius_hit (γ : RectifiableCurve (Pt 1)) (x : Pt 1)
    {E : ℝ} (h₀ : dist (γ.toFun 0) x < E) (h₁ : E ≤ dist (γ.toFun 1) x) :
    ∃ t ∈ Icc (0 : ℝ) 1, dist (γ.toFun t) x = E ∧
      ∀ s ∈ Ico (0 : ℝ) t, dist (γ.toFun s) x < E := by
  let f := fun t => dist (γ.clamped t) x
  have hf : Continuous f := γ.continuous_clamped.dist continuous_const
  have h0f : f 0 < E := by simpa only [f, γ.clamped_eq (left_mem_Icc.mpr zero_le_one)] using h₀
  have h1f : E ≤ f 1 := by simpa only [f, γ.clamped_eq (right_mem_Icc.mpr zero_le_one)] using h₁
  let hit := Icc (0 : ℝ) 1 ∩ f ⁻¹' ({E} : Set ℝ)
  have hhit : IsCompact hit :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (isClosed_singleton.preimage hf))
      inter_subset_left
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc zero_le_one hf.continuousOn ⟨h0f.le, h1f⟩
  have hu' : u ∈ hit := ⟨hu, he⟩
  obtain ⟨t, ht, hleast⟩ := hhit.exists_isLeast ⟨u, hu'⟩
  have htE : f t = E := ht.2
  refine ⟨t, ht.1, by simpa only [f, γ.clamped_eq ht.1] using htE, ?_⟩
  intro s hs
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans ht.1.2⟩
  by_contra! h
  have hsf : E ≤ f s := by simpa only [f, γ.clamped_eq hsI] using h
  obtain ⟨v, hv, hvE⟩ := intermediate_value_Icc hs.1 hf.continuousOn ⟨h0f.le, hsf⟩
  have hv' : v ∈ hit := ⟨⟨hv.1, hv.2.trans hsI.2⟩, hvE⟩
  exact (not_le_of_gt (hv.2.trans_lt hs.2)) (hleast hv')

/-- A tail direction exists as soon as the circle of radius `Λℓ` about `x` lies before the terminal
line: a 1-near-minimizing tail exists, it reaches that circle, it has a first point there, and the
net has a direction within its mesh. -/
theorem exists_isTailDir {m M : ℝ} (Fr : Frame m M) {x : Pt 1} {Λ ℓ : ℝ} (hx : x ∈ strip Fr.n)
    (hΛℓ : 0 < Λ * ℓ) (hn : Λ * ℓ < Fr.n - Pt.lon x) (hℓ : 0 < ℓ) :
    ∃ θ, IsTailDir Fr x Λ ℓ θ := by
  obtain ⟨γ, hγ⟩ := exists_isTail Fr hx
  have h₀ : dist (γ.toFun 0) x < Λ * ℓ := by rw [hγ.1, dist_self]; exact hΛℓ
  have h₁ : Λ * ℓ ≤ dist (γ.toFun 1) x := by
    have hl := (abs_le.mp (gate_abs_lon_sub_le_dist (γ.toFun 1) x)).2
    have he : Pt.lon (γ.toFun 1) = Fr.n := hγ.2.1
    rw [he] at hl
    exact hn.le.trans hl
  obtain ⟨t, ht, htE, hfirst⟩ := gate_exists_first_radius_hit γ x h₀ h₁
  have hv : ‖(Λ * ℓ)⁻¹ • (γ.toFun t - x)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hΛℓ), ← dist_eq_norm, htE,
      inv_mul_cancel₀ hΛℓ.ne']
  obtain ⟨θ, hθ, hdist⟩ := exists_mem_dirNet_dist_le hℓ hv
  exact ⟨θ, hθ, γ, t, hγ, ht, htE, hfirst, hdist⟩

end FPPFluctuations.Gate
