/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedBodyPlaneGridBounds
import all LeanPool.FermiWindowDepletion.C181Broader.FixedBodyPlaneGridBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Negative-tilt decompactification squeeze at fixed lattice cell scale.
The native plane-pressure limit is consumed, not proved by this module.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Pointwise Topology

namespace C181Broader

/-- Soft form of the actual centered-body Eq. (10) torus/plane squeeze.
At fixed s and negative strength u, use the literal angular weight
exp(−u·s·n) in both apertures, not the hard specialization z=0. Given the
independently identified actual real-radius plane limit, the normalized
eroded and expanded torus limits bound it. No torus limit is assumed
to be the plane limit, and the limits at each fixed s are explicit inputs. -/
theorem cor3_negative_field_torus_plane_caps {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    (cF : Convex ℝ F) {ρ : ℝ} (hρ : 0 < ρ)
    (insideF : Metric.closedBall (0 : PhysicalSpace d) ρ ⊆ F)
    {u : ℝ} (hu : 0 ≤ u)
    (a : ℝ → ℝ) (ha : ∀ R : ℝ, 1 ≤ R →
      IsEq10SpatialAction (eq10PlaneInside F (R • A)) (Real.exp (-(u * R))) (a R))
    {P : ℝ} (hP : Tendsto (fun R : ℝ ↦ a R / R^(d + 1)) atTop (𝓝 P)) :
    ∃ b > 0, ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s < s₀ → ∀ α : ℝ, 0 < α →
      ∀ (Km Kp : ℕ → Finset (LaurentModes d)) (tm tp : ℕ → ℝ) {Tₘ Tₚ : ℝ},
      (∀ n k, k ∈ Km n ↔ k ∈ fixedCellLaurentGrade
        ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) '' ((1-b * s) • F)) n) →
      (∀ n k, k ∈ Kp n ↔ k ∈ fixedCellLaurentGrade
        ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) '' ((1 + α) • F)) n) →
      (∀ n : ℕ, 0 < n → ∃ (hL : 0 < 2 * Real.pi * (n : ℝ))
        (iA : (s * (n : ℝ)) • A ⊆ centralSpatialCell (inv_pos.mpr hL)),
          IsEq10SpatialAction (eq10TorusInside (inv_pos.mpr hL) (Km n) ((s * (n : ℝ)) • A) iA)
            (Real.exp (-(u * (s * (n : ℝ))))) (tm n)) →
      (∀ n : ℕ, 0 < n → ∃ (hL : 0 < 2 * Real.pi * (n : ℝ))
        (iA : (s * (n : ℝ)) • A ⊆ centralSpatialCell (inv_pos.mpr hL)),
          IsEq10SpatialAction (eq10TorusInside (inv_pos.mpr hL) (Kp n) ((s * (n : ℝ)) • A) iA)
            (Real.exp (-(u * (s * (n : ℝ))))) (tp n)) →
      Tendsto (fun n : ℕ ↦ tm n / (s * (n : ℝ))^(d + 1)) atTop (𝓝 Tₘ) →
      Tendsto (fun n : ℕ ↦ tp n / (s * (n : ℝ))^(d + 1)) atTop (𝓝 Tₚ) →
      Tₘ ≤ P ∧ P ≤ Tₚ := by
  classical
  obtain ⟨b, hb, s₀, hs₀, finite⟩ := eq10_fixed_convex_body_printed_geometry hd A F hA hF cF hρ
    insideF
  refine ⟨b, hb, s₀, hs₀, fun s hs hsm α hα Km Kp tm tp Tₘ Tₚ km kp am ap lm lp ↦ ?_⟩
  obtain ⟨N, atN⟩ := finite s hs hsm α hα
  let Fₘ := (1-b * s) • F
  let Fₚ := (1 + α) • F
  let e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  let e₁ := fun n : ℕ ↦ ((8 : ℝ) / 7) * Real.log 8 *
    (volume.real ((s * (n : ℝ)) • A) * ((Km n).card : ℝ) / (2 * Real.pi * (n : ℝ))^d) /
      (s * (n : ℝ))^(d + 1)
  let e₂ := fun n : ℕ ↦ ((4 : ℝ) / 3) * Real.log 4 *
    (volume.real ((s * (n : ℝ)) • A) * volume.real F / (2 * Real.pi)^d) /
      (s * (n : ℝ))^(d + 1)
  have hcm : IsCompact (e '' Fₘ) :=
    (hF.smul _).image (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).continuous
  obtain ⟨l₁, l₂⟩ := fixedBody_printed_grid_errors hs A F (e '' Fₘ) hcm Km km
  have lo : Tendsto (fun n : ℕ ↦ tm n / (s * (n : ℝ))^(d + 1)-e₁ n) atTop (𝓝 Tₘ) := by
    simpa only [sub_zero] using lm.sub l₁
  have up : Tendsto (fun n : ℕ ↦ tp n / (s * (n : ℝ))^(d + 1) + e₂ n) atTop (𝓝 Tₚ) := by
    simpa only [add_zero] using lp.add l₂
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hs
  have lP : Tendsto (fun n : ℕ ↦ a (s * (n : ℝ)) / (s * (n : ℝ))^(d + 1)) atTop (𝓝 P) :=
    hP.comp ht
  have large : ∀ᶠ n : ℕ in atTop, 1 ≤ s * (n : ℝ) := ht.eventually_ge_atTop 1
  have hbds : ∀ᶠ n : ℕ in atTop,
      tm n / (s * (n : ℝ))^(d + 1)-e₁ n ≤ a (s * (n : ℝ)) / (s * (n : ℝ))^(d + 1) ∧
      a (s * (n : ℝ)) / (s * (n : ℝ))^(d + 1) ≤ tp n / (s * (n : ℝ))^(d + 1) + e₂ n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_ge_atTop N, large] with n hn hN hR
    obtain ⟨hL, iA, M, K, hm, hk, both⟩ := atN n hN
    have meq : M = Km n := Finset.ext (fun k ↦
      (hm k).trans ((fixedBody_printed_grid_mode_iff hn Fₘ k).trans (km n k).symm))
    have keq : K = Kp n := Finset.ext (fun k ↦
      (hk k).trans ((fixedBody_printed_grid_mode_iff hn Fₚ k).trans (kp n k).symm))
    subst M
    subst K
    have hz : 0 ≤ Real.exp (-(u * (s * (n : ℝ)))) := (Real.exp_pos _).le
    have hz' : Real.exp (-(u * (s * (n : ℝ)))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu (zero_le_one.trans hR)))
    obtain ⟨l, aR, r, al, ar, au, lR, Ru⟩ := both _ hz hz'
    obtain ⟨_, _, tl⟩ := am n hn
    obtain ⟨_, _, tu⟩ := ap n hn
    rw [fixedBody_action_value_eq al tl, fixedBody_action_value_eq ar (ha _ hR)] at lR
    rw [fixedBody_action_value_eq au tu, fixedBody_action_value_eq ar (ha _ hR)] at Ru
    have den : 0 ≤ (s * (n : ℝ))^(d + 1) := pow_nonneg (zero_le_one.trans hR) _
    exact ⟨by simpa only [e₁, sub_div] using div_le_div_of_nonneg_right lR den,
      by simpa only [e₂, add_div] using div_le_div_of_nonneg_right Ru den⟩
  exact ⟨le_of_tendsto_of_tendsto lo lP (hbds.mono fun _ h ↦ h.1),
    le_of_tendsto_of_tendsto lP up (hbds.mono fun _ h ↦ h.2)⟩

end C181Broader
