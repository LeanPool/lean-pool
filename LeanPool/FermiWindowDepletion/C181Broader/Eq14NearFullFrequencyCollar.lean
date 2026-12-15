/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10ApertureSpectrum
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Eq14 Near Full Frequency Collar -/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology

namespace C181Broader

/-- Approximating the true band from inside by a homothety about an
interior point. The bounded padding is retained in the original coordinates. -/
@[expose] def eq14InwardPhysicalBand {d : ℕ} (F : Set (PhysicalSpace d))
    (p : PhysicalSpace d) (θ : ℝ) : Set (PhysicalSpace d) :=
  (θ • p) +ᵥ ((1-θ) • F)

private theorem eq14_inward_band_image {d : ℕ} (F : Set (PhysicalSpace d))
    (p : PhysicalSpace d) (θ : ℝ) :
    eq14InwardPhysicalBand F p θ =
      (fun x : PhysicalSpace d => θ • p + (1-θ) • x) '' F := by
  ext z
  change (∃ y ∈ ((1-θ) • F), θ • p + y = z) ↔
    ∃ x ∈ F, θ • p + (1-θ) • x = z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
    exact ⟨x, hx, hz⟩
  · rintro ⟨x, hx, hz⟩
    exact ⟨(1-θ) • x, ⟨x, hx, rfl⟩, hz⟩

/-- Exact interior padding and volume of a homothetically eroded native
frequency band, with no symmetry or origin assumption on F. -/
theorem eq14_inward_band_padded {d : ℕ} (F : Set (PhysicalSpace d)) (hF : IsCompact F)
    (hc : Convex ℝ F) (p : PhysicalSpace d) {r θ : ℝ} (hr : 0 ≤ r)
    (hBall : Metric.closedBall p r ⊆ F) (hθ : 0 < θ) (hθ₁ : θ < 1) :
    IsCompact (eq14InwardPhysicalBand F p θ) ∧
      eq14InwardPhysicalBand F p θ + Metric.closedBall 0 (θ * r) ⊆ F ∧
      volume.real (eq14InwardPhysicalBand F p θ) = (1-θ)^d * volume.real F := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eq14_inward_band_image]
    exact hF.image (continuous_const.add (continuous_const_smul (1-θ)))
  · intro z hz
    rcases hz with ⟨x, hx, v, hv, hz⟩
    rw [eq14_inward_band_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hv' : v ∈ θ • Metric.closedBall (0 : PhysicalSpace d) r := by
      rw [smul_closedBall θ 0 hr, smul_zero, Real.norm_of_nonneg hθ.le]
      exact hv
    obtain ⟨q, hq, rfl⟩ := hv'
    have hpq : p + q ∈ F := hBall (by
      have hq' : ‖q‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hq
      simpa only [Metric.mem_closedBall, dist_eq_norm, add_comm p q, add_sub_cancel_right] using
        hq')
    have hy' : (1-θ) • y + θ • (p + q) ∈ F :=
      hc hy hpq (sub_nonneg.mpr hθ₁.le) hθ.le (sub_add_cancel _ _)
    rw [← hz]
    convert hy' using 1
    module
  · unfold eq14InwardPhysicalBand
    rw [measureReal_def, measure_vadd, Measure.addHaar_smul_of_nonneg volume (sub_nonneg.mpr
      hθ₁.le),
      finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hθ₁.le) _)]
    rfl

/-- Arbitrarily near-full original frequency volume with a strictly positive
padding collar. A small coordinate box can be contained in this ball;
the spatial cubes and whole trial-space leakage need separate estimates. -/
theorem eq14_near_full_padded_physical_band {d : ℕ} (F : Set (PhysicalSpace d))
    (hF : IsCompact F) (hc : Convex ℝ F) (hi : (interior F).Nonempty)
    (b : ℝ) (hb : b < volume.real F) :
    ∃ (E : Set (PhysicalSpace d)) (δ : ℝ), IsCompact E ∧ 0 < δ ∧
      b < volume.real E ∧ E + Metric.closedBall 0 δ ⊆ F := by
  obtain ⟨p, hp⟩ := hi
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hr₂ : 0 < r / 2 := half_pos hr
  have hb₂ : Metric.closedBall p (r / 2) ⊆ F :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans (hBall.trans interior_subset)
  have hC : ContinuousAt (fun x : ℝ => (1-x)^d * volume.real F) 0 :=
    (((continuous_const.sub continuous_id).pow d).mul continuous_const).continuousAt
  have ht₀ : Tendsto (fun x : ℝ => (1-x)^d * volume.real F) (𝓝 0) (𝓝 (volume.real F)) := by
    simpa only [sub_zero, one_pow, one_mul] using hC.tendsto
  have hmb : ∀ᶠ θ : ℝ in 𝓝[Ioi (0 : ℝ)] 0, b < (1-θ)^d * volume.real F :=
    (ht₀.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hb)
  have hm₁ : ∀ᶠ θ : ℝ in 𝓝[Ioi (0 : ℝ)] 0, θ < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hm₀ : ∀ᶠ θ : ℝ in 𝓝[Ioi (0 : ℝ)] 0, 0 < θ := eventually_mem_nhdsWithin
  obtain ⟨θ, hθ, hθ₁, hθvol⟩ := ((hm₀.and (hm₁.and hmb))).exists
  obtain ⟨hComp, hPad, hVol⟩ := eq14_inward_band_padded F hF hc p hr₂.le hb₂ hθ hθ₁
  exact ⟨_, _, hComp, mul_pos hθ hr₂, hVol ▸ hθvol, hPad⟩

end C181Broader
