/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NearFullFrequencyCollar
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualNearFullForwardGrid
import all LeanPool.FermiWindowDepletion.C181Broader.Eq10OriginalPlaneTraceHaar
import all LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualPhysicalSincTensorTail
import Mathlib.Tactic.Positivity

/-! # Eq14 Actual Packing Frequency -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology

namespace C181Broader

private theorem eq14_near_full_padded_convex_physical_band {d : ℕ} (F : Set (PhysicalSpace d))
    (hF : IsCompact F) (hc : Convex ℝ F) (hi : (interior F).Nonempty)
    (b : ℝ) (hb : b < volume.real F) :
    ∃ (E : Set (PhysicalSpace d)) (δ : ℝ), IsCompact E ∧ Convex ℝ E ∧ 0 < δ ∧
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
  exact ⟨_, _, hComp, (hc.smul (1-θ)).vadd (θ • p), mul_pos hθ hr₂, hVol ▸ hθvol, hPad⟩


/-- Genuine compact convex angular erosion and its native cycle grid,
with independent positive sinc padding that stays inside the original F. -/
theorem eq14_actual_packing_frequency {d : ℕ} (F : Set (PhysicalSpace d))
    (hF : IsCompact F) (cf : Convex ℝ F) (hf : (interior F).Nonempty)
    {b : ℝ} (hb : 0 ≤ b) (hbF : b < volume.real (eq10CycleBand F)) :
    ∃ (E : Set (PhysicalSpace d)) (p b₀ ρ : ℝ),
        0 < b₀ ∧ 0 < ρ ∧ 2 * Real.pi * b₀ ≤ p ∧
        (∀ u ∈ E, ∀ v : PhysicalSpace d, (∀ i, |v.ofLp i| ≤ p) → u + v ∈ F) ∧
        (∀ ⦃h : ℝ⦄, 0 < h → h < ρ → ∃ K : Finset (Fin d → ℤ),
          (∀ k ∈ K, (2 * Real.pi) • forwardCycleMode h k ∈ E) ∧
          b < (K.card : ℝ) * h^d) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  rw [eq10CycleBand_volume] at hbF
  have hhF : b * (2 * Real.pi)^d < volume.real F := (lt_div_iff₀ (pow_pos hπ _)).1 hbF
  obtain ⟨E, δ, hE, cE, hδ, hVol, hPad⟩ := eq14_near_full_padded_convex_physical_band F hF cf hf
    _ hhF
  let C := eq10CycleBand E
  have hRep : C = ((2 * Real.pi)⁻¹ : ℝ) • E := by
    ext x
    change (2 * Real.pi) • x ∈ E ↔ x ∈ ((2 * Real.pi)⁻¹ : ℝ) • E
    rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hπ.ne'), inv_inv]
  have hC : IsCompact C := hRep ▸ hE.smul _
  have cc : Convex ℝ C := hRep ▸ cE.smul _
  have hCV : b < volume.real C := by
    change b < volume.real (eq10CycleBand E)
    rw [eq10CycleBand_volume]
    exact (lt_div_iff₀ (pow_pos hπ _)).2 hVol
  have hCV' : ENNReal.ofReal b < volume C := by
    apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hC.measure_lt_top.ne).mp
    rwa [ENNReal.toReal_ofReal hb, ← measureReal_def]
  obtain ⟨ρ, hρ, hGrid⟩ := eq14_actual_forward_grid_near_full_lower C hC cc hCV'
  let p := δ / (2 * ((d : ℝ) + 1))
  let b₀ := p / (2 * Real.pi)
  have hD : 0 < (d : ℝ) + 1 := by positivity
  have hp : 0 < p := div_pos hδ (by positivity)
  refine ⟨E, p, b₀, ρ, div_pos hp hπ, hρ, ?_, ?_, ?_⟩
  · change (2 * Real.pi) * (p / (2 * Real.pi)) ≤ p
    rw [mul_div_cancel₀ _ hπ.ne']
  · intro u hu v hv
    have hball : v ∈ Metric.closedBall (0 : PhysicalSpace d) δ := by
      by_contra h
      obtain ⟨i, hi⟩ := eq14_outside_ball_has_coordinate hδ v h
      have hsm : p < δ / ((d : ℝ) + 1) := by
        dsimp only [p]
        rw [mul_comm 2 _, ← div_div]
        exact half_lt_self (div_pos hδ hD)
      exact (not_lt_of_ge (hi.trans (hv i))) hsm
    exact hPad ⟨u, hu, v, hball, rfl⟩
  · intro h hh hlt
    obtain ⟨K, hK, hCard⟩ := hGrid hh hlt
    refine ⟨K, ?_, ?_⟩
    · intro k hk
      have hkC : forwardCycleMode h k ∈ C := interior_subset (hK k hk)
      exact hkC
    · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K.card)] at hCard
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb).mp hCard

end C181Broader
