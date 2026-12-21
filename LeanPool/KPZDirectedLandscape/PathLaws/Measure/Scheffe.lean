/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Scheffé's lemma for nonnegative densities with converging finite masses. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace PathLaws

/-- Almost-everywhere convergence of nonnegative integrable densities, with convergence
of their masses, implies convergence of their integrated absolute differences to zero. -/
theorem tendsto_integral_abs_sub_of_ae_tendsto_of_integral_tendsto
    {X : Type*} [MeasurableSpace X] :
    ∀ (μ : Measure X) (f : ℕ → X → ℝ) (g : X → ℝ),
      (∀ n, Integrable (f n) μ) → Integrable g μ →
      (∀ n, 0 ≤ᵐ[μ] f n) → 0 ≤ᵐ[μ] g →
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) →
      Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) →
      (∀ n, Integrable (fun x ↦ |f n x - g x|) μ) ∧
        Tendsto (fun n ↦ ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) := by
  intro μ f g hf hg hf_nonneg hg_nonneg h_limit h_mass
  have h_min_bound (n : ℕ) : ∀ᵐ x ∂μ, ‖min (f n x) (g x)‖ ≤ g x := by
    filter_upwards [hf_nonneg n, hg_nonneg] with x hx hy
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx hy)]
    exact min_le_right _ _
  have h_min_int (n : ℕ) : Integrable (fun x ↦ min (f n x) (g x)) μ :=
    hg.mono' (((hf n).aemeasurable.min hg.aemeasurable).aestronglyMeasurable) (h_min_bound n)
  have h_min_limit : Tendsto (fun n ↦ ∫ x, min (f n x) (g x) ∂μ) atTop
      (𝓝 (∫ x, g x ∂μ)) :=
    tendsto_integral_of_dominated_convergence g
      (fun n ↦ (h_min_int n).aestronglyMeasurable) hg h_min_bound <| by
        filter_upwards [h_limit] with x hx
        simpa only [min_self] using
          hx.min (tendsto_const_nhds (x := g x))
  have h_ident (n : ℕ) :
      (∫ x, |f n x - g x| ∂μ) =
        (∫ x, f n x ∂μ) + (∫ x, g x ∂μ) - 2 * (∫ x, min (f n x) (g x) ∂μ) := by
    calc
      _ = ∫ x, f n x + g x - 2 * min (f n x) (g x) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        rcases le_total (f n x) (g x) with h | h
        · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
          ring
        · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
          ring
      _ = _ := by
        rw [integral_sub (f := fun x ↦ f n x + g x)
          ((hf n).add hg) ((h_min_int n).const_mul 2),
          integral_add (hf n) hg, integral_const_mul]
  refine ⟨fun n ↦ ((hf n).sub hg).abs, ?_⟩
  simp_rw [h_ident]
  have h_add := h_mass.add (tendsto_const_nhds (x := ∫ x, g x ∂μ))
  have h_two := (tendsto_const_nhds (x := (2 : ℝ))).mul h_min_limit
  have h_zero : (∫ x, g x ∂μ) + (∫ x, g x ∂μ) - 2 * (∫ x, g x ∂μ) = 0 := by ring
  have h := h_add.sub h_two
  rw [h_zero] at h
  exact h

end PathLaws
