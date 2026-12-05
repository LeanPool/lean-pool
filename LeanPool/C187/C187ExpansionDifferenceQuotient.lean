/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187GroundBranchTaylor
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Difference quotients of a real-parameter quadratic expansion. -/

@[expose] public section

open Asymptotics Filter
open scoped Topology

namespace C187

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A quadratic expansion identifies the function's value at zero. -/
theorem HasQuadraticExpansion.at_zero {φ : ℝ → X} {u d : X}
    (h : HasQuadraticExpansion φ u d) : φ 0 = u := by
  unfold HasQuadraticExpansion at h
  rcases h.exists_pos with ⟨C, _, hC⟩
  have hz : ‖φ 0 - u‖ ≤ 0 := by simpa using hC.bound.self_of_nhds
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

/-- The quadratic remainder makes the error in the punctured difference
quotient at most linear in the size of the real parameter. -/
theorem HasQuadraticExpansion.tendsto_difference_quotient {u : ℝ → X} {u₀ u₁ : X}
    (hu : HasQuadraticExpansion u u₀ u₁) :
    Tendsto (fun g : ℝ => g⁻¹ • (u g - u₀)) (𝓝[≠] 0) (𝓝 u₁) := by
  let R (g : ℝ) := u g - u₀ - g • u₁
  have hR : R =O[𝓝 (0 : ℝ)] (fun g => g ^ 2) := hu
  obtain ⟨C, hC⟩ := hR.bound
  have hC' : ∀ᶠ g : ℝ in 𝓝[≠] 0, ‖R g‖ ≤ C * ‖g ^ 2‖ :=
    nhdsWithin_le_nhds hC
  have hne : ∀ᶠ g : ℝ in 𝓝[≠] 0, g ≠ 0 := by
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
      (show ∀ᶠ g : ℝ in 𝓝[≠] 0, g ∈ ({0}ᶜ : Set ℝ) from self_mem_nhdsWithin)
  have hQuot : (fun g : ℝ => g⁻¹ • (u g - u₀) - u₁) =O[𝓝[≠] 0] (fun g => g) := by
    apply IsBigO.of_bound C
    filter_upwards [hC', hne] with g hg hgz
    have heq : g⁻¹ • (u g - u₀) - u₁ = g⁻¹ • R g := by
      simp only [R, smul_sub, inv_smul_smul₀ hgz]
    calc
      _ = ‖g‖⁻¹ * ‖R g‖ := by rw [heq, norm_smul, norm_inv]
      _ ≤ ‖g‖⁻¹ * (C * ‖g ^ 2‖) :=
        mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr (norm_nonneg _))
      _ = C * ((‖g‖⁻¹ * ‖g‖) * ‖g‖) := by rw [norm_pow, pow_two]; ring
      _ = C * ‖g‖ := by rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgz), one_mul]
  have hId : Tendsto (fun g : ℝ => g) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hLim := hQuot.trans_tendsto hId
  simpa only [sub_add_cancel, zero_add] using
    hLim.add (tendsto_const_nhds (x := u₁))

/-- The positive sequence of reciprocal successor integers gives the same coefficient. -/
theorem HasQuadraticExpansion.tendsto_difference_quotient_one_div_nat
    {u : ℝ → X} {u₀ u₁ : X} (hu : HasQuadraticExpansion u u₀ u₁) :
    Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1))⁻¹ • (u (1 / ((n : ℝ) + 1)) - u₀))
      atTop (𝓝 u₁) := by
  have hParam : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    refine Eventually.of_forall fun n => ?_
    change (1 : ℝ) / ((n : ℝ) + 1) ≠ 0
    positivity
  exact hu.tendsto_difference_quotient.comp hParam

end C187
