/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Helpers for `coneConstants`

Two generic facts about a `2 × 2` real matrix `A` acting on `Fin 2 → ℝ` with the sup norm:

* `abs_mulVec_le`: each coordinate of `A v` is bounded by the sum of the absolute values of the
  corresponding row of `A` times `‖v‖`;
* `exists_kappa`: if `C` is a closed cone on which both coordinates of `A v` are positive at every
  nonzero `v`, then both coordinates are bounded below by `κ ‖v‖` on `C` for a single `κ > 0`
  (compactness of the unit sphere of `C` and homogeneity).
-/

@[expose] public section

open Matrix

namespace AhlbergHoffman.Strict.Improvement.ConeConstantsAux

/-- Each coordinate of `A v` is at most the sum of the absolute entries of the row times `‖v‖`. -/
theorem abs_mulVec_le (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (r : Fin 2) :
    |(A *ᵥ v) r| ≤ (|A r 0| + |A r 1|) * ‖v‖ := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h0 : |v 0| ≤ ‖v‖ := by simpa using norm_le_pi_norm v 0
  have h1 : |v 1| ≤ ‖v‖ := by simpa using norm_le_pi_norm v 1
  calc |A r 0 * v 0 + A r 1 * v 1| ≤ |A r 0 * v 0| + |A r 1 * v 1| := abs_add_le _ _
    _ = |A r 0| * |v 0| + |A r 1| * |v 1| := by rw [abs_mul, abs_mul]
    _ ≤ |A r 0| * ‖v‖ + |A r 1| * ‖v‖ := by gcongr
    _ = (|A r 0| + |A r 1|) * ‖v‖ := by ring

/-- A closed cone on which both coordinates of `A v` are positive at nonzero vectors has both
coordinates bounded below by `κ ‖v‖`, for one `κ > 0`. -/
theorem exists_kappa (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Set (Fin 2 → ℝ)) (hcl : IsClosed C)
    (hcone : ∀ v ∈ C, ∀ t : ℝ, 0 ≤ t → t • v ∈ C)
    (hint : ∀ v ∈ C, v ≠ 0 → 0 < (A *ᵥ v) 0 ∧ 0 < (A *ᵥ v) 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ v ∈ C, κ * ‖v‖ ≤ (A *ᵥ v) 0 ∧ κ * ‖v‖ ≤ (A *ᵥ v) 1 := by
  have hSc : IsCompact (C ∩ Metric.sphere (0 : Fin 2 → ℝ) 1) :=
    (isCompact_sphere (0 : Fin 2 → ℝ) 1).inter_left hcl
  -- the normalization of a nonzero vector of `C` lies on the unit sphere of `C`
  have hnorm : ∀ v ∈ C, v ≠ 0 → ‖v‖⁻¹ • v ∈ C ∩ Metric.sphere (0 : Fin 2 → ℝ) 1 := by
    intro v hv hv0
    exact ⟨hcone v hv _ (inv_nonneg.2 (norm_nonneg v)),
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hv0)⟩
  -- a lower bound on the unit sphere of `C` gives the bound on all of `C`
  have hscale : ∀ κ : ℝ, 0 < κ →
      (∀ u ∈ C ∩ Metric.sphere (0 : Fin 2 → ℝ) 1, κ ≤ (A *ᵥ u) 0 ∧ κ ≤ (A *ᵥ u) 1) →
      ∀ v ∈ C, κ * ‖v‖ ≤ (A *ᵥ v) 0 ∧ κ * ‖v‖ ≤ (A *ᵥ v) 1 := by
    intro κ hκ hlow v hv
    by_cases hv0 : v = 0
    · subst hv0
      simp
    · have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
      obtain ⟨h0, h1⟩ := hlow _ (hnorm v hv hv0)
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, le_inv_mul_iff₀ hpos] at h0 h1
      exact ⟨by linarith, by linarith⟩
  rcases (C ∩ Metric.sphere (0 : Fin 2 → ℝ) 1).eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, hscale 1 one_pos ?_⟩
    intro u hu
    exact absurd hu (by simp [hempty])
  · have hfc : Continuous fun v : Fin 2 → ℝ => min ((A *ᵥ v) 0) ((A *ᵥ v) 1) := by
      have h : Continuous fun v : Fin 2 → ℝ => A *ᵥ v :=
        continuous_const.matrix_mulVec continuous_id
      exact ((continuous_apply 0).comp h).min ((continuous_apply 1).comp h)
    obtain ⟨u₀, hu₀, hmin⟩ := hSc.exists_isMinOn hne hfc.continuousOn
    have hu₀ne : u₀ ≠ 0 := by
      intro h
      have := hu₀.2
      simp [h] at this
    obtain ⟨hp0, hp1⟩ := hint u₀ hu₀.1 hu₀ne
    refine ⟨min ((A *ᵥ u₀) 0) ((A *ᵥ u₀) 1), lt_min hp0 hp1, hscale _ (lt_min hp0 hp1) ?_⟩
    intro u hu
    have h := hmin hu
    exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩

end AhlbergHoffman.Strict.Improvement.ConeConstantsAux
