/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxCone

/-!
# Helpers for `extraction_coarse`: the choice of the fine radius and of the cone family

* `exists_varrho`: the fine radius `ϱ` with the five numerical conditions of the statement.
* `exists_family`: the compact family of cone matrices, containing `Emat s θ` for every road
geometry of slope
  `s = 8000 / q_s` and every `θ ∈ [0, 1/2]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux

theorem exists_varrho (q : ℝ) (hq : 0 < q) :
    ∃ ϱ : ℝ, 0 < ϱ ∧ 12 * ϱ < 104 ∧ ϱ < 1 / (100 * q) ∧ 2 * (1 + 8000 / q) * ϱ < (8000 / q) / 500 ∧
      2 * ((8000 / q) / 1000) + 4 * (1 - (8000 / q) ^ 2) * ϱ < (8000 / q) / 20 := by
  have hs : 0 < 8000 / q := by positivity
  have h1 : ∀ᶠ ϱ : ℝ in 𝓝 0, 12 * ϱ < 104 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by norm_num)
  have h2 : ∀ᶠ ϱ : ℝ in 𝓝 0, ϱ < 1 / (100 * q) :=
    ContinuousAt.eventually_lt continuousAt_id continuousAt_const (by
      change (0 : ℝ) < 1 / (100 * q)
      positivity)
  have h3 : ∀ᶠ ϱ : ℝ in 𝓝 0, 2 * (1 + 8000 / q) * ϱ < (8000 / q) / 500 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by
      simp only [mul_zero]
      positivity)
  have h4 : ∀ᶠ ϱ : ℝ in 𝓝 0, 2 * ((8000 / q) / 1000) + 4 * (1 - (8000 / q) ^ 2) * ϱ < (8000 / q) /
    20 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp; linarith)
  have h5 : ∀ᶠ ϱ : ℝ in 𝓝[>] 0, 0 < ϱ := self_mem_nhdsWithin
  have := (eventually_nhdsWithin_of_eventually_nhds (h1.and (h2.and (h3.and h4)))).and h5
  obtain ⟨ϱ, ⟨a1, a2, a3, a4⟩, a5⟩ := this.exists
  exact ⟨ϱ, a5, a1, a2, a3, a4⟩

theorem exists_family {μ : PlaneNorm} {f : FlatFace μ} (q_s : ℕ) (_hq : q_s % 8000 = 1) :
    ∃ 𝓔 : Set (Matrix (Fin 2) (Fin 2) ℝ), IsCompact 𝓔 ∧ (∀ E ∈ 𝓔, E.det ≠ 0) ∧
      ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 / 2 →
        Emat (g.s : ℝ) θ ∈ 𝓔 := by
  by_cases h : (8000 / (q_s : ℝ)) ^ 2 = 1
  · refine ⟨∅, isCompact_empty, by simp, fun g hg => ?_⟩
    exfalso
    have hq0 : (0 : ℝ) ≤ 8000 / (q_s : ℝ) := by positivity
    have : (8000 / (q_s : ℝ)) = 1 := by nlinarith
    have h4 := (Rat.cast_lt (K := ℝ)).2 g.s_lt
    rw [hg, this] at h4
    norm_num at h4
  · refine ⟨Efam (8000 / (q_s : ℝ)), isCompact_Efam _, det_ne_zero_of_mem_Efam h, fun g hg θ h0 h1
    => ?_⟩
    rw [hg]
    exact Emat_mem_Efam h0 h1

end AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux
