/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.WeightedSummandCorrelation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Extracting one summand from a uniformly approximated average -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3
open scoped NNReal BigOperators
namespace Chowla.Vertical

variable {Ω J : Type*} [Fintype J] {S : Finset Ω} {δ M : ℝ}

theorem one_norm (S : Finset Ω) (g : Ω → ℂ) :
    ‖finiteCorrelation S (fun _ => 1) g‖ = ‖𝔼 t ∈ S, g t‖ := by
  have h : (𝔼 t ∈ S, star (g t)) = star (𝔼 t ∈ S, g t) := by
    simp [Finset.expect, star_sum]
  simp only [finiteCorrelation, one_mul, h, norm_star]

theorem biased_summand (hS : S.Nonempty) (f : Ω → ℂ) (v : J → Ω → ℂ)
    (hδ : 0 < δ) (hM : 0 < M) (hcard : (Fintype.card J : ℝ) ≤ M)
    (herr : ∀ t ∈ S, ‖(∑ j, v j t) - f t‖ ≤ δ / 2)
    (hbias : δ ≤ ‖𝔼 t ∈ S, f t‖) :
    ∃ j, δ / (2 * M) ≤ ‖𝔼 t ∈ S, v j t‖ := by
  have h := exists_correlating_summand hS (fun _ => 1) f v hδ hM hcard
    (fun _ _ => by simp) herr
  simpa only [one_norm] using h (by rwa [one_norm])

end Chowla.Vertical
