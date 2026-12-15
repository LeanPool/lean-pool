/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Estimates

/-! Common thresholds for the restoration's tests. -/

public section

namespace FPPCurvature

/-- Two tests with the same threshold order hold together below the smaller thresholds. -/
theorem restore_shared_test_thresholds {P Q : ℝ → ℝ → ℝ → Prop}
    (hP : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → P ε Cε lam)
    (hQ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → Q ε Cε lam) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε →
      ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → P ε Cε lam ∧ Q ε Cε lam := by
  obtain ⟨εP, hεP, hP⟩ := hP
  obtain ⟨εQ, hεQ, hQ⟩ := hQ
  refine ⟨min εP εQ, lt_min hεP hεQ, ?_⟩
  intro ε hε hε' Cε hCε
  obtain ⟨hεP', hεQ'⟩ := lt_min_iff.mp hε'
  obtain ⟨lP, hlP, hP⟩ := hP ε hε hεP' Cε hCε
  obtain ⟨lQ, hlQ, hQ⟩ := hQ ε hε hεQ' Cε hCε
  refine ⟨min lP lQ, lt_min hlP hlQ, ?_⟩
  intro lam hlam hlam'
  obtain ⟨hlP', hlQ'⟩ := le_min_iff.mp hlam'
  exact ⟨hP lam hlam hlP', hQ lam hlam hlQ'⟩

/-- Fix the small scales for the exterior and core errors before choosing a marked radius. -/
theorem restore_choose_error_thresholds {Co βo M hbar : ℝ}
    (hCo : 0 < Co) (_hβo : 0 < βo) (hM : 0 < M) (hhbar : 0 < hbar) :
    ∃ η ηo : ℝ, 0 < η ∧ η ≤ 1 / 128 ∧ M * (3 * η) ^ (1 / 20 : ℝ) ≤ 1 / 2 ∧
      0 < ηo ∧ ηo = (1 / Co) ^ (1 / βo) / 3 ∧ 0 < min hbar (min η ηo) := by
  obtain ⟨η, hη, hη', hηpow⟩ := sep_small_power hM (by norm_num : (0 : ℝ) < 1 / 2)
  have hηo : 0 < (1 / Co) ^ (1 / βo) / 3 := by positivity
  exact ⟨η, _, hη, hη', hηpow, hηo, rfl, lt_min hhbar (lt_min hη hηo)⟩

end FPPCurvature
