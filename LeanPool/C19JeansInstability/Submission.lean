/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19JeansInstability
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open LeanDirac Complex C19Core.CoarseGraining C19Jeans Filter Set
open scoped Topology

/-- The two live density responses on one occupied orbit. -/
public theorem problem_native_jeans_pair :
    (∀ n, LeanGauge.advance timeStep (c19Bond (periodicC19Geometry 12))
      (history 289 n) (history 289 (n+1)) = history 289 (n+2)) ∧
    (∃ (growth : ℝ) (u : ℕ → Components ℝ), 1 < growth ∧
      DensityWitness 2 u ∧ RegulatorWitness 2 u ∧ ∀ n, (u n).matterRadial = growth^n) ∧
    (∃ (z : ℂ) (u : ℕ → Components ℝ), normSq z = 1 ∧ z.re < 1 ∧
      DensityWitness 3 u ∧ RegulatorWitness 3 u ∧
      ∀ n, (u n).matterRadial = (z^n).re ∧ |(u n).matterRadial| ≤ 1) :=
  C19Jeans.native_jeans_pair

/-- The unique positive cutoff for a real growing branch. -/
public theorem problem_unstable_below_unique_cutoff :
    ∀ {b : ℝ}, Background b → C19Core.CoarseGraining.wellSlope b < 1 →
    ∃ kJ : ℝ, 0 < kJ ∧ cutoffPolynomial b kJ = 0 ∧
      ∀ k : ℝ, 0 < k → ((∃ d : ℝ, 0 < d ∧ determinant b k d = 0) ↔ k < kJ) :=
  C19Jeans.unstable_below_unique_cutoff

/-- Exact centered roots approach the resolved cold dispersion. -/
public theorem problem_resolved_occupied_roots_close :
    ∀ {ξ ε : ℝ}, ξ ≠ 0 → 0 < ε →
    ∀ᶠ s in 𝓝[>] (0:ℝ), Background (coldDensity s) ∧
      ∃ d ∈ Ioo (jeansParameter ξ-ε) (jeansParameter ξ+ε),
        determinant (coldDensity s) (axisStencilRate (resolvedPitch s ξ)/2)
          (coldAmplitude s^2*d) = 0 :=
  C19Jeans.resolved_occupied_roots_close

/-- The limiting rate in the standard cold-wave form. -/
public theorem problem_standard_wave_form :
    ∀ ξ : ℝ, -jeansParameter ξ = (48/361)*ξ^4-4/3 :=
  C19Jeans.standard_wave_form
