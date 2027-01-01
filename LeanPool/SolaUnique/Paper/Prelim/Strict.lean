/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.Strict.LowerSemicontinuity
public import LeanPool.SolaUnique.Paper.Prelim.Strict.PositiveTightness
public import LeanPool.SolaUnique.Paper.Prelim.Strict.SignLimits
public import LeanPool.SolaUnique.Paper.Prelim.Strict.CompactUpperBound

/-! # Prelim: Strict -/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported BoundedContinuousFunction

namespace PLaplace.Paper

/-- `lem:strict`: lower semicontinuity of total
variation, narrow convergence and uniform tightness for positive measures with convergent
masses, narrow convergence of the Jordan parts under strict convergence, and the limsup
bound for compact sets under positive vague convergence. -/
theorem lem_strict {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) :
    -- (i) Lower semicontinuity of the total variation.
    (∀ (μs : ℕ → SignedMeasure ↥(P.carrier Ω)) (μ : SignedMeasure ↥(P.carrier Ω)),
      (match P, μs, μ with
        | .dirichlet, μs, μ => ∀ φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ),
            Tendsto (fun j => ∫ᵛ x, φ x ∂<•(μs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ))
        | .neumann, μs, μ => ∀ φ : C(↥(Problem.neumann.carrier Ω), ℝ),
            Tendsto (fun j => ∫ᵛ x, φ x ∂<•(μs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ))) →
      μ.totalVariation Set.univ ≤ atTop.liminf (fun j => (μs j).totalVariation Set.univ)) ∧
    -- (ii) Narrow convergence and uniform tightness on Ω.
    (∀ (μs : ℕ → FiniteMeasure Ω) (μ : FiniteMeasure Ω),
      (∀ φ : C_c(Ω, ℝ),
        Tendsto (fun j => ∫ x, φ x ∂(μs j : Measure Ω)) atTop
          (𝓝 (∫ x, φ x ∂(μ : Measure Ω)))) →
      Tendsto (fun j => (μs j : Measure Ω) Set.univ) atTop
        (𝓝 ((μ : Measure Ω) Set.univ)) →
      (∀ φ : Ω →ᵇ ℝ,
        Tendsto (fun j => ∫ x, φ x ∂(μs j : Measure Ω)) atTop
          (𝓝 (∫ x, φ x ∂(μ : Measure Ω)))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set Ω, IsCompact K ∧
        (⨆ j, (μs j : Measure Ω) Kᶜ) ≤ ENNReal.ofReal ε)) ∧
    -- (iii) Narrow convergence of the two Jordan parts.
    (∀ (μs : ℕ → SignedMeasure ↥(P.carrier Ω)) (μ : SignedMeasure ↥(P.carrier Ω)),
      IsStrictlyConvergent P Ω hΩb μs μ →
      (∀ φ : ↥(P.carrier Ω) →ᵇ ℝ,
        Tendsto (fun j => ∫ x, φ x ∂(μs j).toJordanDecomposition.posPart) atTop
          (𝓝 (∫ x, φ x ∂μ.toJordanDecomposition.posPart))) ∧
      (∀ φ : ↥(P.carrier Ω) →ᵇ ℝ,
        Tendsto (fun j => ∫ x, φ x ∂(μs j).toJordanDecomposition.negPart) atTop
          (𝓝 (∫ x, φ x ∂μ.toJordanDecomposition.negPart)))) ∧
    -- (iv) The upper bound on the mass of a compact set.
    (∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (μs : ℕ → FiniteMeasure Q) (μ : FiniteMeasure Q),
      (∀ φ : C_c(Q, ℝ),
        Tendsto (fun j => ∫ x, φ x ∂(μs j : Measure Q)) atTop
          (𝓝 (∫ x, φ x ∂(μ : Measure Q)))) →
      ∀ K : Set Q, IsCompact K →
        atTop.limsup (fun j => (μs j : Measure Q) K) ≤ (μ : Measure Q) K) := by
  refine ⟨lem_strict.lower_semicontinuity P Ω hΩb, ?_, lem_strict.sign_limits P Ω hΩb, ?_⟩
  · intro μs μ hconv hmass
    obtain ⟨hnarrow, htight⟩ := lem_strict.positive_tightness Ω μs μ hconv hmass
    refine ⟨hnarrow, fun ε hε => ?_⟩
    obtain ⟨K, hK, hbound⟩ := htight ε hε
    exact ⟨K, hK, iSup_le hbound⟩
  · intro Q μs μ hconv K hK
    exact lem_strict.compact_upper_bound Q (fun j => (μs j : Measure Q)) (μ : Measure Q)
      hconv K hK

end PLaplace.Paper

end
