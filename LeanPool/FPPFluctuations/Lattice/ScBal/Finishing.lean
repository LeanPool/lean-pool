/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import LeanPool.FPPFluctuations.Lattice.ScBal
import LeanPool.FPPFluctuations.Lattice.ScBalLimit

/-! Unconditional exports for SC-BAL. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem sc_penalized_limit_convex_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (hX₀ : 1 ≤ X₀) (c : ℕ → ScStripFrame) (A x : ℕ → ℝ)
    (ht : ∀ j, |(c j).t| ≤ 2) (hA : ∀ j, 1 ≤ A j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hreg : ∀ j, ScRecordTail P μ ρ (c j).n (A j))
    (hQ : ∀ j, (c j).Q = envelopeB μ ρ (A j * x j) (c j).n (c j).t)
    (hn : Tendsto (fun j => (c j).n) atTop atTop)
    (hw : Tendsto (fun j => (c j).width μ / (c j).n) atTop (𝓝 0))
    (N : ℕ → ℕ) (h : ℝ) (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / (c j).n) atTop (𝓝 h))
    (hwQ : Tendsto (fun j => (c j).width μ / (c j).Q ^ 2) atTop (𝓝 0))
    (d : ℝ) (hd : Tendsto (fun j => (c j).Q / (c j).width μ) atTop (𝓝 d))
    (mode : ScPenaltyChoice) (lam : ℝ) (hlam : 0 < lam) (hlam₁ : lam ≤ 1)
    (hmode : match mode with
      | .symm M => 1 ≤ M ∧ d = 0
      | .asymm δ => 0 < δ ∧ 4 * δ < d)
    (U : ℕ → Config 1 → C(EuclideanSpace ℝ (Fin 2), ℝ)) (hU : ∀ j, Measurable (U j))
    (hrepr : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z : EuclideanSpace ℝ (Fin 2),
      (c j).penalized μ 0 (N j) ((c j).penalty μ mode lam) ω z = (U j ω z : EReal))
    (Λ : ProbabilityMeasure C(EuclideanSpace ℝ (Fin 2), ℝ))
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure
      (Config 1)) (U j))
      atTop (𝓝 Λ)) :
    ∃ H : ℝ → ℝ, Continuous H ∧ ConvexOn ℝ univ H ∧
      ∀ᵐ (f : C(EuclideanSpace ℝ (Fin 2), ℝ)) ∂(Λ : Measure C(EuclideanSpace ℝ (Fin 2), ℝ)),
        ∀ z : EuclideanSpace ℝ (Fin 2), f z = H (z 1 - z 0) := by
  exact sc_penalized_limit_convex_of_atom_lt_half_of_inputs
    @sc_penalized_limit_derivative_balance_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ' X₀ hX₀ c
    A x ht hA hx hreg hQ hn hw N h hh hN hwQ d hd mode lam hlam hlam₁ hmode U hU hrepr Λ hlim

end FPPLattice
