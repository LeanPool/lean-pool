/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Outside
import LeanPool.FPPFluctuations.Curvature.Approach.Renew.Renewal
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08

/-! Unconditional exports for CK-RENEW. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

/-- Lemma o:renew (pl:4173–4175), deterministic in the old field `ω` and the replacement `ξ` of the
cylinder: at a regular radius of an encounter, on a replacement with (i)–(ii), both infima move by
  at
most `C₁ Q_r`, `E_z(C₀)` (at length `Tr`) holds for every `C₀ ≥ C₀*`, an old walk of slack `b` is
restored to slack at most `b + C₂ Q_r` keeping its prefix to the first visit to `𝒞_z` (or its suffix
from the last visit); `C₁, C₂, C₀*` do not depend on `σ`. -/
theorem renew_of_regularRadius (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (lam₁ lam₂ υ A₀ : ℝ) (hlam₁ : 0 < lam₁)
    (hlam₁₂ : lam₁ < lam₂) (hlam₂ : lam₂ < 1 / 20) (hυ : 0 < υ) (hυ' : υ < lam₁ / 2)
    (hA₀ : 1 ≤ A₀) (T₀ : ℕ) (hT₀ : 4 ≤ T₀) (D₀ α Creg D CD : ℝ) (hD₀ : 1 ≤ D₀) (hα : 0 < α)
    (hCreg : 0 < Creg) (hD : 10 * ((T₀ : ℝ) + 2) < D) (hDC : 10 * Creg < D) (hCD : 0 < CD) :
    ∃ C₁ C₂ C₀s : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 10 ≤ C₀s ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ (f g : Fin 2 → ℤ → EReal) (j : ℕ),
      ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₂) ≤ ((2 ^ j * k ^ 19 : ℕ) : ℝ) →
      ((2 ^ j * k ^ 19 : ℕ) : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁) →
      ∀ (i h : ℤ) (ω ξ : Config 1),
      2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i - i₀) * (k ^ 19 : ℕ) : ℤ) : ℝ) →
      2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i₁ - i) * (k ^ 19 : ℕ) : ℤ) : ℝ) →
      (∀ J, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      IsEncounter μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) i h ω →
      IsRegularRadius F μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ α Creg D CD (2 ^ j) i h ω →
      CylinderConnections μ t (k ^ 19) (2 ^ j) (T₀ + 2) D Creg CD (gridCut (2 ^ j) i)
        (gridHeight μ t (k ^ 19) (2 ^ j) i h)
        (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
          (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω ξ) →
      CylinderLowerBounds μ t (k ^ 19) (2 ^ j) (T₀ + 2) D Creg CD (gridCut (2 ^ j) i)
        (gridHeight μ t (k ^ 19) (2 ^ j) i h)
        (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
          (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω ξ) →
      (∀ J, |(layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
          (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
            (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω ξ)).toReal -
          (layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω).toReal| ≤
          C₁ * scaleR μ (2 ^ j * k ^ 19 : ℕ) t ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
          (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
            (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω ξ) ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
          (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
            (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω ξ) ≠ ⊥) ∧
      (∀ C₀ : ℝ, C₀s ≤ C₀ →
        refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
            (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω ξ ∈
          approachEvent μ t (k ^ 19) i₀ i₁ f g ((T₀ + 2) * 2 ^ j) C₀ (gridCut (2 ^ j) i)
            (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ∧
      (∀ (J : Fin 2) (a b : ℤ) (v : Vertex 1)
        (p : (latticeGraph 1).Walk (cutSite (k ^ 19) i₀ a) v)
        (q : (latticeGraph 1).Walk v (cutSite (k ^ 19) i₁ b)),
        IsLayeredWalk (k ^ 19) i₀ i₁ (p.append q) →
        v ∈ resampleCylinder μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
          (gridHeight μ t (k ^ 19) (2 ^ j) i h) →
        ((∀ w ∈ p.support, w ∈ resampleCylinder μ t (k ^ 19) (2 ^ j) (T₀ + 2) D
            (gridCut (2 ^ j) i) (gridHeight μ t (k ^ 19) (2 ^ j) i h) → w = v) →
          ∃ (b' : ℤ) (q' : (latticeGraph 1).Walk v (cutSite (k ^ 19) i₁ b')),
            IsLayeredWalk (k ^ 19) i₀ i₁ (p.append q') ∧
            pricedCost μ t (k ^ 19) i₀ i₁ (f J) (g J)
                (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
                  (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω ξ) (p.append q') ≤
              layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
                (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
                  (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω ξ) +
              (pricedCost μ t (k ^ 19) i₀ i₁ (f J) (g J) ω (p.append q) -
                layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω) +
              ((C₂ * scaleR μ (2 ^ j * k ^ 19 : ℕ) t : ℝ) : EReal)) ∧
        ((∀ w ∈ q.support, w ∈ resampleCylinder μ t (k ^ 19) (2 ^ j) (T₀ + 2) D
            (gridCut (2 ^ j) i) (gridHeight μ t (k ^ 19) (2 ^ j) i h) → w = v) →
          ∃ (a' : ℤ) (p' : (latticeGraph 1).Walk (cutSite (k ^ 19) i₀ a') v),
            IsLayeredWalk (k ^ 19) i₀ i₁ (p'.append q) ∧
            pricedCost μ t (k ^ 19) i₀ i₁ (f J) (g J)
                (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
                  (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω ξ) (p'.append q) ≤
              layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J)
                (refill (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
                  (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω ξ) +
              (pricedCost μ t (k ^ 19) i₀ i₁ (f J) (g J) ω (p.append q) -
                layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω) +
              ((C₂ * scaleR μ (2 ^ j * k ^ 19 : ℕ) t : ℝ) : EReal))) := by
  exact @renew_of_regularRadius_of_inputs
    @scaleR_growth
    F _ hU P _ hP μ hμ lam₁ lam₂ υ A₀ hlam₁ hlam₁₂ hlam₂ hυ hυ' hA₀ T₀ hT₀ D₀ α Creg D CD hD₀ hα
    hCreg hD hDC hCD

/-- (o:out) (pl:4184–4192): for every family of tests `G` reading only the weights of their boxes
with
probability at least `9/10` (large `n, ρ`), at a regular radius of an encounter
`E[1_{E_z(C₀) ∩ G_z} | ℋ_z] ≥ 1/2` for every `C₀ ≥ C₀*` (boxes at length `Tr`, `T = T₀ + 2`). -/
theorem condOutside_approach_ge_half_of_regularRadius (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (lam₁ lam₂ υ A₀ : ℝ) (hlam₁ : 0 < lam₁)
    (hlam₁₂ : lam₁ < lam₂) (hlam₂ : lam₂ < 1 / 20) (hυ : 0 < υ) (hυ' : υ < lam₁ / 2)
    (hA₀ : 1 ≤ A₀) (T₀ : ℕ) (hT₀ : 4 ≤ T₀) (D₀ α Creg D CD : ℝ) (hD₀ : 1 ≤ D₀) (hα : 0 < α)
    (hCreg : 0 < Creg) (hD : 10 * ((T₀ : ℝ) + 2) < D) (hDC : 10 * Creg < D) (hCD : 0 < CD) :
    ∃ C₀s : ℝ, 10 ≤ C₀s ∧ ∀ C₀ : ℝ, C₀s ≤ C₀ →
    ∀ G : ℕ → ℝ → ℕ → ℤ → ℤ → Set (Config 1),
    (∀ k t ρ κ y, MeasurableSet (G k t ρ κ y) ∧
      IsDeterminedOutside (approachBoxEdges μ t (k ^ 19) ρ κ y)ᶜ (G k t ρ κ y)) →
    (∃ k₁ ρ₁ : ℕ, ∀ k : ℕ, k₁ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₁ ≤ ρ → ∀ κ y : ℤ,
      ENNReal.ofReal (9 / 10) ≤ P (G k t ρ κ y)) →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ i₀ i₁ : ℤ, i₀ < i₁ →
      ((((i₁ - i₀) * (k ^ 19 : ℕ) : ℤ)) : ℝ) ≤ 3 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ (f g : Fin 2 → ℤ → EReal) (j : ℕ),
      ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₂) ≤ ((2 ^ j * k ^ 19 : ℕ) : ℝ) →
      ((2 ^ j * k ^ 19 : ℕ) : ℝ) ≤ ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁) →
      ∀ (i h : ℤ) (ω : Config 1),
      2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i - i₀) * (k ^ 19 : ℕ) : ℤ) : ℝ) →
      2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ) ≤ (((i₁ - i) * (k ^ 19 : ℕ) : ℤ) : ℝ) →
      (∀ J, layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊤ ∧
        layeredValue μ t (k ^ 19) i₀ i₁ (f J) (g J) ω ≠ ⊥) →
      IsEncounter μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) i h ω →
      IsRegularRadius F μ t (k ^ 19) i₀ i₁ f g (Real.log ((k ^ 20 : ℕ) : ℝ) ^ A₀)
        (2 * ((k ^ 20 : ℕ) : ℝ) ^ (1 - lam₁ + υ)) T₀ D₀ α Creg D CD (2 ^ j) i h ω →
      (1 / 2 : ℝ≥0∞) ≤ condOutside (fun _ : Edge 1 => F)
        (resampleCylinderEdges μ t (k ^ 19) (2 ^ j) (T₀ + 2) D (gridCut (2 ^ j) i)
          (gridHeight μ t (k ^ 19) (2 ^ j) i h))
        (approachEvent μ t (k ^ 19) i₀ i₁ f g ((T₀ + 2) * 2 ^ j) C₀ (gridCut (2 ^ j) i)
            (gridHeight μ t (k ^ 19) (2 ^ j) i h) ∩
          G k t ((T₀ + 2) * 2 ^ j) (gridCut (2 ^ j) i) (gridHeight μ t (k ^ 19) (2 ^ j) i h)) ω :=
          by
  exact @condOutside_approach_ge_half_of_regularRadius_of_inputs
    @scaleR_growth
    F _ hU P _ hP μ hμ lam₁ lam₂ υ A₀ hlam₁ hlam₁₂ hlam₂ hυ hυ' hA₀ T₀ hT₀ D₀ α Creg D CD hD₀ hα
    hCreg hD hDC hCD

end FPPCurvature
