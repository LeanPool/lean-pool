/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTransfer
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
import LeanPool.FPPFluctuations.Lattice.PowTransfer.Transfer
import LeanPool.FPPFluctuations.Lattice.ScRegular.Finishing
import LeanPool.FPPFluctuations.Lattice.PowDirect.Finishing
import LeanPool.FPPFluctuations.Lattice.PowRare.ContactBound

/-! Unconditional exports for POW-TRANSFER-b. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

theorem pow_transfer_of_regularContact_of_predictableCopy
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ a : ℝ) (hκ : 0 < κ) (ha : (0 < a ∧ a < 1) ∨ a = 200)
    (hcontact : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ f : ℤ → ℝ),
        PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
        ∀ h : ℝ, 1 ≤ h →
          (powCompetition n I₁ I₂ g₁ g₂ f).contactMass P h ≤
            ENNReal.ofReal (C * Real.exp (C * h / (Real.log (2 + h)) ^ (a))))
    (hcopy : ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, 1 ≤ m → ∀ (I₁ I₂ : Finset ℤ), I₁.Nonempty → I₂.Nonempty →
      ∀ (g₁ g₂ : ℤ → ℝ), ∀ᵐ lag : ℝ ∂volume,
        ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
          (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
          Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
          (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε →
      ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ movementParameter : Option ℕ,
      (match movementParameter with | none => 0 < a ∧ a < 1 | some m => a = 200 ∧ m₀ ≤ m) →
      ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      let m := powMovement a movementParameter n
      ∀ (I₁ I₂ : Finset ℤ) (g₁ g₂ : ℤ → ℝ) (t p : ℝ) (ψ : ℤ → ℝ),
      (movementParameter = none → ∀ k ∈ I₁ ∪ I₂, |(k : ℝ)| ≤ n) →
      |t| ≤ 3 / 2 → |p - deriv (slopeCost μ) t| ≤ η →
      (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      let f := fun y : ℤ => -p * y + ψ y
      PowOrderedOffers μ κ I₁ I₂ g₁ g₂ f →
      ∃ (K₀ : ℕ) (A : ℝ) (G : Set (Config 1)), 2 ≤ K₀ ∧ 0 < A ∧ MeasurableSet G ∧
        (movementParameter.isSome = true → G = Set.univ) ∧
      ∃ L : ℝ × Config 1 → ℝ≥0∞,
        L = (fun z => powLossCharge μ n m K₀ A a I₁ I₂ g₁ g₂ f G z.1 z.2) ∧ Measurable L ∧
        (∫⁻ lag : ℝ, ∫⁻ ω, L (lag, ω) ∂P) ≤ ENNReal.ofReal ε ∧
        (∀ᵐ lag : ℝ ∂volume,
          ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
            (∀ᵐ ω ∂P, PowCopyTrace n m I₁ I₂ g₁ g₂ lag ω (copy ω)) ∧
            Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
            (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
            (∀ᵐ ω ∂P, ∀ ξ : Config 1,
              ∀ (move : Bool) (i y : ℤ) (γ : (latticeGraph 1).Walk (vtx 0 i) (vtx n y)),
                i ∈ (if move then I₁ else I₂) → IsStripWalk 0 n γ →
                (∀ x : Vertex 1, γ.support.count x ≤ 2) →
                (∀ x ∈ γ.support, if move then PowStrictFirst n I₁ I₂ g₁ g₂ lag ω x
                  else PowStrictSecond n I₁ I₂ g₁ g₂ lag ω x) →
                (((if move then g₁ i else g₂ i + lag) + (walkCost ω γ : ℝ) + f y : ℝ) : EReal) ≤
                  (powCompetition n I₁ I₂ g₁ g₂ f).U ω lag + 3 →
                (∑ j ∈ Finset.range γ.length, powEdgeExcess move m ω (powFill (copy ω) ω ξ)
                  (γ.getVert j) (γ.getVert (j + 1))) ≤ L (lag, ω))) := by
  exact pow_transfer_of_regularContact_of_predictableCopy_of_inputs
    @isC1HolderOnCircle_of_atom_lt_half @pow_exists_forwardAt_goodEvent
    @pow_rare_contact_of_contactBound F hexp hatom P hP μ hμ κ a hκ ha hcontact hcopy

end FPPLattice
