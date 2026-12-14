/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Value
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites

/-! Cylinder crossings and the interior tightness test. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The cylinder `{v : κL ≤ v₁ ≤ κL + mL, |Y(v)| ≤ D W_s}`, `s = mL`, `Y = lineOffset t h`,
`D ∈ (0, ∞]` (pl:4100–4101). -/
def cylinderRegion (μ : PtNorm 1) (t : ℝ) (L m : ℕ) (κ : ℤ) (h : ℝ) (D : EReal) :
    Set (Vertex 1) :=
  {v | κ * L ≤ v.1 ∧ v.1 ≤ (κ + m) * L ∧
    ((|lineOffset t h v| : ℝ) : EReal) ≤ D * ((scaleW μ (m * L) t : ℝ) : EReal)}

/-- The cylinder problem (pl:4100–4101): layered crossings of `[κ, κ + m)` inside the cylinder,
priced by `φ` on the pair of end heights. -/
noncomputable def cylinderValue (μ : PtNorm 1) (t : ℝ) (L m : ℕ) (κ : ℤ) (h : ℝ) (D : EReal)
    (φ : ℤ → ℤ → EReal) (ω : Config 1) : EReal :=
  ⨅ (y₀ : ℤ) (y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite L κ y₀) (cutSite L (κ + m) y₁))
    (_ : IsLayeredWalk L κ (κ + m) π ∧ ∀ v ∈ π.support, v ∈ cylinderRegion μ t L m κ h D),
    φ y₀ y₁ + ((reducedCost μ t (deriv (slopeCost μ) t) ω π : ℝ) : EReal)

/-- The tested walks of Lemma o:cylinder (pl:4101–4103): crossings inside the cylinder with a finite
price on their end pair, within `v Q_s` of the minimum, with `|Y| ≤ min(H, D − H⁻¹) W_s` throughout
and `A(π) ≤ H Q_s` (AUD-P3 P17: a walk without an available finite price is never tested). -/
def IsCylinderTestWalk (μ : PtNorm 1) (t : ℝ) (L m : ℕ) (κ : ℤ) (h : ℝ) (D : EReal)
    (φ : ℤ → ℤ → EReal) (H v : ℝ) (ω : Config 1) {y₀ y₁ : ℤ}
    (π : (latticeGraph 1).Walk (cutSite L κ y₀) (cutSite L (κ + m) y₁)) : Prop :=
  IsLayeredWalk L κ (κ + m) π ∧ (∀ w ∈ π.support, w ∈ cylinderRegion μ t L m κ h D) ∧
  φ y₀ y₁ ≠ ⊤ ∧ φ y₀ y₁ ≠ ⊥ ∧
  φ y₀ y₁ + ((reducedCost μ t (deriv (slopeCost μ) t) ω π : ℝ) : EReal) ≤
    cylinderValue μ t L m κ h D φ ω + ((v * scaleR μ (m * L) t : ℝ) : EReal) ∧
  (∀ w ∈ π.support, |lineOffset t h w| ≤ H * scaleW μ (m * L) t ∧
    ((|lineOffset t h w| : ℝ) : EReal) ≤ (D - ((H⁻¹ : ℝ) : EReal)) * ((scaleW μ (m * L) t : ℝ) :
    EReal)) ∧
  reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ H * scaleR μ (m * L) t

/-- The two conclusions of Lemma o:cylinder on `[s/H, s − s/H]` (pl:4106–4110). -/
def CylinderTight (μ : PtNorm 1) (t : ℝ) (L m : ℕ) (κ : ℤ) (h : ℝ) (D : EReal)
    (φ : ℤ → ℤ → EReal) (H v : ℝ) (ω : Config 1) : Prop :=
  ∀ (y₀ y₁ y₀' y₁' : ℤ) (π : (latticeGraph 1).Walk (cutSite L κ y₀) (cutSite L (κ + m) y₁))
    (π' : (latticeGraph 1).Walk (cutSite L κ y₀') (cutSite L (κ + m) y₁')),
    IsCylinderTestWalk μ t L m κ h D φ H v ω π → IsCylinderTestWalk μ t L m κ h D φ H v ω π' →
    (∀ k : ℤ, ((κ * L : ℤ) : ℝ) + (m * L : ℝ) / H ≤ ((k * L : ℤ) : ℝ) →
        ((k * L : ℤ) : ℝ) ≤ ((κ * L : ℤ) : ℝ) + (m * L : ℝ) - (m * L : ℝ) / H →
        |((walkCutHeight L k π - walkCutHeight L k π' : ℤ) : ℝ)| ≤ scaleW μ (m * L) t / H) ∧
    ∀ κ₀ κ₁ : ℤ, ((κ * L : ℤ) : ℝ) + (m * L : ℝ) / H ≤ ((κ₀ * L : ℤ) : ℝ) →
      ((κ₁ * L : ℤ) : ℝ) ≤ ((κ * L : ℤ) : ℝ) + (m * L : ℝ) - (m * L : ℝ) / H →
      (m * L : ℝ) / H ≤ (((κ₁ - κ₀) * L : ℤ) : ℝ) →
      ∃ e ∈ walkEdgeSet π, e ∈ walkEdgeSet π' ∧ κ₀ ≤ layerOf L e ∧ layerOf L e < κ₁

end FPPCurvature
