/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.IdentDistrib
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccessFieldIidAux

/-!
# The access field is iid on each translate

Source: Part V, Section 7 ("Inputs of different cells are independent. … Integer translations in
these coordinates
preserve the joint law and the row mesh, since `s = 8000σ` and `1 = q_sσ`."), Part V, Section 7.1
("Thus `Y_z` is a
function of the central inputs. On each translate of `S ℤ²` the variables are iid."). The access
fields `Y_z`
(`accessField`) are measurable functions of the world, and on one translate `Λ_c = {z : S ∣ z₁ - c₁,
S ∣ z₂ - c₂}`
they are independent (their central observation regions are disjoint since `S > 2 r_obs + 1`) and
identically
distributed (integer translation covariance of the world law and of the road rules). This is the iid
hypothesis of
Lemma 6.3 (`thin_tails`) for the field `Y`; it is not part of the statement of Proposition 7.1.
`r₀` and the size constraint are as in `boxCharge_locality`. Uses `prepare_law` (law of prepared
copies) and locality
(`crossingVertex_spec`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- On each translate of `S ℤ²` the access fields are iid (Part V, Section 7.1). Uniform over the
initial direction neighborhoods
(Part V, Section 7): `δ₀` and `r₀₀` precede the geometry. -/
theorem accessField_iid
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℚ, ∃ r₀₀ : ℕ, ∀ r₀ : ℕ, r₀₀ ≤ r₀ → ∀ S rObs : ℕ, Even S → 100 * (rObs +
    r₀) < S →
      ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
      ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n, ∀ c : ℤ × ℤ,
        letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
        (∀ z : ℤ × ℤ, Measurable (accessField π S rObs z)) ∧
        iIndepFun (fun z : {z : ℤ × ℤ // (S : ℤ) ∣ z.1 - c.1 ∧ (S : ℤ) ∣ z.2 - c.2} =>
            accessField π S rObs z.val) (worldLaw P π.U (Bool × ℤ)) ∧
        ∀ z z' : ℤ × ℤ, (S : ℤ) ∣ z.1 - c.1 → (S : ℤ) ∣ z.2 - c.2 →
          (S : ℤ) ∣ z'.1 - c.1 → (S : ℤ) ∣ z'.2 - c.2 →
          IdentDistrib (accessField π S rObs z) (accessField π S rObs z')
            (worldLaw P π.U (Bool × ℤ)) (worldLaw P π.U (Bool × ℤ)) := by
  exact AccessFieldIidAux.accessField_iid_aux P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement
