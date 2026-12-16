/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoxChargeLocalityAux

/-!
# The box charge is local (first step of Part V, Proposition 7.1)

Source: Part V, Section 7.1 ("Condition on all central observations on the translate. The box cost
in
(7.1), including both actual corner vertices, reads inputs in `z + [-S/2-2-r₀, S/2+2+r₀]²`. This
misses
the central cells of every other site on the translate. Its conditional normalized mean excess given
all
observations is therefore `F_z`.").
For a translate `Λ_c = {z' ∈ ℤ² : S ∣ z'₁ - c₁, S ∣ z'₂ - c₂}` and `z ∈ Λ_c`: conditioning the box
excess on the
union `I_Λ` of the central observation regions of all sites of the translate gives the same as
conditioning on the
region of `z` alone, i.e. `F_z = β⁻¹ E[boxExcess_z | 𝓕_{I_Λ}]` (`condMean` over `I_Λ`), at every
world `x`.
`r₀` is the paper's "integer `r₀` large enough for the local operations" (Part V, Section 7): the
statement holds for all
`r₀` beyond a threshold `r₀₀` depending only on the geometry `g`, and for every `S, r_obs` with
`S > 100 (r_obs + r₀)` (the size constraint, Part V, Section 7.1; only this consequence of the chain
`K, r_obs, S` is needed here).
Uses: locality of the canonical vertex and of the road records (`AdmissibleRoad.locality`, Lemma 4.1
(`crossingVertex_spec`) and the prepared copies (`prepare_law`,
`prepare_tracking`)), `n` large and divisible so that the corners are exact.
Used by `collection`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The charge `F_z` is the box excess conditioned on all central observations of the translate
(Part V, Section 7.1). Uniform over
the initial direction neighborhoods (Part V, Section 7): `δ₀` and the locality threshold `r₀₀`
  precede the geometry. -/
theorem boxCharge_locality
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0)
    (_hPF : IsIIDWeights P F) (p : ℝ) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (_hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℚ, ∃ r₀₀ : ℕ, ∀ r₀ : ℕ, r₀₀ ≤ r₀ → ∀ S rObs : ℕ, 100 * (rObs + r₀) < S
    →
      ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
      ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n,
        ∀ c z : ℤ × ℤ, (S : ℤ) ∣ z.1 - c.1 → (S : ℤ) ∣ z.2 - c.2 → ∀ x : World π.U (Bool × ℤ),
          boxCharge π S rObs z x =
            (π.value)⁻¹ * condMean P
              (⋃ z' ∈ {z' : ℤ × ℤ | (S : ℤ) ∣ z'.1 - c.1 ∧ (S : ℤ) ∣ z'.2 - c.2},
                observationRegion g n rObs z')
              (fun y => boxExcess π S z y) x := by
  refine ⟨1, one_pos, fun s => ⟨20, fun r₀ hr₀ S rObs hS g _ _ => ?_⟩⟩
  refine ⟨1, ⟨⌈2 * latticeConstant g⌉₊ + 1, Nat.succ_pos _⟩, fun n _ hn π c z hz1 hz2 x => ?_⟩
  have hK : 2 * latticeConstant g ≤ (n : ℝ) := by
    have h0 : ⌈2 * latticeConstant g⌉₊ + 1 ≤ (n : ℕ) := hn
    have h1 : ((⌈2 * latticeConstant g⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h0
    have h2 := Nat.le_ceil (2 * latticeConstant g)
    push_cast at h1
    linarith
  exact congrArg (fun t => (π.value)⁻¹ * t)
    (BoxChargeLocality.condMean_boxExcess_eq hK π S r₀ rObs hr₀ hS c z hz1 hz2 x)

end AhlbergHoffman.Strict.Improvement
