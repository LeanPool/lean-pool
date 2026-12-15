/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ChainBoxExcessAuxMain

/-!
# Chain comparison for the box excesses (Part V, Proposition 7.1)

Source: Part V, Section 7.1. For a list `Γ` of sites of a translate `Λ_c = {z : S ∣ z₁ - c₁, S ∣ z₂
- c₂}` lying
in a deterministic coordinate square of side `L` with lower corner `a`, with successive increments
`≥ 2S` in both
coordinates, chosen as a function of the central observations only (`Γ (mergeWorld I_Λ x y) = Γ x`,
`I_Λ` the union
of the central observation regions of the translate: "Given all central observations the list is
fixed"), the
expected sum of the box excesses is at least `-β C_S (L+1)`. In the paper: join the boxes at the
sites of `Γ` by
journeys along the grid of roads, whose conditional expected `Q_n` is at most `(d+6) β` per journey
of nominal length
`d` (the journeys and corner records read only inputs outside all central observations) and whose
total nominal
length and number are `O(L + S)`; the whole physical walk has nonnegative mean excess ((3.3), Lemma
3.1 /
`potential_integrable`; below this is used through the potential, without building the walk); the
box passage times are the box excesses `boxExcess` (the box
minimizers are the competing walks). The selection `Γ` is a measurable function (countably many
values, measurable fibres).
The statement includes integrability of the sum.
`r₀` and the size constraints are as in `boxCharge_locality`.
Assembly. Pathwise, almost surely and simultaneously for all (countably many) sites and corners:
`boxExcess z ≥ P(q_z) - P(p_z)`
(`boxExcess_ge_potential`); the journeys joining the chain (`chain_journey_budget`: aligned,
forward, total budget
`∑(d_J+6) ≤ C_S (L+1)`) telescope the corner potentials, so `∑_{z ∈ Γ} boxExcess z ≥ (P(e) - P(s₀))
- ∑_J (P(end_J) - P(start_J))`, and
`P(end_J) - P(start_J) ≤ Q_J` (`gridJourney_decomposition`: nonnegative defects). Taking
expectations: `E[P(e) - P(s₀)] = 0`
(`gridCorner_potential_mean`), and `E[1{Γ = l} Q_J] = E[1{Γ = l} · condMean_I Q_J] ≤ (d_J + 6) β P(Γ
= l)` (`condMean_tower`,
as `Γ` is local, and `gridJourney_condMean`); sum over the finitely many chains `l`. Integrability
of the sum: finitely many sites in
the square, each box excess integrable (`boxExcess_integrable`), measurable fibres of `Γ`. Needs `β
≥ 0` (`periodMean_nonneg`).
Used by `collection`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Chains of sites selected from the central observations have box excesses with mean `≥ -β C_S
(L+1)`
(Part V, Section 7.1). -/
theorem chainBoxExcess_lower
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℚ, ∃ r₀₀ : ℕ, ∀ r₀ : ℕ, r₀₀ ≤ r₀ → ∀ ap : AccessParams, 4 < ap.m → ap.H
    = 4 * (ap.m + 2) →
      20 * (ap.H + r₀ + 10) < ap.K → ap.rObs = 4 * ap.K + 2 * r₀ + 10 → Even ap.S →
      100 * (ap.rObs + r₀) < ap.S →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
      ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n,
        ∀ (c : ℤ × ℤ) (a : ℝ × ℝ) (L : ℝ), 0 ≤ L →
          letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
          ∀ Γ : World π.U (Bool × ℤ) → List (ℤ × ℤ),
            (∀ l : List (ℤ × ℤ), MeasurableSet {x | Γ x = l}) →
            (∀ x y, Γ (mergeWorld (⋃ z' ∈ {z' : ℤ × ℤ | (ap.S : ℤ) ∣ z'.1 - c.1 ∧ (ap.S : ℤ) ∣ z'.2
            - c.2},
                observationRegion g n ap.rObs z') x y) = Γ x) →
            (∀ x, (Γ x).Pairwise (fun u v => 2 * (ap.S : ℤ) ≤ v.1 - u.1 ∧ 2 * (ap.S : ℤ) ≤ v.2 -
            u.2) ∧
              ∀ z ∈ Γ x, (ap.S : ℤ) ∣ z.1 - c.1 ∧ (ap.S : ℤ) ∣ z.2 - c.2 ∧
                a.1 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ a.1 + L ∧ a.2 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ a.2 + L) →
            Integrable (fun x => ((Γ x).map fun z => boxExcess π ap.S z x).sum)
                (worldLaw P π.U (Bool × ℤ)) ∧
              -(π.value * C * (L + 1)) ≤
                ∫ x, ((Γ x).map fun z => boxExcess π ap.S z x).sum ∂(worldLaw P π.U (Bool × ℤ)) :=
                by
  exact ChainBoxExcessAux.chainBoxExcess_lower_aux P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement
