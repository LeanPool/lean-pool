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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridJourneyLocalAux

/-!
# A grid journey reads no central observation (`access:collection`)

Source: Part V, Section 7.1 ("The lines through the sides of these squares form a grid of roads.
Their portions and their corner
records read only inputs outside all central observations. … The journey is independent of the
observations."). Let `I` be the union of
the central observation regions of the translate `Λ_c`. For corners on the aligned grid lines (`S ∣
i - c₁ - S/2`, …), `i ≤ i'`,
`j ≤ j'`, and `100 (r_obs + r₀) < S`, the road records, the canonical crossings and the physical
weights paid by the two legs are inputs
located outside `I` (the roads are at distance `≥ S/2 - r_obs - 1` from every observation region,
far beyond the locality radius). So
for almost every `x` and `y`, the journey excess in `mergeWorld I x y` (equal to `y` outside `I`) is
that of `y`:
`gridJourneyExcess (mergeWorld I x y) = gridJourneyExcess y`. Almost sure, not for all worlds, since
the physical weights paid by road
occurrences are inputs of the strip only almost surely (tracking, `prepare_tracking`). Consequently
`condMean I F = ∫ F` for the journey excess.
Proof: `AdmissibleRoad.locality` for the windows of the two roads containing the three canonical
occurrences, `prepare_tracking`
for the physical weights, `crossingVertex_spec`, and the invariance of every quantity under the (far
away) integer
normalization of the occurrence labels.
Uniform over the initial direction neighborhoods (Part V, Section 7): `δ₀`, `r₀₀` precede the
geometry.
Used by `gridJourney_condMean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The grid journey excess depends only on the inputs outside the central observations (Part V,
Section 7.1). Uniform over the initial
direction neighborhoods (Part V, Section 7). -/
theorem gridJourney_local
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
        ∀ i j i' j' : ℤ,
          (S : ℤ) ∣ i - c.1 - ((S / 2 : ℕ) : ℤ) → (S : ℤ) ∣ i' - c.1 - ((S / 2 : ℕ) : ℤ) →
          (S : ℤ) ∣ j - c.2 - ((S / 2 : ℕ) : ℤ) → (S : ℤ) ∣ j' - c.2 - ((S / 2 : ℕ) : ℤ) →
          i ≤ i' → j ≤ j' →
          letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
          ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)),
            gridJourneyExcess π i j i' j'
                (mergeWorld (⋃ z' ∈ {z' : ℤ × ℤ | (S : ℤ) ∣ z'.1 - c.1 ∧ (S : ℤ) ∣ z'.2 - c.2},
                  observationRegion g n rObs z') x y) =
              gridJourneyExcess π i j i' j' y := by
  refine ⟨1, one_pos, fun s => ⟨1, fun r₀ hr₀ S rObs hS hSr g hgs hnear => ?_⟩⟩
  refine ⟨1, ⟨⌈latticeConstant g⌉₊ + 1, Nat.succ_pos _⟩,
    fun n _ hn π c i j i' j' h1 h2 h3 h4 hii hjj => ?_⟩
  have hK : latticeConstant g ≤ (n : ℝ) := by
    have h0 : ⌈latticeConstant g⌉₊ + 1 ≤ (n : ℕ) := hn
    have h1 : ((⌈latticeConstant g⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h0
    have h2 := Nat.le_ceil (latticeConstant g)
    push_cast at h1
    linarith
  have hS' : 100 * rObs + 101 ≤ S := by omega
  filter_upwards [] with x
  filter_upwards [copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n 0 (false,
  j)),
    copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n 0 (true, i)),
    copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n 0 (true, i')),
    copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n 0 (false, j'))]
    with y hy₁ hy₂ hy₃ hy₄
  exact GridJourneyLocalAux.gridJourneyExcess_mergeWorld_eq hK π i j i' j' hii hjj _
    (fun A B _ hy => GridJourneyLocalAux.copyTube_not_mem_A hK hS' c j h3 A B hy)
    (fun A B _ hy => GridJourneyLocalAux.copyTube_not_mem_B hK hS' c i h1 A B hy)
    (fun A B _ hy => GridJourneyLocalAux.copyTube_not_mem_B hK hS' c i' h2 A B hy)
    (fun A B _ hy => GridJourneyLocalAux.copyTube_not_mem_A hK hS' c j' h4 A B hy)
    x y hy₁ hy₂ hy₃ hy₄

end AhlbergHoffman.Strict.Improvement
