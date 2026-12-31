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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoxExcessIntegrable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreserving
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodSlopeMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanNonneg

/-!
# Definitions and reduction for `accounting`

Source: Part V, Lemma 7.2. This module is the skeleton of the proof of
`AhlbergHoffman.Strict.Improvement.accounting`. It contains

* the definitions of the competing-route bookkeeping: `Admissible` (the parameter constraints of
`accounting`),
  `gridCrossing`, `transverse`, `centerCost` (`H(π)` of Part V, (7.2)), `wallSum` (`β U_{z,W}`
  before
  conditioning), `entryTerm` and `exitTerm` (the raw excess of the entry and exit sides minus or
  plus the gauge of the
  roads at the crossings), and `wallBound_eq`;
* four statements, each a `Prop`, proved as theorems of the same name in lower case: `RouteBound`
  (the pathwise route inequality), `CenterCostLocal` (the center cost is determined by the central
  inputs),
  `EntryExitLocal` (the entry and exit terms read only the inputs outside the observation region)
  and `EntryExitMean`
  (the mean of the entry and exit terms is at most `C_S β`);
* the integrability of the wall sums `wallSum_integrable`, proved from `periodSlope_mean`;
* the assembly `accounting_of_parts`: the statement of `accounting` follows from the four
statements.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

namespace AccountingAux

section Basic

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The parameter constraints of `accounting`. -/
def Admissible (ap : AccessParams) (r₀ : ℕ) : Prop :=
  4 < ap.m ∧ ap.H = 4 * (ap.m + 2) ∧ 20 * (ap.H + r₀ + 10) < ap.K ∧ ap.rObs = 4 * ap.K + 2 * r₀ +
    10 ∧
    Even ap.S ∧ 100 * (ap.rObs + r₀) < ap.S

/-- The canonical crossing (occurrence indices on the `A`-grid road `ξ₂ = j` and the `B`-grid road
`ξ₁ = i`).
-/
noncomputable def gridCrossing (π : RoadPair P g n) (i j : ℤ) (w : World π.U (Bool × ℤ)) : Option
  (ℤ × ℤ) :=
  crossingVertex π (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i))
    ((i : ℝ) • directionA g + (j : ℝ) • directionB g) w

/-- The transverse coordinate of the cell `z` for a road of the given type: the coordinate fixed by
the label of a grid
road (`false`: an `A`-road on `ξ₂ = ℓ.2`; `true`: a `B`-road on `ξ₁ = ℓ.2`). -/
def transverse (isB : Bool) (z : ℤ × ℤ) : ℤ := cond isB z.1 z.2

/-- The center cost `H(π)` of `(access:center-cost)` (not divided by `β`). -/
noncomputable def centerCost (π : RoadPair P g n) (ℓ ℓ' : Bool × ℤ) (x : World π.U (Bool × ℤ)) (a a'
: ℤ)
    (x₀ y₀ : ℝ)
    (γ : grid.Walk ((copyWalk π (gridRoad g n 0 ℓ) x).val.1 a)
        ((copyWalk π (gridRoad g n 0 ℓ') x).val.1
    a')) : ℝ :=
  correctedCost π (gridRoad g n 0 ℓ) x x₀ (a : ℝ) + walkExcess f.h n x.1 γ +
    gaugeAt π (gridRoad g n 0 ℓ) x (a : ℝ) - gaugeAt π (gridRoad g n 0 ℓ') x (a' : ℝ) +
    correctedCost π (gridRoad g n 0 ℓ') x (a' : ℝ) y₀

/-- `β U_{z,W}`: the sum of the corrected period costs inside `wallBound`, before conditioning. -/
noncomputable def wallSum (π : RoadPair P g n) (S : ℕ) (z : ℤ × ℤ) (ℓ : Bool × ℤ) (x : World π.U
(Bool × ℤ)) : ℝ :=
  ∑ j ∈ Finset.Icc (longitudinal ℓ.1 z - ((S / 2 : ℕ) : ℤ) - 4) (longitudinal ℓ.1 z + ((S / 2 : ℕ) :
  ℤ) + 4),
    |periodSlope π (gridRoad g n 0 ℓ) x j|

/-- `U_{z,W}` is `β⁻¹` times the conditional mean of the wall sum `β U_{z,W}`. -/
theorem wallBound_eq (π : RoadPair P g n) (S r_obs : ℕ) (z : ℤ × ℤ) (ℓ : Bool × ℤ) (x : World π.U
(Bool × ℤ)) :
    wallBound π S r_obs z ℓ x = (π.value)⁻¹ * condMean P (observationRegion g n r_obs z) (wallSum π
    S z ℓ) x := rfl

/-- Entry term `X_in`: the raw excess of the entry side from `p_z` to its crossing with `W`, minus
the gauge of `W`
at that crossing (`0` if a crossing is missing). -/
noncomputable def entryTerm (π : RoadPair P g n) (S : ℕ) (z : ℤ × ℤ) (ℓ : Bool × ℤ)
    (w : World π.U (Bool × ℤ)) : ℝ :=
  let h : ℤ := ((S / 2 : ℕ) : ℤ)
  if ℓ.1 then
    match gridCrossing π (z.1 - h) (z.2 - h) w, gridCrossing π ℓ.2 (z.2 - h) w with
    | some p, some e =>
        signedExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (false, z.2 - h)) w) (p.1 : ℝ) (e.1 : ℝ)
        -
          gaugeAt π (gridRoad g n 0 ℓ) w (e.2 : ℝ)
    | _, _ => 0
  else
    match gridCrossing π (z.1 - h) (z.2 - h) w, gridCrossing π (z.1 - h) ℓ.2 w with
    | some p, some e =>
        signedExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (true, z.1 - h)) w) (p.2 : ℝ) (e.2 : ℝ) -
          gaugeAt π (gridRoad g n 0 ℓ) w (e.1 : ℝ)
    | _, _ => 0

/-- Exit term `X_out`: the raw excess of the exit side from its crossing with `W'` to `q_z`, plus
the gauge of `W'`
at that crossing (`0` if a crossing is missing). -/
noncomputable def exitTerm (π : RoadPair P g n) (S : ℕ) (z : ℤ × ℤ) (ℓ' : Bool × ℤ)
    (w : World π.U (Bool × ℤ)) : ℝ :=
  let h : ℤ := ((S / 2 : ℕ) : ℤ)
  if ℓ'.1 then
    match gridCrossing π ℓ'.2 (z.2 + h) w, gridCrossing π (z.1 + h) (z.2 + h) w with
    | some e, some q =>
        signedExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (false, z.2 + h)) w) (e.1 : ℝ) (q.1 : ℝ)
        +
          gaugeAt π (gridRoad g n 0 ℓ') w (e.2 : ℝ)
    | _, _ => 0
  else
    match gridCrossing π (z.1 + h) ℓ'.2 w, gridCrossing π (z.1 + h) (z.2 + h) w with
    | some e, some q =>
        signedExcess f.h n w.1 (copyWalk π (gridRoad g n 0 (true, z.1 + h)) w) (e.2 : ℝ) (q.2 : ℝ) +
          gaugeAt π (gridRoad g n 0 ℓ') w (e.1 : ℝ)
    | _, _ => 0

end Basic

/-- (a) The pathwise route inequality (deterministic geometry; tracking and crossings are a.e.). To
be proved as
`theorem route_bound : RouteBound`. -/
def RouteBound : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hPF : IsIIDWeights P F) (p : ℝ) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (_hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (r₀ : ℕ) (ap : AccessParams) (_hap : Admissible ap r₀),
    ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n, ∀ z : ℤ × ℤ,
      letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)),
        ∀ (ℓ ℓ' : Bool × ℤ) (a a' : ℤ) (x₀ y₀ : ℝ)
          (γ : grid.Walk ((copyWalk π (gridRoad g n 0 ℓ) w).val.1 a)
              ((copyWalk π (gridRoad g n 0 ℓ')
          w).val.1 a')),
          (∀ v ∈ γ.support, ∀ i : Fin 2,
            |abCoord g ((1 / (n : ℝ)) • toPlane v) i - cellCoord z i| ≤ 3 * (ap.K : ℝ)) →
          |(copyWalk π (gridRoad g n 0 ℓ) w).val.2 x₀ - (copyWalk π (gridRoad g n 0 ℓ) w).val.2 a| ≤
              3 →
          |(copyWalk π (gridRoad g n 0 ℓ') w).val.2 y₀ - (copyWalk π (gridRoad g n 0 ℓ') w).val.2
              a'| ≤
          3 →
          (|(ℓ.2 : ℝ) - (transverse ℓ.1 z : ℝ)| ≤ 3 * (ap.K : ℝ) + 1 ∧
            |(ℓ'.2 : ℝ) - (transverse ℓ'.1 z : ℝ)| ≤ 3 * (ap.K : ℝ) + 1) ∧
          boxExcess π ap.S z w ≤ centerCost π ℓ ℓ' w a a' x₀ y₀ γ + wallSum π ap.S z ℓ w +
            wallSum π ap.S z ℓ' w + (entryTerm π ap.S z ℓ w + exitTerm π ap.S z ℓ' w)

/-- (b) The center cost is determined by the central inputs: in every completion the same data
(re-indexed) give the
same `H`. To be proved as `theorem centerCost_local : CenterCostLocal`. -/
def CenterCostLocal : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hPF : IsIIDWeights P F) (p : ℝ) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (_hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (r₀ : ℕ) (ap : AccessParams) (_hap : Admissible ap r₀),
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ z : ℤ × ℤ,
      letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)),
        ∀ (ℓ ℓ' : Bool × ℤ) (a a' : ℤ) (x₀ y₀ : ℝ)
          (γ : grid.Walk ((copyWalk π (gridRoad g n 0 ℓ) x).val.1 a)
              ((copyWalk π (gridRoad g n 0 ℓ')
          x).val.1 a')),
          (∀ v ∈ γ.support, ∀ i : Fin 2,
            |abCoord g ((1 / (n : ℝ)) • toPlane v) i - cellCoord z i| ≤ 3 * (ap.K : ℝ)) →
          |(copyWalk π (gridRoad g n 0 ℓ) x).val.2 x₀ - (copyWalk π (gridRoad g n 0 ℓ) x).val.2 a| ≤
              3 →
          |(copyWalk π (gridRoad g n 0 ℓ') x).val.2 y₀ - (copyWalk π (gridRoad g n 0 ℓ') x).val.2
              a'| ≤
          3 →
          ∃ (a₁ a₁' : ℤ) (x₁ y₁ : ℝ)
            (γ₁ : grid.Walk ((copyWalk π (gridRoad g n 0 ℓ) (mergeWorld (observationRegion g n
            ap.rObs z) x y)).val.1 a₁)
              ((copyWalk π (gridRoad g n 0 ℓ') (mergeWorld (observationRegion g n ap.rObs z) x
              y)).val.1 a₁')),
            (∀ v ∈ γ₁.support, ∀ i : Fin 2,
              |abCoord g ((1 / (n : ℝ)) • toPlane v) i - cellCoord z i| ≤ 3 * (ap.K : ℝ)) ∧
            |(copyWalk π (gridRoad g n 0 ℓ) (mergeWorld (observationRegion g n ap.rObs z) x
                y)).val.2
            x₁ -
              (copyWalk π (gridRoad g n 0 ℓ) (mergeWorld (observationRegion g n ap.rObs z) x
                  y)).val.2
              a₁| ≤ 3 ∧
            |(copyWalk π (gridRoad g n 0 ℓ') (mergeWorld (observationRegion g n ap.rObs z) x
                y)).val.2
            y₁ -
              (copyWalk π (gridRoad g n 0 ℓ') (mergeWorld (observationRegion g n ap.rObs z) x
              y)).val.2 a₁'| ≤ 3 ∧
            centerCost π ℓ ℓ' (mergeWorld (observationRegion g n ap.rObs z) x y) a₁ a₁' x₁ y₁ γ₁ =
              centerCost π ℓ ℓ' x a a' x₀ y₀ γ

/-- (c) The entry and exit terms read only inputs outside the observation region. To be proved as
`theorem entryExit_local : EntryExitLocal`. -/
def EntryExitLocal : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hPF : IsIIDWeights P F) (p : ℝ) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (_hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (r₀ : ℕ) (ap : AccessParams) (_hap : Admissible ap r₀),
    ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n, ∀ z : ℤ × ℤ,
      letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)),
        ∀ ℓ ℓ' : Bool × ℤ,
          entryTerm π ap.S z ℓ (mergeWorld (observationRegion g n ap.rObs z) x y) = entryTerm π ap.S
          z ℓ y ∧
          exitTerm π ap.S z ℓ' (mergeWorld (observationRegion g n ap.rObs z) x y) = exitTerm π ap.S
          z ℓ' y

/-- (d) The conditional mean of the entry and exit terms is at most `C_S β`. To be proved as
`theorem entryExit_mean : EntryExitMean`. -/
def EntryExitMean : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hPF : IsIIDWeights P F) (p : ℝ) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (_hμ : IsShapeNorm P μ)
    (f : FlatFace μ),
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℚ, ∃ r₀₀ : ℕ, ∀ r₀ : ℕ, r₀₀ ≤ r₀ → ∀ ap : AccessParams, Admissible ap
    r₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
      ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n, ∀ z : ℤ × ℤ,
        ∀ ℓ ℓ' : Bool × ℤ,
          |(ℓ.2 : ℝ) - (transverse ℓ.1 z : ℝ)| ≤ 3 * (ap.K : ℝ) + 1 →
          |(ℓ'.2 : ℝ) - (transverse ℓ'.1 z : ℝ)| ≤ 3 * (ap.K : ℝ) + 1 →
          letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
          Integrable (fun w => entryTerm π ap.S z ℓ w + exitTerm π ap.S z ℓ' w) (worldLaw P π.U
          (Bool × ℤ)) ∧
            ∫ w, (entryTerm π ap.S z ℓ w + exitTerm π ap.S z ℓ' w) ∂(worldLaw P π.U (Bool × ℤ)) ≤ C
            * π.value

/-- (e) The wall sums are integrable. -/
theorem wallSum_integrable
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ g : RoadGeometry f, NearFaceEndpoints δ₀ g → ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n →
      ∀ π : RoadPair P g n, ∀ (S : ℕ) (z : ℤ × ℤ) (ℓ : Bool × ℤ),
        letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
        Integrable (wallSum π S z ℓ) (worldLaw P π.U (Bool × ℤ)) := by
  obtain ⟨δ, hδ, C, hC, h⟩ := periodSlope_mean P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨δ, hδ, fun g hg => ?_⟩
  obtain ⟨N, hN⟩ := h g hg
  refine ⟨N, fun n hn π S z ℓ => ?_⟩
  let : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
  unfold wallSum
  refine integrable_finsetSum _ fun j _ => ?_
  have hmeas : Measurable (fun x : World π.U (Bool × ℤ) => periodSlope π (gridRoad g n 0 ℓ) x j) :=
    (copyQuantities_measurable P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n 0 ℓ) 0
    j).2.2.2.1
  have hm' : Measurable (fun x : World π.U (Bool × ℤ) => |periodSlope π (gridRoad g n 0 ℓ) x j|) :=
    continuous_abs.measurable.comp hmeas
  refine ⟨hm'.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => abs_nonneg _)]
  exact lt_of_le_of_lt (hN n hn π (gridRoad g n 0 ℓ) j) ENNReal.ofReal_lt_top

/-- The reduction: the frozen statement of `accounting` follows from the four statements
`RouteBound`, `CenterCostLocal`,
`EntryExitLocal` and `EntryExitMean` (the wall sums are integrable by `wallSum_integrable`). The
  binders of `accounting`
come after the four hypotheses, so that `accounting` is
`accounting_of_parts route_bound centerCost_local entryExit_local entryExit_mean P F hPF p hp
  hMoment hAtom μ hμ f`. -/
theorem accounting_of_parts
    (ha : RouteBound) (hb : CenterCostLocal) (hc : EntryExitLocal) (hd : EntryExitMean)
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
      ∃ C : ℝ, ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
      ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n,
        ∀ z : ℤ × ℤ,
          letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
          ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
            ∀ (ℓ ℓ' : Bool × ℤ) (a a' : ℤ) (x₀ y₀ : ℝ)
              (γ : grid.Walk ((copyWalk π (gridRoad g n 0 ℓ) x).val.1 a)
                ((copyWalk π (gridRoad g n 0 ℓ') x).val.1 a')),
              (∀ v ∈ γ.support, ∀ i : Fin 2,
                |abCoord g ((1 / (n : ℝ)) • toPlane v) i - cellCoord z i| ≤ 3 * (ap.K : ℝ)) →
              |(copyWalk π (gridRoad g n 0 ℓ) x).val.2 x₀ - (copyWalk π (gridRoad g n 0 ℓ) x).val.2
                  a| ≤
              3 →
              |(copyWalk π (gridRoad g n 0 ℓ') x).val.2 y₀ - (copyWalk π
                  (gridRoad g n 0 ℓ') x).val.2
              a'| ≤ 3 →
              max (-((correctedCost π (gridRoad g n 0 ℓ) x x₀ (a : ℝ) + walkExcess f.h n x.1 γ +
                  gaugeAt π (gridRoad g n 0 ℓ) x (a : ℝ) - gaugeAt π (gridRoad g n 0 ℓ') x (a' : ℝ)
                  +
                  correctedCost π (gridRoad g n 0 ℓ') x (a' : ℝ) y₀) / π.value)) 0 ≤
                accessField π ap.S ap.rObs z x + wallBound π ap.S ap.rObs z ℓ x +
                  wallBound π ap.S ap.rObs z ℓ' x + C := by
  obtain ⟨δd, hδd, hd⟩ := hd P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δe, hδe, he⟩ := wallSum_integrable P F hPF p hp hMoment hAtom μ hμ f
  refine ⟨min δd δe, lt_min hδd hδe, fun s => ?_⟩
  obtain ⟨r₀₀, hr₀₀⟩ := hd s
  refine ⟨r₀₀, fun r₀ hr₀ ap hm hH hK hobs hS hSr => ?_⟩
  have hap : Admissible ap r₀ := ⟨hm, hH, hK, hobs, hS, hSr⟩
  obtain ⟨C, hC0, hCg⟩ := hr₀₀ r₀ hr₀ ap hap
  refine ⟨C, fun g hgs hnear => ?_⟩
  obtain ⟨q₁, N₁, h₁⟩ := hCg g hgs (hnear.mono (min_le_left _ _))
  obtain ⟨N₂, h₂⟩ := he g (hnear.mono (min_le_right _ _))
  obtain ⟨q₃, N₃, h₃⟩ := ha P F hPF p hp hMoment hAtom μ hμ f g r₀ ap hap
  obtain ⟨N₄, h₄⟩ := hb P F hPF p hp hMoment hAtom μ hμ f g r₀ ap hap
  obtain ⟨q₅, N₅, h₅⟩ := hc P F hPF p hp hMoment hAtom μ hμ f g r₀ ap hap
  obtain ⟨q₆, N₆, h₆⟩ := boxExcess_integrable P F hPF p hp hMoment hAtom μ hμ f g
  refine ⟨q₁ * q₃ * q₅ * q₆, max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ N₆), fun n hqn hNn π z => ?_⟩
  let : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
  let := π.U.sampleMeasurable
  have : ∀ j, IsProbabilityMeasure (π.U.law j) := π.U.probability
  have hprob : IsProbabilityMeasure (worldLaw P π.U (Bool × ℤ)) := by
    unfold worldLaw
    infer_instance
  simp only [PNat.mul_coe] at hqn
  have hq1 : (q₁ : ℕ) ∣ (n : ℕ) :=
    dvd_trans (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right dvd_rfl _) _) _) hqn
  have hq3 : (q₃ : ℕ) ∣ (n : ℕ) :=
    dvd_trans (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_mul_left _ _) _) _) hqn
  have hq5 : (q₅ : ℕ) ∣ (n : ℕ) := dvd_trans (Dvd.dvd.mul_right (dvd_mul_left _ _) _) hqn
  have hq6 : (q₆ : ℕ) ∣ (n : ℕ) := dvd_trans (dvd_mul_left _ _) hqn
  simp only [max_le_iff] at hNn
  obtain ⟨⟨⟨hN₁, hN₂⟩, hN₃, hN₄⟩, hN₅, hN₆⟩ := hNn
  set I := observationRegion g n ap.rObs z with hI
  have hmp := mergeWorld_measurePreserving P F hPF π.U (Λ := Bool × ℤ) I
  have hA := h₃ n hq3 hN₃ π z
  have hA' : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)),
      ∀ (ℓ ℓ' : Bool × ℤ) (a a' : ℤ) (x₀ y₀ : ℝ)
        (γ : grid.Walk ((copyWalk π (gridRoad g n 0 ℓ) (mergeWorld I x y)).val.1 a)
          ((copyWalk π (gridRoad g n 0 ℓ') (mergeWorld I x y)).val.1 a')),
        (∀ v ∈ γ.support, ∀ i : Fin 2,
          |abCoord g ((1 / (n : ℝ)) • toPlane v) i - cellCoord z i| ≤ 3 * (ap.K : ℝ)) →
        |(copyWalk π (gridRoad g n 0 ℓ) (mergeWorld I x y)).val.2 x₀ -
          (copyWalk π (gridRoad g n 0 ℓ) (mergeWorld I x y)).val.2 a| ≤ 3 →
        |(copyWalk π (gridRoad g n 0 ℓ') (mergeWorld I x y)).val.2 y₀ -
          (copyWalk π (gridRoad g n 0 ℓ') (mergeWorld I x y)).val.2 a'| ≤ 3 →
        (|(ℓ.2 : ℝ) - (transverse ℓ.1 z : ℝ)| ≤ 3 * (ap.K : ℝ) + 1 ∧
          |(ℓ'.2 : ℝ) - (transverse ℓ'.1 z : ℝ)| ≤ 3 * (ap.K : ℝ) + 1) ∧
        boxExcess π ap.S z (mergeWorld I x y) ≤
          centerCost π ℓ ℓ' (mergeWorld I x y) a a' x₀ y₀ γ + wallSum π ap.S z ℓ (mergeWorld I x y)
          +
            wallSum π ap.S z ℓ' (mergeWorld I x y) +
            (entryTerm π ap.S z ℓ (mergeWorld I x y) + exitTerm π ap.S z ℓ' (mergeWorld I x y)) :=
    Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.ae hA)
  have hbox := (h₆ n hq6 hN₆ π ap.S z).2
  have hbox' : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      Integrable (fun y => boxExcess π ap.S z (mergeWorld I x y)) (worldLaw P π.U (Bool × ℤ)) :=
    (hmp.integrable_comp_of_integrable hbox).prod_right_ae
  have hwall : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ ℓ : Bool × ℤ,
      Integrable (fun y => wallSum π ap.S z ℓ (mergeWorld I x y)) (worldLaw P π.U (Bool × ℤ)) :=
    ae_all_iff.2 fun ℓ => (hmp.integrable_comp_of_integrable (h₂ n hN₂ π ap.S z ℓ)).prod_right_ae
  have hB := h₄ n hN₄ π z
  have hC' := h₅ n hq5 hN₅ π z
  have hβ : 1 ≤ π.value := by
    have hA := periodMean_nonneg P F hPF p hp hMoment hAtom μ hμ f π.roadA
    unfold RoadPair.value
    linarith [le_max_left (periodMean f.h π.roadA) (periodMean f.h π.roadB)]
  filter_upwards [hA', hbox', hwall, hB, hC'] with x hxA hxbox hxwall hxB hxC
  intro ℓ ℓ' a a' x₀ y₀ γ hγ hx hy
  have hpt : ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)),
      (|(ℓ.2 : ℝ) - (transverse ℓ.1 z : ℝ)| ≤ 3 * (ap.K : ℝ) + 1 ∧
        |(ℓ'.2 : ℝ) - (transverse ℓ'.1 z : ℝ)| ≤ 3 * (ap.K : ℝ) + 1) ∧
      boxExcess π ap.S z (mergeWorld I x y) ≤
        centerCost π ℓ ℓ' x a a' x₀ y₀ γ + wallSum π ap.S z ℓ (mergeWorld I x y) +
          wallSum π ap.S z ℓ' (mergeWorld I x y) + (entryTerm π ap.S z ℓ y + exitTerm π ap.S z ℓ' y)
          := by
    filter_upwards [hxA, hxB, hxC] with y hyA hyB hyC
    obtain ⟨a₁, a₁', x₁, y₁, γ₁, hγ₁, hx₁, hy₁, hH⟩ := hyB ℓ ℓ' a a' x₀ y₀ γ hγ hx hy
    obtain ⟨hr, hineq⟩ := hyA ℓ ℓ' a₁ a₁' x₁ y₁ γ₁ hγ₁ hx₁ hy₁
    rw [hH] at hineq
    obtain ⟨he, hx'⟩ := hyC ℓ ℓ'
    rw [he, hx'] at hineq
    exact ⟨hr, hineq⟩
  obtain ⟨y₁, hy₁⟩ := hpt.exists
  obtain ⟨hint, hmean⟩ := h₁ n hq1 hN₁ π z ℓ ℓ' hy₁.1.1 hy₁.1.2
  have hwℓ := hxwall ℓ
  have hwℓ' := hxwall ℓ'
  set H := centerCost π ℓ ℓ' x a a' x₀ y₀ γ with hH
  have hi1 : Integrable (fun y => H + wallSum π ap.S z ℓ (mergeWorld I x y))
      (worldLaw P π.U (Bool × ℤ)) := (integrable_const H).add hwℓ
  have hi2 : Integrable (fun y => H + wallSum π ap.S z ℓ (mergeWorld I x y) +
      wallSum π ap.S z ℓ' (mergeWorld I x y)) (worldLaw P π.U (Bool × ℤ)) := hi1.add hwℓ'
  have hint2 : Integrable (fun y => H + wallSum π ap.S z ℓ (mergeWorld I x y) +
      wallSum π ap.S z ℓ' (mergeWorld I x y) + (entryTerm π ap.S z ℓ y + exitTerm π ap.S z ℓ' y))
      (worldLaw P π.U (Bool × ℤ)) := hi2.add hint
  have hle := integral_mono_ae hxbox hint2 (hpt.mono fun y h => h.2)
  have hsum : ∫ y, (H + wallSum π ap.S z ℓ (mergeWorld I x y) +
      wallSum π ap.S z ℓ' (mergeWorld I x y) + (entryTerm π ap.S z ℓ y + exitTerm π ap.S z ℓ' y))
        ∂(worldLaw P π.U (Bool × ℤ)) =
      H + condMean P I (wallSum π ap.S z ℓ) x + condMean P I (wallSum π ap.S z ℓ') x +
        ∫ y, (entryTerm π ap.S z ℓ y + exitTerm π ap.S z ℓ' y) ∂(worldLaw P π.U (Bool × ℤ)) := by
    rw [integral_add hi2 hint, integral_add hi1 hwℓ', integral_add (integrable_const H) hwℓ,
      integral_const]
    simp [condMean]
  have hcm : condMean P I (boxExcess π ap.S z) x ≤
      H + condMean P I (wallSum π ap.S z ℓ) x + condMean P I (wallSum π ap.S z ℓ') x + C * π.value
      := by
    have : condMean P I (boxExcess π ap.S z) x = ∫ y, boxExcess π ap.S z (mergeWorld I x y)
        ∂(worldLaw P π.U (Bool × ℤ)) := rfl
    rw [this]
    refine hle.trans ?_
    rw [hsum]
    linarith
  have hβpos : 0 < π.value := by linarith
  have hinv : 0 ≤ (π.value)⁻¹ := inv_nonneg.2 hβpos.le
  have hnn : ∀ ℓ₁ : Bool × ℤ, 0 ≤ wallBound π ap.S ap.rObs z ℓ₁ x := fun ℓ₁ =>
    mul_nonneg hinv (integral_nonneg fun y => Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hF : boxCharge π ap.S ap.rObs z x ≤ H / π.value + wallBound π ap.S ap.rObs z ℓ x +
      wallBound π ap.S ap.rObs z ℓ' x + C := by
    unfold boxCharge
    calc (π.value)⁻¹ * condMean P I (boxExcess π ap.S z) x
        ≤ (π.value)⁻¹ * (H + condMean P I (wallSum π ap.S z ℓ) x +
            condMean P I (wallSum π ap.S z ℓ') x + C * π.value) :=
          mul_le_mul_of_nonneg_left hcm hinv
      _ = H / π.value + wallBound π ap.S ap.rObs z ℓ x + wallBound π ap.S ap.rObs z ℓ' x + C := by
          rw [wallBound_eq, wallBound_eq]
          field_simp
          rfl
  have hacc : -(boxCharge π ap.S ap.rObs z x) ≤ accessField π ap.S ap.rObs z x := le_max_left _ _
  have hacc0 := accessField_nonneg π ap.S ap.rObs z x
  refine max_le ?_ ?_
  · have : -(H / π.value) ≤ accessField π ap.S ap.rObs z x + wallBound π ap.S ap.rObs z ℓ x +
        wallBound π ap.S ap.rObs z ℓ' x + C := by linarith
    simpa [hH, centerCost, neg_div] using this
  · linarith [hnn ℓ, hnn ℓ']

end AccountingAux

end AhlbergHoffman.Strict.Improvement
