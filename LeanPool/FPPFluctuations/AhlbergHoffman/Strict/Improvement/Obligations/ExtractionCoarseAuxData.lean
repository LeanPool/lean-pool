/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxCone
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxMarks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxCut
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxOrdered
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxExcess
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionCoarseAuxCells

/-!
# Helpers for `extraction_coarse`: the data of the coarse structure of the comparison path

* `apOf`: the access parameters of the extraction.
* `CutProp`: the almost sure event on which every mark with a terminal arc has a cut in its window.
* `CoarseGeom`, `CoarseData`: the marks `t i`, terminal arc starts `ea i`, cuts `c i`, walls `ℓ i`
and cut occurrences `u i`
  of the comparison path with the geometry of the pieces.
* `PieceLowerProp`, `OrderedProp`: the conclusions of `pieceExcessLower` at one scale and of
`ordered_part`.
* `coneSet`, `badSet`: the cone of good piece displacements and the bad pieces.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The access parameters of the extraction. -/
noncomputable def apOf (π : RoadPair P g n) (S rObs K Hw m : ℕ) : AccessParams :=
  ⟨S, rObs, K, Hw, m, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩

/-- Every mark of a walk with a terminal arc has a cut, a wall and a cut occurrence in the window.
-/
def CutProp (π : RoadPair P g n) (ap : AccessParams) (x : World π.U (Bool × ℤ)) : Prop :=
  ∀ {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (t e : ℕ),
    terminalArcStart g n (ap.H : ℝ) γ t = some e → t ≤ γ.length →
    (∀ k, k < γ.length →
      abDist g n (γ.support.getD k s₀) (γ.support.getD (k + 1) s₀) ≤ 1) →
    ∃ (c : ℕ) (ℓ : Bool × ℤ) (u : ℤ) (face : Face),
      markCut π ap γ t x = some c ∧
      markFace g n (ap.H : ℝ) γ t = some face ∧
      ℓ = selectedWall π ap (cellOf g n (γ.support.getD t s₀)) face x ∧
      markWall π ap γ t x = some ℓ ∧
      markCutOccurrence π ap γ t c ℓ x = some u ∧
      (u : ℝ) ∈ occurrenceWindow π ap.H (cellOf g n (γ.support.getD t s₀)) ℓ x

/-- The geometry of the coarse marks, terminal arcs and cuts of a walk from `0` (the first seven
lines of the conclusion
of `extraction_coarse`). -/
structure CoarseGeom (g : RoadGeometry f) (n : ℕ+) (K Hw : ℕ) {z : ℤ × ℤ} (γ : grid.Walk 0 z) (m' :
ℕ)
    (t c ea : ℕ → ℕ) : Prop where
  exit : ∀ i, i ≤ m' → exitMark g n (K : ℝ) γ (i + 1) = some (t i)
  exit_none : exitMark g n (K : ℝ) γ (m' + 2) = none
  arc : ∀ i, i ≤ m' → terminalArcStart g n (Hw : ℝ) γ (t i) = some (ea i)
  cut_arc : ∀ i, i ≤ m' → ea i ≤ c i ∧ c i ≤ t i ∧
    abDist g n (γ.support.getD (c i) 0) (γ.support.getD (t i) 0) < (Hw : ℝ) + 1
  after : ∀ i, i < m' → t i < ea (i + 1)
  piece : ∀ i, i < m' → (K : ℝ) / 2 ≤ abDist g n (γ.support.getD (c i) 0) (γ.support.getD (c (i +
  1)) 0) ∧
    abDist g n (γ.support.getD (c i) 0) (γ.support.getD (c (i + 1)) 0) ≤ 2 * (K : ℝ) ∧
    ∀ k, c i ≤ k → k ≤ c (i + 1) →
      abDist g n (γ.support.getD (c i) 0) (γ.support.getD k 0) ≤ 3 * (K : ℝ)
  ends : (∀ k, k ≤ c 0 → abDist g n (γ.support.getD 0 0) (γ.support.getD k 0) ≤ 3 * (K : ℝ)) ∧
    ∀ k, c m' ≤ k → k < γ.support.length →
      abDist g n (γ.support.getD (c m') 0) (γ.support.getD k 0) ≤ 3 * (K : ℝ)

/-- The coarse structure with the walls and cut occurrences. -/
structure CoarseData (π : RoadPair P g n) (S rObs K Hw m : ℕ) (x : World π.U (Bool × ℤ)) {z : ℤ × ℤ}
    (γ : grid.Walk 0 z) (m' : ℕ) (t c ea : ℕ → ℕ) (ℓ : ℕ → Bool × ℤ) (u : ℕ → ℤ) : Prop where
  geom : CoarseGeom g n K Hw γ m' t c ea
  occ : ∀ i, i ≤ m' → markCut π (apOf π S rObs K Hw m) γ (t i) x = some (c i) ∧
    markWall π (apOf π S rObs K Hw m) γ (t i) x = some (ℓ i) ∧
    markCutOccurrence π (apOf π S rObs K Hw m) γ (t i) (c i) (ℓ i) x = some (u i)
  face : ∀ i, i ≤ m' → ∃ face : Face,
    open scoped Classical in
    ℓ i = selectedWall π (apOf π S rObs K Hw m) (cellOf g n (γ.support.getD (t i) 0)) face x
  win : ∀ i, i ≤ m' → ((u i : ℤ) : ℝ) ∈
    occurrenceWindow π Hw (cellOf g n (γ.support.getD (t i) 0)) (ℓ i) x

/-- The conclusion of `pieceExcessLower` at one scale. -/
def PieceLowerProp (g : RoadGeometry f) (n : ℕ+) (K CK : ℕ) (C₁ : Set Plane) (cs Ck : ℝ) : Prop :=
  ∀ ω : Config, ∀ {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (i j : ℕ), i < j → j < γ.support.length →
    (K : ℝ) / 2 ≤ abDist g n (γ.support.getD i s₀) (γ.support.getD j s₀) →
    abDist g n (γ.support.getD i s₀) (γ.support.getD j s₀) ≤ 2 * (K : ℝ) →
    (∀ k, i ≤ k → k ≤ j → abDist g n (γ.support.getD i s₀) (γ.support.getD k s₀) ≤ 3 * (K : ℝ)) →
    -(Ck * (n : ℝ)) ≤ segmentExcess f.h n ω γ i j ∧
    (¬ IsMarkedCell g n CK (cellOf g n (γ.support.getD i s₀)) ω →
      -((n : ℝ) ^ (9 / 10 : ℝ)) ≤ segmentExcess f.h n ω γ i j ∧
      ((1 / (n : ℝ)) • (toPlane (γ.support.getD j s₀) - toPlane (γ.support.getD i s₀)) ∉ interior C₁
      →
        cs * (n : ℝ) ≤ segmentExcess f.h n ω γ i j))

/-- The conclusion of `ordered_part` after the choice of `Crem`. -/
def OrderedProp (s θ θ' K B₀ Crem : ℝ) : Prop :=
  ∀ (m' : ℕ) (P : ℕ → Fin 2 → ℝ),
      (∀ i < m', K / 2 ≤ ‖P (i + 1) - P i‖ ∧ ‖P (i + 1) - P i‖ ≤ 2 * K) →
      ∀ bad : Finset ℕ, bad ⊆ Finset.range m' →
      (∀ i < m', i ∉ bad → P (i + 1) - P i ∈ coneAB s θ') →
      ∃ R : Finset ℕ, bad ⊆ R ∧ R ⊆ Finset.range m' ∧ (R.card : ℝ) ≤ Crem * (bad.card : ℝ) ∧
        ∀ (Pend : Fin 2 → ℝ) (Cq : ℕ → ℤ × ℤ), ‖P 0‖ ≤ 3 * K → ‖P m' - Pend‖ ≤ 3 * K →
          (∀ i < m', ‖cellCoord (Cq i) - P i‖ ≤ B₀) →
          (∀ i ∈ Finset.range m' \ R, ∀ j ∈ Finset.range m' \ R, i < j → ∀ r : Fin 2,
              -(30 * K + 6 * B₀) ≤ (Einvm s θ *ᵥ (cellCoord (Cq j) - cellCoord (Cq i))) r) ∧
          (∀ i ∈ Finset.range m' \ R, ∀ r : Fin 2,
              -(30 * K + 6 * B₀) ≤ (Einvm s θ *ᵥ cellCoord (Cq i)) r ∧
              (Einvm s θ *ᵥ cellCoord (Cq i)) r ≤ (Einvm s θ *ᵥ Pend) r + (30 * K + 6 * B₀)) ∧
          (∀ z : ℤ × ℤ, (((Finset.range m' \ R).filter (fun i => Cq i = z)).card : ℝ) ≤
              1 + 16 * (6 * K + 6 * B₀) / K)

theorem ordered_prop {s θ θ' K B₀ : ℝ} (hs0 : 0 ≤ s) (hs : s < 1 / 4) (hθ' : 0 < θ') (hθθ' : θ' < θ)
    (hθ : θ ≤ 1 / 2) (hK : 1 ≤ K) (hB₀ : 0 ≤ B₀) :
    ∃ Crem : ℝ, 0 ≤ Crem ∧ OrderedProp s θ θ' K B₀ Crem :=
  ordered_part hs0 hs hθ' hθθ' hθ hK hB₀

/-- The plane cone of vectors whose `(A,B)` coordinates are in the cone of margin `θ'`. -/
def coneSet (g : RoadGeometry f) (θ' : ℝ) : Set Plane :=
  {z : Plane | abCoord g z ∈ coneAB (g.s : ℝ) θ'}

/-- The displacement (in scaled plane coordinates) of the piece from the cut `c i` to the cut `c
(i+1)`.
-/
noncomputable def pieceDisp (_g : RoadGeometry f) (n : ℕ+) {z : ℤ × ℤ} (γ : grid.Walk 0 z) (c : ℕ →
ℕ) (i : ℕ) :
    Plane :=
  (1 / (n : ℝ)) • (toPlane (γ.support.getD (c (i + 1)) 0) - toPlane (γ.support.getD (c i) 0))

open Classical in
/-- The bad pieces: those whose displacement is not in the interior of the cone. -/
noncomputable def badSet (g : RoadGeometry f) (n : ℕ+) (θ' : ℝ) {z : ℤ × ℤ} (γ : grid.Walk 0 z) (c :
ℕ → ℕ)
    (m' : ℕ) : Finset ℕ :=
  (Finset.range m').filter (fun i => pieceDisp g n γ c i ∉ interior (coneSet g θ'))

end AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux
