/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutExcessLocalAuxGeometry
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking

/-! # Assembly of cut-control locality and deterministic wall selection -/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal
open AhlbergHoffman.Strict.Improvement.WindowQuantitiesLocal

namespace AhlbergHoffman.Strict.Improvement.CutExcessLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- A tracked candidate has the same control after resampling outside the box. -/
theorem candidate_eq (hn : 2 * latticeConstant g ≤ (n : ℝ)) (π : RoadPair P g n)
    (ap : AccessParams) (r₀ : ℕ) (hH : ap.H = 4 * (ap.m + 2))
    (hK : 20 * (ap.H + r₀ + 10) < ap.K) (b : ℤ × ℤ) (face : Face) (j : ℕ) (hj : j ≤ ap.m)
    (x y : World π.U (Bool × ℤ))
    (hx : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π (gridRoad g n 0 (candidateWall b
      face j)) x) u -
      (1 / (n : ℝ)) • toPlane (gridRoad g n 0 (candidateWall b face j)).shift -
      (copyWalk π (gridRoad g n 0 (candidateWall b face j)) x).val.2 u •
        copyDirection g (gridRoad g n 0 (candidateWall b face j)))‖ ≤ (g.s : ℝ) / 1000) :
    candidateControl π ap b face
      (mergeWorld (observationRegion g n (4 * ap.K + ap.rObs + ap.H + r₀ + 12) b) x y) j =
      candidateControl π ap b face x j := by
  have hnonneg : 0 ≤ latticeConstant g := le_trans (norm_nonneg _) (le_max_left _ _)
  have hn' : latticeConstant g ≤ (n : ℝ) := by linarith
  let lo : ℝ := (longitudinal (candidateWall b face j).1 b : ℝ) - ap.H - 6
  let hi : ℝ := (longitudinal (candidateWall b face j).1 b : ℝ) + ap.H + 6
  have hT := tube_subset hn ap hH hK b face j hj
  obtain ⟨κ, hκ⟩ := copyWalk_windowAgree hn' π (gridRoad g n 0 (candidateWall b face j))
    (A := lo - 1) (B := hi + 1 + 1) (by dsimp [lo, hi]; linarith [(Nat.cast_nonneg ap.H : (0 : ℝ) ≤
      ap.H)])
    x (mergeWorld (observationRegion g n (4 * ap.K + ap.rObs + ap.H + r₀ + 12) b) x y) hx
  rw [mergeWorld_mergeWorld_of_subset hT] at hκ
  have hs := suprema_eq π (gridRoad g n 0 (candidateWall b face j))
    (lo := lo) (hi := hi) (gauge_subset hn ap hH hK b face j hj) x y hκ
  unfold candidateControl cutControl
  congr 1
  · apply iSup_congr
    intro z
    apply iSup_congr
    intro hz
    rw [wallBound_eq π ap.S ap.rObs z _ (observation_subset ap r₀ b z hz)]
  · rw [show occurrenceWindow π ap.H b (candidateWall b face j)
        (mergeWorld (observationRegion g n (4 * ap.K + ap.rObs + ap.H + r₀ + 12) b) x y) =
        {u | (copyWalk π (gridRoad g n 0 (candidateWall b face j))
          (mergeWorld (observationRegion g n (4 * ap.K + ap.rObs + ap.H + r₀ + 12) b) x y)).val.2 u
              ∈
            Icc lo hi} from rfl,
      show occurrenceWindow π ap.H b (candidateWall b face j) x =
        {u | (copyWalk π (gridRoad g n 0 (candidateWall b face j)) x).val.2 u ∈ Icc lo hi} from rfl,
      hs.1, hs.2]

/-- Candidate-wise equality preserves the least minimizing index and the four-face excess. -/
theorem selection_eq (π : RoadPair P g n) (ap : AccessParams) (b : ℤ × ℤ)
    (x x' : World π.U (Bool × ℤ))
    (h : ∀ face : Face, ∀ j ∈ candidateIndices ap.m,
      candidateControl π ap b face x' j = candidateControl π ap b face x j) :
    (∀ face : Face, selectedWall π ap b face x' = selectedWall π ap b face x) ∧
      cutExcess π ap b x' = cutExcess π ap b x := by
  constructor
  · intro face
    have hset : {j | j ∈ candidateIndices ap.m ∧
        ∀ j' ∈ candidateIndices ap.m, candidateControl π ap b face x' j ≤ candidateControl π ap b
          face x' j'} =
        {j | j ∈ candidateIndices ap.m ∧
        ∀ j' ∈ candidateIndices ap.m, candidateControl π ap b face x j ≤ candidateControl π ap b
          face x j'} := by
      ext j
      constructor <;> rintro ⟨hj, hmin⟩ <;> refine ⟨hj, fun j' hj' => ?_⟩
      · simpa only [h face j hj, h face j' hj'] using hmin j' hj'
      · simpa only [h face j hj, h face j' hj'] using hmin j' hj'
    unfold selectedWall selectedIndex
    rw [hset]
  · unfold cutExcess
    exact iSup_congr fun face => iInf_congr fun j => iInf_congr fun hj => h face j hj

end AhlbergHoffman.Strict.Improvement.CutExcessLocalAux
