/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionFinalAuxData
import Mathlib.Tactic

/-!
# One regular piece for `extraction_final`

`step_regular`: a piece whose two cuts are on `B`-walls, with the band, drawdown and progress of a
regular piece, has wall
indices `⌊ξ₁ + ½⌋` at its cuts differing by `q'` with `1 ≤ q' ≤ ⌈2K⌉ + 3`, its row centers are
within `3` of the cuts and in the
windows of the marks, and the sum of its `q'` links is at most `β` times its cost with the centers
as data.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.ExtractionFinalAux

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The wall index of a vertex: `⌊ξ₁ + ½⌋`. -/
noncomputable def wallIdx (g : RoadGeometry f) (n : ℕ+) (v : ℤ × ℤ) : ℤ := ⌊abPos g n v 0 + 1 / 2⌋

/-- The wall index of a vertex occurrence of the `B`-wall `W_j` is `j`. -/
theorem floor_eq_wall {π : RoadPair P g n} {x : World π.U (Bool × ℤ)} (hWall : WallFact π x) {j u :
  ℤ}
    {v : ℤ × ℤ} (hu : (copyWalk π (gridRoad g n 0 (true, j)) x).val.1 u = v) : wallIdx g n v =
        j := by
  have h := hWall j u
  rw [hu] at h
  have hs := WallSplitIndicesAux.s_lt_real g
  have hs0 := WallSplitIndicesAux.s_pos_real g
  rw [abs_le] at h
  unfold wallIdx
  rw [Int.floor_eq_iff]
  constructor <;> linarith [h.1, h.2]

theorem step_regular {ϱ : ℝ} {K Hw : ℕ} {π : RoadPair P g n} {x : World π.U (Bool × ℤ)}
    (hPiece : PieceFact π x ϱ K Hw) (hWall : WallFact π x)
    {s₁ : ℤ × ℤ} (γ : grid.Walk 0 s₁) (c c' tp tp' : ℕ) (ℓ ℓ' : Bool × ℤ) (u u' kk : ℤ)
    (hℓ : ℓ.1 = true) (hℓ' : ℓ'.1 = true) (hcc : c < c') (hc' : c' < γ.support.length)
    (hu : (copyWalk π (gridRoad g n 0 ℓ) x).val.1 u = γ.support.getD c 0)
    (hu' : (copyWalk π (gridRoad g n 0 ℓ') x).val.1 u' = γ.support.getD c' 0)
    (hband : ∀ k, c ≤ k → k ≤ c' → |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 1 -
      rowHeight g kk| ≤
      bandWidth g / 2)
    (hdraw : ∀ k k', c ≤ k → k ≤ k' → k' ≤ c' →
      abPos g n (γ.support.getD k 0) 0 - 4 * ϱ ≤ abPos g n (γ.support.getD k' 0) 0)
    (hprog : (K : ℝ) - 2 * (Hw : ℝ) ≤ abPos g n (γ.support.getD c' 0) 0 - abPos g n (γ.support.getD
      c 0) 0)
    (hdisp : abDist g n (γ.support.getD c 0) (γ.support.getD c' 0) ≤ 2 * (K : ℝ))
    (htp : abDist g n (γ.support.getD c 0) (γ.support.getD tp 0) < (Hw : ℝ) + 1)
    (htp' : abDist g n (γ.support.getD c' 0) (γ.support.getD tp' 0) < (Hw : ℝ) + 1) :
    ∃ q' : ℕ, ℓ = (true, wallIdx g n (γ.support.getD c 0)) ∧ ℓ' = (true,
      wallIdx g n (γ.support.getD c' 0)) ∧
      wallIdx g n (γ.support.getD c' 0) = wallIdx g n (γ.support.getD c 0) + (q' : ℤ) ∧ 1 ≤ q' ∧
      q' ≤ ⌈2 * (K : ℝ)⌉₊ + 3 ∧
      |(copyWalk π (gridRoad g n 0 ℓ) x).val.2 (wallCenter π 0 (wallIdx g n (γ.support.getD c 0)) kk
        x) -
          (copyWalk π (gridRoad g n 0 ℓ) x).val.2 (u : ℝ)| ≤ 3 ∧
      |(copyWalk π (gridRoad g n 0 ℓ') x).val.2 (wallCenter π 0 (wallIdx g n (γ.support.getD c' 0))
        kk x) -
          (copyWalk π (gridRoad g n 0 ℓ') x).val.2 (u' : ℝ)| ≤ 3 ∧
      wallCenter π 0 (wallIdx g n (γ.support.getD c 0)) kk x ∈
        occurrenceWindow π Hw (cellOf g n (γ.support.getD tp 0)) ℓ x ∧
      wallCenter π 0 (wallIdx g n (γ.support.getD c' 0)) kk x ∈
        occurrenceWindow π Hw (cellOf g n (γ.support.getD tp' 0)) ℓ' x ∧
      (∑ ν ∈ Finset.range q', link π 0 (wallIdx g n (γ.support.getD c 0) + (ν : ℤ)) kk x) ≤
        ((π.value * pieceCost π γ c c' ℓ ℓ' x (u : ℝ) (u' : ℝ)
          (wallCenter π 0 (wallIdx g n (γ.support.getD c 0)) kk x)
          (wallCenter π 0 (wallIdx g n (γ.support.getD c' 0)) kk x) : ℝ) : EReal) := by
  obtain ⟨b, j⟩ := ℓ
  obtain ⟨b', j'⟩ := ℓ'
  simp only at hℓ hℓ'
  subst hℓ hℓ'
  have e1 := floor_eq_wall hWall hu
  have e2 := floor_eq_wall hWall hu'
  obtain ⟨q', hv', hq1, hq2, hc1, hc2, hw1, hw2, hl⟩ :=
    hPiece γ c c' tp tp' j j' u u' kk hcc hc' hu hu' hband hdraw hprog hdisp htp htp'
  rw [e1, e2]
  exact ⟨q', rfl, rfl, hv', hq1, hq2, hc1, hc2, hw1, hw2, hl⟩

end AhlbergHoffman.Strict.Improvement.ExtractionFinalAux
