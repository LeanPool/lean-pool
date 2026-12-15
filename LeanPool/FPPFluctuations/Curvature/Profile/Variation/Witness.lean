/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Counting
public import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Pieces
import LeanPool.FPPFluctuations.Curvature.Profile.Variation.Budget
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.WalksAPI

/-! A crossing with excessive variation supplies a disjoint witness indexed by its height
increments.
-/

@[expose] public section

open CurvatureVariance FPPLattice SimpleGraph
open scoped NNReal BigOperators

namespace FPPCurvature

/-- Height at each cut, obtained by summing the preceding increments. -/
def variationHeightAt {m : ℕ} (u : VariationHeightIndex m) : ℕ → ℤ :=
  Nat.rec u.1.val (fun j v => v + if hj : j < m then u.2 ⟨j, hj⟩ else 0)

/-- Distance to the next cut, with zero assigned at the final cut. -/
def variationColumnStep {m : ℕ} (cut : ℕ → ℤ) (i : Fin (m + 1)) : ℝ :=
  Fin.lastCases 0 (fun j : Fin m => (cut (j + 1) : ℝ) - cut j) i

/-- Sequence of walk cells specified by the cuts and accumulated height indices. -/
noncomputable def variationCells (μ : PtNorm 1) (t l h : ℝ) {m : ℕ} (cut : ℕ → ℤ)
    (u : VariationHeightIndex m) (i : Fin (m + 1)) : Set VariationWalk :=
  variationCell μ t l (cut i) (h + (variationHeightAt u i : ℝ) * scaleW μ l t)
    (variationColumnStep cut i)

theorem variation_crossing_witness (μ : PtNorm 1) (t l h c B : ℝ) (ω : Config 1)
    {m : ℕ} (hm : 1 ≤ m) (cut : ℕ → ℤ) (hc : 0 < c)
    (hq : 0 < scaleR μ l t) (hw : 0 < scaleW μ l t)
    {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (hpath : π.IsPath)
    (hx : x.1 = cut 0) (hy : y.1 = cut m)
    (hcut : ∀ j < m, cut j < cut (j + 1))
    (hstart : |lineOffset t h x| ≤ (2 * (m : ℝ) ^ 2) * scaleW μ l t)
    (hcost : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ 2 * m * scaleR μ l t)
    (hbad : B * m < ∑ j ∈ Finset.range m,
      (|((⌊lineOffset t h (π.getVert (firstHitIndex π (cut (j + 1)))) / scaleW μ l t⌋ -
         ⌊lineOffset t h (π.getVert (firstHitIndex π (cut j))) / scaleW μ l t⌋ : ℤ) : ℝ)| +
        max 0 (-(segmentCost ω π (firstHitIndex π (cut j)) (firstHitIndex π (cut (j + 1))) -
          tangentLine μ t (deriv (slopeCost μ) t)
            (π.getVert (firstHitIndex π (cut (j + 1))) -
              π.getVert (firstHitIndex π (cut j))))) / scaleR μ l t)) :
    ∃ (u : VariationHeightIndex m) (p : Fin (m + 1) → VariationWalk),
      (∀ i, p i ∈ variationCells μ t l h cut u i) ∧
      Pairwise (fun i j => List.Disjoint (p i).2.2.edges (p j).2.2.edges) ∧
      min 1 c / 3 * (B * m + ∑ j : Fin m, |((u.2 j : ℤ) : ℝ)|) -
        (2 * (c + 2) / 3) * m ≤
        ∑ i, variationScore μ t l c (p i) (walkCost ω (p i).2.2 : ℝ) := by
  let J (i : Fin (m + 1)) := firstHitIndex π (cut i)
  have hJ : Monotone J := variation_firstHit_mono π cut hx hy hcut
  have hcut' : StrictMono (fun i : Fin (m + 1) => cut i) :=
    Fin.strictMono_iff_lt_succ.mpr fun i => hcut i i.isLt
  have hspec (i : Fin (m + 1)) := firstHitIndex_spec π (cut i)
    (hx.symm ▸ hcut'.monotone (Fin.zero_le i))
    (hy.symm ▸ hcut'.monotone (Fin.le_last i))
  have hJ₀ : J 0 = 0 := by
    change firstHitIndex π (cut 0) = 0
    rw [← hx, variation_firstHit_start]
  let q := scaleR μ l t
  let w := scaleW μ l t
  let z (j : ℕ) := π.getVert (firstHitIndex π (cut j))
  let f (j : ℕ) := lineOffset t h (z j)
  let A (j : ℕ) :=
    segmentCost ω π (firstHitIndex π (cut j)) (firstHitIndex π (cut (j + 1))) -
      tangentLine μ t (deriv (slopeCost μ) t) (z (j + 1) - z j)
  let tail := reducedCost μ t (deriv (slopeCost μ) t) ω (π.drop (J (Fin.last m)))
  let H (j : ℕ) := ⌊f j / w⌋
  have hz : z 0 = x := by
    change π.getVert (J 0) = x
    rw [hJ₀, Walk.getVert_zero]
  let u : VariationHeightIndex m := ⟨⟨H 0, variation_initial_height hm hw (by
    change |lineOffset t h (z 0)| ≤ _
    rwa [hz])⟩, fun j => H (j + 1) - H j⟩
  have hu (j : ℕ) (hj : j ≤ m) : variationHeightAt u j = H j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j < m := by omega
      change variationHeightAt u j + (if hk : j < m then u.2 ⟨j, hk⟩ else 0) = H (j + 1)
      rw [dite_eq_left hj', ih (by omega)]
      dsimp only [u]
      ring
  let p := variationPieces π J hJ
  refine ⟨u, p, ?_, variation_pieces_disjoint hpath J hJ (hspec _).1, ?_⟩
  · intro i
    unfold variationCells
    rw [hu i (by omega)]
    exact variation_pieces_cell μ t l h π J hJ (fun i => cut i) hy (fun i => (hspec i).2.1) hw i
  have hsum : (∑ j ∈ Finset.range m, A j) + tail ≤ 2 * m * q := by
    have Hsum := variation_reducedCost_segments μ t (deriv (slopeCost μ) t) ω π J hJ₀ hJ
    simp only [reducedCost, variation_cost_segment] at Hsum
    have E : (∑ j : Fin m, A j) + tail = reducedCost μ t (deriv (slopeCost μ) t) ω π :=
      Hsum
    rw [Fin.sum_univ_eq_sum_range] at E
    exact E.trans_le hcost
  have hbudget := variation_score_budget f A tail hq hw hc hsum hbad
  rw [← Fin.sum_univ_eq_sum_range (fun j => |((H (j + 1) - H j : ℤ) : ℝ)|),
    ← Fin.sum_univ_eq_sum_range (fun j => max 0 (-A j / q + c * |f (j + 1) - f j| / w))]
    at hbudget
  refine hbudget.trans ?_
  rw [Fin.sum_univ_castSucc]
  exact add_le_add
    (Finset.sum_le_sum fun j _ => (variation_piece_score μ t l h c ω π J hJ j).ge)
    (variation_tail_score μ t l c ω π J hJ hc hw)

end FPPCurvature
