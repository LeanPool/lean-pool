/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.UnmarkedPieceCostAux

/-!
# The metric lower estimate of a piece in an unmarked cell

Source: Part V, Section 8.3: "In a cell without a mark, every subwalk under consideration satisfies
the metric lower estimate with error
`e_n = n^ξ + 2 μ_max`, by trimming its partial ends." Deterministic and for every world. If the cell
`z₀` is not marked
(`¬ IsMarkedCell`: no vertex pair `x, y` of its enlargement has a confined walk of cost `< μ(y - x)
- n^ξ`) and all the vertices of the
part `γ[i, j]` of a walk lie in the enlargement (`inWindow`), then `γ[i, j]` is itself a confined
walk from its start to its end, so its cost
is at least `μ(γ_j - γ_i) - n^ξ`. (The paper's marks are continuous, hence the trimming and the
extra `2 μ_max`; with vertex marks
(`Core/Marks.lean`) no trimming is needed and `e_n = n^ξ`, a stronger bound.) The restricted passage
time is at most the cost of
the part: `restrictedPassage_le_walkCost` (`Core/Access.lean`) for the walk `(γ.drop i).take (j -
i)`. Used by `fineIncrements` and
`pieceExcessLower`. No dependencies.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

/-- A part of a walk inside the enlargement of an unmarked cell costs at least `μ(displacement) -
n^{9/10}` (Part V, Section 8.3).
-/
theorem unmarkedPieceCost (μ : PlaneNorm) (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (CK : ℕ)
  (z₀ : ℤ × ℤ)
    (ω : Config) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (i j : ℕ) (hij : i ≤ j) (hj : j <
      γ.support.length)
    (hun : ¬ IsMarkedCell g n CK z₀ ω)
    (hwin : ∀ k, i ≤ k → k ≤ j → inWindow g n CK z₀ (γ.support.getD k s₀)) :
    μ.val (toPlane (γ.support.getD j s₀) - toPlane (γ.support.getD i s₀)) - (n : ℝ) ^ (9 / 10 : ℝ) ≤
      segmentCost ω γ i j := by
  obtain ⟨γ', hs, hd⟩ := UnmarkedPieceCostAux.slice_exists γ i j hij hj
  have hw : ∀ v ∈ γ'.support, inWindow g n CK z₀ v := by
    intro v hv
    obtain ⟨k, hk1, hk2, rfl⟩ := UnmarkedPieceCostAux.mem_of_support_eq γ γ' i j hij hj hs v hv
    exact hwin k hk1 hk2
  have hrest := restrictedPassage_le_walkCost (ω :=
    ω) γ' (UnmarkedPieceCostAux.darts_mem_of_support g n CK z₀ γ' hw)
  have hxy : ¬ restrictedPassage ω (windowEdges g n CK z₀) (γ.support.getD i s₀) (γ.support.getD j
    s₀) <
      ENNReal.ofReal
        (μ.val (toPlane (γ.support.getD j s₀) - toPlane (γ.support.getD i s₀)) -
          (n : ℝ) ^ (9 / 10 : ℝ)) :=
    fun h => hun ⟨_, _, hwin i le_rfl hij, hwin j hij le_rfl, h⟩
  have h1 := le_trans (not_lt.1 hxy) hrest
  rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal,
    UnmarkedPieceCostAux.walkCost_eq_segmentCost ω γ i j γ' hd] at h1
  exact h1

end AhlbergHoffman.Strict.Improvement
