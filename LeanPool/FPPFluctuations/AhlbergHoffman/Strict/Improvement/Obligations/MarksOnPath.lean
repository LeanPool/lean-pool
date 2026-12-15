/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarksOnPathAux

/-!
# The exit marks of a simple path: count, cells, visiting walk

Source: Part V, Section 8.3: "By the deterministic length bound in `(links:long-path)`, the cell
lists of the coarse starts and of the
fine starts can each be visited from the origin in at most `A N` index steps for fixed `A`. Full
exits of radius `K` or `ϱ` use at least a
constant times that radius times `n` in microscopic length, and consecutive starting cells are
within a fixed multiple of the exit radius
plus the bounded cut offset and two cell diameters. [...] Simplicity of `γ` bounds the number of
starts per cell by `C n²`: coarse cuts
are distinct vertex occurrences; successive full fine exits are separated by `ϱ`, so at most one
lies inside every one traversed
microscopic edge for large `n`. The number of microscopic edges meeting a cell is `O(n²)`."
Deterministic, for every geometry `g` (the constants depend on `g` only through the step size `M =
max |ξ(unit step)|_∞` and the extent of a
cell, and are used only after `g` in the sequences `ε_n`; no uniformity is needed). For a radius `ρ
> 0` (`ϱ` or `K`) and a simple path `γ`
from `0` with exit marks `m 0 = 0 < m 1 < … < m r` (`exitMark g n ρ γ`, the last mark `r` given by
`exitMark … (r+1) = none`; both `r` and `m`
are defined by hypotheses), for `n` at least a threshold: (i) the number of marks `r ≤ C₁ |γ| / n`
(each exit uses at least `ρ n / M` edges);
(ii) at most `C₂ n²` marks lie in any one unit cell (the marks are distinct vertices, `γ` a path,
and a cell contains at most `C₂ n²` lattice
vertices); (iii) there is a lattice walk `β` of the cell lattice from the origin, with at most `C₃
(r + 1)` steps, whose support contains the
cell of every mark (consecutive marks are within `ρ + 2` in each coordinate of `(A,B)`, since the
vertex before the exit is at distance `< ρ`
and a step moves `≤ M/n ≤ 1`; the cell of mark `0` is the origin). With the event `maxMarkedCells ≤
…` of `markedCells_sparse` this
bounds the number of marks in marked cells by `C₂ n² maxMarkedCells g n C_K ω (C₃ (r+1))`. Used by
`fineIncrements` and
`retainedCost` (via `extraction_pathwise`). No dependencies.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

/-- Number of marks, marks per cell and the cell walk visiting all mark cells, for a simple path
(Part V, Section 8.3).
-/
theorem marksOnPath (μ : PlaneNorm) (f : FlatFace μ) (g : RoadGeometry f) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C₁ C₂ : ℝ, ∃ C₃ : ℕ, ∃ N₀ : ℕ+, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ n : ℕ+, N₀ ≤ n → ∀ (y : ℤ × ℤ) (γ : grid.Walk 0 y), γ.IsPath →
        ∀ (r : ℕ) (m : ℕ → ℕ), (∀ i, i ≤ r → exitMark g n ρ γ i = some (m i)) →
          exitMark g n ρ γ (r + 1) = none →
          (r : ℝ) ≤ C₁ * (γ.length : ℝ) / (n : ℝ) ∧
          (∀ z₀ : ℤ × ℤ, (((Finset.range (r + 1)).filter
              fun i => cellOf g n (γ.support.getD (m i) 0) = z₀).card : ℝ) ≤ C₂ * (n : ℝ) ^ 2) ∧
          ∃ (y' : ℤ × ℤ) (β : grid.Walk 0 y'), β.length ≤ C₃ * (r + 1) ∧
            ∀ i, i ≤ r → cellOf g n (γ.support.getD (m i) 0) ∈ β.support := by
  refine ⟨MarksOnPathAux.stepConst g / ρ, MarksOnPathAux.cellConst g,
    2 * ⌈ρ + MarksOnPathAux.stepConst g + 1⌉₊, 1, ?_, MarksOnPathAux.cellConst_pos g, ?_⟩
  · have := MarksOnPathAux.stepConst_pos g
    positivity
  · intro n _ y γ hγ r m hm _
    exact ⟨MarksOnPathAux.mark_count_le g n ρ γ hρ hm, MarksOnPathAux.marks_per_cell_le g n ρ γ hm
      hγ,
      MarksOnPathAux.exists_cell_walk g n ρ γ hρ hm⟩

end AhlbergHoffman.Strict.Improvement
