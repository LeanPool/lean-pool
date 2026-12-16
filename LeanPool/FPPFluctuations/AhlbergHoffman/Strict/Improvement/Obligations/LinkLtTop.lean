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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLtTopAux

/-!
# The list of admissible crossings is nonempty

Source: Part V, (8.2) and Section 8.1 ("The list is nonempty for large `n`. Approximate the
horizontal center line by a
nearest-neighbor staircase within `O(1/n)` in scaled coordinates. Follow the coordinatewise floors
of the microscopic
line in order of change, resolving a simultaneous crossing by the two successive coordinate steps in
a fixed order. Its
longitudinal drawdown is `O(1/n)`. Run it from strictly to the left of the first wall strip to
strictly to the right of
the second. Stop at its first vertex on the right wall and start at its last vertex on the left wall
before that. These
visits exist by planar separation. The resulting word meets the band and longitudinal bounds for
large `n` since
`2r < b_back`.").

For `n` at least a threshold depending only on the geometry `g`, for every pair, every phase `φ ∈ ℝ`
(the phase does not
enter the crossing conditions, only the labels of the cuts), every column `j` and row `k`, almost
surely in the world
(the tracking of the two prepared walls holds almost surely) there is an admissible crossing, i.e.
`link < ⊤`.
The threshold covers the rounding of the wall origins (`latticeFloor`, error `O(K_lat/n)`), the
staircase error and the
margin `2r < b_back = s/20`, `r = s/1000`; none of these depends on `φ, j, k` or on the pair.
Uses `prepare_law` (to transfer the almost sure tracking of the roads to the prepared copies),
`planarCrossing`
(the planar separation).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- For large `n`, almost surely there is an admissible crossing between the walls `W_j, W_{j+1}` at
row `k`, so
`X_{j,k} < ⊤` (Part V, (8.2) and Section 8.1). -/
theorem link_lt_top
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) :
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ (φ : ℝ) (j k : ℤ),
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), link π φ j k x < ⊤ := by
  obtain ⟨R, hR, hword⟩ := LinkLtTopAux.horizontal_word g
  let C := ‖(LinkLtTopAux.coords g : Plane →L[ℝ] (Fin 2 → ℝ))‖
  have hC : 0 ≤ C := norm_nonneg _
  have hs := WallStripAux.s_pos_real g
  have hs' := WallStripAux.s_lt_real g
  have hr : 0 < (g.s : ℝ) / 1000 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge ((R + 2 * C) / ((g.s : ℝ) / 1000))
  refine ⟨⟨N + 1, Nat.succ_pos N⟩, ?_⟩
  intro n hn π φ j k
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hNn : (N : ℝ) ≤ n := by
    have h : N ≤ (n : ℕ) := by have := hn; change N + 1 ≤ (n : ℕ) at this; omega
    exact_mod_cast h
  have hscale : (R + 2 * C) / (n : ℝ) ≤ (g.s : ℝ) / 1000 := by
    apply (div_le_iff₀ hnpos).2
    simpa only [mul_comm] using (div_le_iff₀ hr).1 (hN.trans hNn)
  have hRscale : R / (n : ℝ) ≤ (g.s : ℝ) / 1000 :=
    (div_le_div_of_nonneg_right (by linarith : R ≤ R + 2 * C) hnpos.le).trans hscale
  have hround : 2 * C / (n : ℝ) ≤ (g.s : ℝ) / 1000 :=
    (div_le_div_of_nonneg_right (by linarith : 2 * C ≤ R + 2 * C) hnpos.le).trans hscale
  let L := (j : ℝ) * (1 - (g.s : ℝ)^2) - backAllowance g / 2
  let H := ((j : ℝ) + 1) * (1 - (g.s : ℝ)^2) + backAllowance g / 2
  have hLH : L ≤ H := by dsimp [L, H, backAllowance]; nlinarith
  obtain ⟨a, b, γ, hγ, hy, ha, hb⟩ := hword n L H (rowHeight g k) hLH
  have htrack0 := WallStripAux.copy_tracking P F hPF p hp hMoment hAtom μ hμ f g n π
    (gridRoad g n φ (true, j))
  have htrack1 := WallStripAux.copy_tracking P F hPF p hp hMoment hAtom μ hμ f g n π
    (gridRoad g n φ (true, j + 1))
  filter_upwards [htrack0, htrack1] with x hx0 hx1
  have hdir (l : ℤ) : copyDirection g (gridRoad g n φ (true, l)) = directionB g := by
    simp [copyDirection, gridRoad]
  simp only [hdir] at hx0 hx1
  obtain ⟨h0, hs0⟩ := LinkLtTopAux.tracked_wall g n j φ _ hround hx0
  obtain ⟨h1, hs1⟩ := LinkLtTopAux.tracked_wall g n (j + 1) φ _ hround hx1
  obtain ⟨i, i', δ, hδ⟩ := LinkLtTopAux.extract_crossing g n φ j k _ _ R hRscale
    h0 hs0 h1 hs1 a b γ hγ hy ha hb
  exact (link_le_linkCost π φ j k x i i' δ hδ).trans_lt (EReal.coe_lt_top _)

end AhlbergHoffman.Strict.Improvement
