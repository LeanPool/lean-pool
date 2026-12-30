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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallStrip
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallStepAux

/-!
# The induction step of the split at successive `B`-walls: the first meeting with the next wall

Source: Part V, Section 8.3: "Split the piece at successive first meetings of the next `B`-wall. At
each intermediate meeting, use one occurrence of that wall for both adjoining subpaths. Planarity
forces
a meeting before passage beyond that wall's far padded side, and the drawdown bound for every
submotion supplies the backward allowance."
Almost surely in the world. Let `γ[i₀, c']` be a part of a lattice walk starting at a vertex
occurrence `a₀` of the wall `W_w` and ending at a vertex occurrence `a'` of a wall `W_{w'}` with `w
+ 2 ≤ w'`
(so the end is to the right of the strip of `W_{w+1}`), staying within `b_band/2` of the row
`y_{kk}` and with the first `(A,B)` coordinate never falling by more than `4ϱ`. Then there are an
index `j₁`,
`i₀ < j₁ < c'`, and an occurrence `b` of `W_{w+1}` with `γ(j₁) = W_{w+1}(b)` (the first vertex of
the part on `W_{w+1}`), such that the slice `γ[i₀, j₁]` satisfies the conditions of an admissible
crossing between `W_w` and `W_{w+1}` at row `kk`: band `≤ b_band`, range `w d - b_back ≤ u ≤ (w+1) d
+ b_back`, drawdown `≤ b_back` (Part V, Section 8.1).
Proof: by `wallStrip` the walls are `ρ' = 2r + ε`-strips, `ρ' < 1/2`; the part from `i₀` (left of
the strip of `W_{w+1}`) to `c'` (right of it) stays in the open slab `|y - y_{kk}| < b_band`, so it
meets
`W_{w+1}` at a vertex by `wall_crossing`; take the first such vertex `j₁` (not `c'`: the walls are
`≥ 1 - 2ρ'` apart); the initial segment up to `j₁ - 1` is not right of the strip (otherwise it
already meets the
wall by `wall_crossing`), which is the right bound `ξ₁ ≤ w + 1 + ρ'`; the left bound is the drawdown
from the start, `ξ₁(γ_{i₀}) ≥ w - ρ'`, `2r + 4dϱ < b_back`. Uses `wall_crossing`, `wallStrip`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The first meeting with the next `B`-wall ends an admissible slice (Part V, Section 8.3). -/
theorem wallStep
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (ϱ : ℝ) (K H : ℕ)
    (hϱ : 0 < ϱ) (_hH : 12 * ϱ < (H : ℝ)) (_hK : 20 * H < K)
    (_hϱσ : ϱ < rowSpacing g / 100) (_hϱb : 2 * (1 + (g.s : ℝ)) * ϱ < bandWidth g / 10)
    (hϱback : 2 * ((g.s : ℝ) / 1000) + 4 * (1 - (g.s : ℝ) ^ 2) * ϱ < backAllowance g) :
    ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n,
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
        ∀ {s₁ : ℤ × ℤ} (γ : grid.Walk 0 s₁) (i₀ c' : ℕ) (w w' a₀ a' kk : ℤ), i₀ < c' →
          c' < γ.support.length →
          (copyWalk π (gridRoad g n 0 (true, w)) x).val.1 a₀ = γ.support.getD i₀ 0 →
          (copyWalk π (gridRoad g n 0 (true, w')) x).val.1 a' = γ.support.getD c' 0 → w + 2 ≤ w' →
          (∀ k, i₀ ≤ k → k ≤ c' →
          |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 1 - rowHeight g kk| ≤
            bandWidth g / 2) →
          (∀ k k', i₀ ≤ k → k ≤ k' → k' ≤ c' →
            abPos g n (γ.support.getD k 0) 0 - 4 * ϱ ≤ abPos g n (γ.support.getD k' 0) 0) →
          ∃ (j₁ : ℕ) (b : ℤ), i₀ < j₁ ∧ j₁ < c' ∧
            (copyWalk π (gridRoad g n 0 (true, w + 1)) x).val.1 b = γ.support.getD j₁ 0 ∧
            (∀ k, i₀ ≤ k → k ≤ j₁ →
              |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 1 - rowHeight g kk| ≤
                bandWidth g ∧
              ((w : ℤ) : ℝ) * (1 - (g.s : ℝ) ^ 2) - backAllowance g ≤ uyCoord g ((1 / (n : ℝ)) •
                toPlane (γ.support.getD k 0)) 0 ∧
              uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 0 ≤ (((w : ℤ) : ℝ) + 1) * (1
                - (g.s : ℝ) ^ 2) + backAllowance g) ∧
            (∀ k k', i₀ ≤ k → k ≤ k' → k' ≤ j₁ →
              uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 0 - backAllowance g ≤
                uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k' 0)) 0) := by
  obtain ⟨ε, hε, hεback⟩ : ∃ ε : ℝ, 0 < ε ∧
      2 * ((g.s : ℝ) / 1000) + ε + 4 * (1 - (g.s : ℝ) ^ 2) * ϱ < backAllowance g :=
    ⟨(backAllowance g - (2 * ((g.s : ℝ) / 1000) + 4 * (1 - (g.s : ℝ) ^ 2) * ϱ)) / 2,
      by linarith, by linarith⟩
  obtain ⟨q, N, hstrip⟩ := wallStrip P F hPF p hp hMoment hAtom μ hμ f g ε hε
  refine ⟨q, N, fun n hqn hNn π => ?_⟩
  let := worldMeasurableSpace π.U (Bool × ℤ)
  filter_upwards [hstrip n hqn hNn π] with x hx
  intro s₁ γ i₀ c' w w' a₀ a' kk hic hc ha₀ ha' hw hband hdraw
  exact WallStepAux.core g n ϱ ε hϱ hε hεback
    (fun j => copyWalk π (gridRoad g n 0 (true, j)) x) hx γ i₀ c' w w' a₀ a' kk hic hc ha₀ ha' hw
    hband hdraw

end AhlbergHoffman.Strict.Improvement
