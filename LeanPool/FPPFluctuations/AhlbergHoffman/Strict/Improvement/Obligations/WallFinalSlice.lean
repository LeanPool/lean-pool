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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallFinalSliceAux

/-!
# The final slice of the split: from a wall occurrence to the terminal cut on the next wall

Source: Part V, Section 8.3: "End the final subpath at the original terminal cut, even if it met
that wall earlier. Its overshoot is at most `2r + 4 d ϱ < b_back`, so the entire trailing portion is
retained." Almost surely in the world. Let `γ[i₀, c']` start at a vertex occurrence `a₀` of `W_w`
and end at the terminal cut, a vertex occurrence `a'` of `W_{w+1}`, stay within `b_band/2` of the
row
`y_{kk}` and never lose more than `4ϱ` in the first `(A,B)` coordinate. Then the slice satisfies the
conditions of an admissible crossing between `W_w` and `W_{w+1}` (band `≤ b_band`; range
`w d - b_back ≤ u ≤ (w+1) d + b_back`; drawdown `≤ b_back`). Proof: no planar separation; by
`wallStrip` the start has `ξ₁ ≥ w - ρ'` and the end `ξ₁ ≤ w + 1 + ρ'`, `ρ' = 2r + ε`; every vertex
has
`ξ₁ ≥ ξ₁(start) - 4ϱ` and `ξ₁ ≤ ξ₁(end) + 4ϱ`; `d (ρ' + 4ϱ) < b_back` by `2r + 4dϱ < b_back` for `ε`
small. Uses `wallStrip`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The final slice to the terminal cut is an admissible crossing (Part V, Section 8.3). -/
theorem wallFinalSlice
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (ϱ : ℝ) (K H : ℕ)
    (_hϱ : 0 < ϱ) (_hH : 12 * ϱ < (H : ℝ)) (_hK : 20 * H < K)
    (_hϱσ : ϱ < rowSpacing g / 100) (_hϱb : 2 * (1 + (g.s : ℝ)) * ϱ < bandWidth g / 10)
    (hϱback : 2 * ((g.s : ℝ) / 1000) + 4 * (1 - (g.s : ℝ) ^ 2) * ϱ < backAllowance g) :
    ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n,
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
        ∀ {s₁ : ℤ × ℤ} (γ : grid.Walk 0 s₁) (i₀ c' : ℕ) (w a₀ a' kk : ℤ), i₀ < c' →
          c' < γ.support.length →
          (copyWalk π (gridRoad g n 0 (true, w)) x).val.1 a₀ = γ.support.getD i₀ 0 →
          (copyWalk π (gridRoad g n 0 (true, w + 1)) x).val.1 a' = γ.support.getD c' 0 →
          (∀ k, i₀ ≤ k → k ≤ c' →
          |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 1 - rowHeight g kk| ≤
            bandWidth g / 2) →
          (∀ k k', i₀ ≤ k → k ≤ k' → k' ≤ c' →
            abPos g n (γ.support.getD k 0) 0 - 4 * ϱ ≤ abPos g n (γ.support.getD k' 0) 0) →
          (∀ k, i₀ ≤ k → k ≤ c' →
              |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 1 - rowHeight g kk| ≤
                bandWidth g ∧
              ((w : ℤ) : ℝ) * (1 - (g.s : ℝ) ^ 2) - backAllowance g ≤ uyCoord g ((1 / (n : ℝ)) •
                toPlane (γ.support.getD k 0)) 0 ∧
              uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 0 ≤ (((w : ℤ) : ℝ) + 1) * (1
                - (g.s : ℝ) ^ 2) + backAllowance g) ∧
            (∀ k k', i₀ ≤ k → k ≤ k' → k' ≤ c' →
              uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 0 - backAllowance g ≤
                uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k' 0)) 0) := by
  obtain ⟨hd0, hd1⟩ := WallFinalSliceAux.d_mem g
  have hs0 : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  have hb0 : 0 ≤ bandWidth g := by unfold bandWidth; positivity
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = backAllowance g -
      (2 * ((g.s : ℝ) / 1000) + 4 * (1 - (g.s : ℝ) ^ 2) * ϱ) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hρ0 : 0 ≤ 2 * ((g.s : ℝ) / 1000) + ε := by positivity
  have hback : (1 - (g.s : ℝ) ^ 2) * ((2 * ((g.s : ℝ) / 1000) + ε) + 4 * ϱ) ≤ backAllowance g := by
    nlinarith [mul_le_mul_of_nonneg_right hd1 hρ0]
  have hback4 : 4 * (1 - (g.s : ℝ) ^ 2) * ϱ ≤ backAllowance g := by linarith
  obtain ⟨q, N, hqN⟩ := wallStrip P F hPF p hp hMoment hAtom μ hμ f g ε hε
  refine ⟨q, N, fun n hq hN π => ?_⟩
  let := worldMeasurableSpace π.U (Bool × ℤ)
  filter_upwards [hqN n hq hN π] with x hx
  intro s₁ γ i₀ c' w a₀ a' kk hic hcl ha₀ ha' hband hdraw
  have hstart : |abPos g n (γ.support.getD i₀ 0) 0 - (w : ℝ)| ≤ 2 * ((g.s : ℝ) / 1000) + ε := by
    have := (hx w a₀).1
    rwa [ha₀] at this
  have hend : |abPos g n (γ.support.getD c' 0) 0 - ((w : ℝ) + 1)| ≤ 2 * ((g.s : ℝ) / 1000) + ε := by
    have := (hx (w + 1) a').1
    rw [ha'] at this
    simpa using this
  refine ⟨fun k hk hkc => ⟨?_, ?_, ?_⟩, fun k k' hk hkk' hk' => ?_⟩
  · exact (hband k hk hkc).trans (by linarith)
  · exact (WallFinalSliceAux.slice_vertex g n ϱ _ hback (fun k => γ.support.getD k 0) i₀ c' w
      hstart hend hdraw k hk hkc).1
  · exact (WallFinalSliceAux.slice_vertex g n ϱ _ hback (fun k => γ.support.getD k 0) i₀ c' w
      hstart hend hdraw k hk hkc).2
  · exact WallFinalSliceAux.slice_drawdown g n ϱ hback4 _ _ (hdraw k k' hk hkk' hk')

end AhlbergHoffman.Strict.Improvement
