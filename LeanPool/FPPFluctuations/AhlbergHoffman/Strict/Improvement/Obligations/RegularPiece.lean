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
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.PathMinimum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallSplitIndices
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallSplitIndicesAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallStrip
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RegularPieceAux

/-!
# Comparison of a regular piece with its links

Source: Part V, Section 8.3: "These are admissible links in Part V, (8.2). The wall indices of the
two endpoints bound their number by `q = ⌈2K⌉ + 3`. [...] For `i ∈ 𝒢`, let `γ_{i,ν}` be its
consecutive physical subpaths from the decomposition at first meetings. Intermediate
center arms cancel, including across the retained terminal subpath, and give `β c_i^cost = ∑_ν
L_{v_i+ν, k_i}(γ_{i,ν}) ≥ ∑_ν X_{v_i+ν, k_i}`. This proves Part V, (8.11)." Almost surely in the
world; for every lattice walk and every piece `γ[c, c']` whose cuts are
vertex occurrences `u, u'` of the `B`-walls `W_v, W_{v'}` (phase `0`), whose terminal marks `tp,
tp'` are within `H + 1` of the cuts, and which satisfies the conclusions of `pieceBand` (band `≤
b_band/2` around the row `y_{kk}`, drawdown `4ϱ`, progress `K - 2H`, displacement `≤ 2K`):
`v' = v + q'` with `1 ≤ q' ≤ ⌈2K⌉ + 3`; the row centers `c_{v,kk}, c_{v',kk}` (`wallCenter`) are
permitted data (in the occurrence windows of the walls at the mark cells: `|clock(center) -
clock(cut)| ≤ 3`, hence within `H + 6` of the cell corner); and the sum of the `q'` links is at most
`β` times the
normalized cost of the piece with these data: `∑_ν X_{v+ν, kk} ≤ β · pieceCost … (u) (u') (c_{v,kk})
(c_{v',kk})`. Proof: `wallSplitIndices` gives the slices; `admissibleSubwalk` turns each into an
admissible crossing with its excess and `segmentExcess` is additive; `pieceCost_telescope` gives `∑
linkCost = β · pieceCost` (identity of the corrected costs:
`C(xBar, u) + ψ(u) = R(xBar, u) + ψ(xBar)`,
antisymmetry of the signed excess) and `link_le_linkCost` the inequality; `β ≥ 1`
(`periodMean_nonneg`). The window membership: `wallStrip`.
`ϱ, K, H` as in `wallSplitIndices`. The conclusion holds for every `g`, with `N, q` depending on
`g`. Uses `wallSplitIndices`, `admissibleSubwalk`, `pieceCost_telescope`, `wallStrip` and
`periodMean_nonneg`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- A regular piece: its wall decomposition, its permitted centers and the comparison with its links
(Part V, Section 8.3).
-/
theorem regularPiece
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (ϱ : ℝ) (K H : ℕ)
    (hϱ : 0 < ϱ) (hH : 12 * ϱ < (H : ℝ)) (hK : 20 * H < K)
    (hϱσ : ϱ < rowSpacing g / 100) (hϱb : 2 * (1 + (g.s : ℝ)) * ϱ < bandWidth g / 10)
    (hϱback : 2 * ((g.s : ℝ) / 1000) + 4 * (1 - (g.s : ℝ) ^ 2) * ϱ < backAllowance g) :
    ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n,
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
        ∀ {s₁ : ℤ × ℤ} (γ : grid.Walk 0 s₁) (c c' tp tp' : ℕ) (v v' u u' kk : ℤ), c < c' →
          c' < γ.support.length →
          (copyWalk π (gridRoad g n 0 (true, v)) x).val.1 u = γ.support.getD c 0 →
          (copyWalk π (gridRoad g n 0 (true, v')) x).val.1 u' = γ.support.getD c' 0 →
          (∀ k, c ≤ k → k ≤ c' → |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 1 -
            rowHeight g kk| ≤ bandWidth g / 2) →
          (∀ k k', c ≤ k → k ≤ k' → k' ≤ c' →
            abPos g n (γ.support.getD k 0) 0 - 4 * ϱ ≤ abPos g n (γ.support.getD k' 0) 0) →
          (K : ℝ) - 2 * (H : ℝ) ≤ abPos g n (γ.support.getD c' 0) 0 - abPos g n (γ.support.getD c
            0) 0 →
          abDist g n (γ.support.getD c 0) (γ.support.getD c' 0) ≤ 2 * (K : ℝ) →
          abDist g n (γ.support.getD c 0) (γ.support.getD tp 0) < (H : ℝ) + 1 →
            abDist g n (γ.support.getD c' 0) (γ.support.getD tp' 0) < (H : ℝ) + 1 →
          ∃ q' : ℕ, v' = v + (q' : ℤ) ∧ 1 ≤ q' ∧ q' ≤ ⌈2 * (K : ℝ)⌉₊ + 3 ∧
            wallCenter π 0 v kk x ∈ occurrenceWindow π H (cellOf g n (γ.support.getD tp 0)) (true,
              v) x ∧
            wallCenter π 0 v' kk x ∈ occurrenceWindow π H (cellOf g n (γ.support.getD tp' 0))
              (true, v') x ∧
            (∑ ν ∈ Finset.range q', link π 0 (v + (ν : ℤ)) kk x) ≤
              ((π.value * pieceCost π γ c c' (true, v) (true, v') x (u : ℝ) (u' : ℝ)
                (wallCenter π 0 v kk x) (wallCenter π 0 v' kk x) : ℝ) : EReal) := by
  obtain ⟨q₁, N₁, h₁⟩ :=
    wallSplitIndices P F hPF p hp hMoment hAtom μ hμ f g ϱ K H hϱ hH hK hϱσ hϱb hϱback
  obtain ⟨q₂, N₂, h₂⟩ := wallStrip P F hPF p hp hMoment hAtom μ hμ f g (1 / 2) (by norm_num)
  refine ⟨q₁ * q₂, max N₁ N₂, fun n hq hN π => ?_⟩
  rw [PNat.mul_coe] at hq
  have hq₁ : (q₁ : ℕ) ∣ (n : ℕ) := (dvd_mul_right _ _).trans hq
  have hq₂ : (q₂ : ℕ) ∣ (n : ℕ) := (dvd_mul_left _ _).trans hq
  have hN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hN
  have hN₂ : N₂ ≤ n := le_trans (le_max_right _ _) hN
  let := worldMeasurableSpace π.U (Bool × ℤ)
  filter_upwards [h₁ n hq₁ hN₁ π, h₂ n hq₂ hN₂ π] with x hx₁ hx₂
  intro s₁ γ c c' tp tp' v v' u u' kk hcc hc' hu hu' hband hdraw hprog hdist htp htp'
  obtain ⟨q', hv', hq1, hq2, hc1, hc2, j, a, a', hj0, hjq, ha0, ha'q, hjoin, hsl⟩ :=
    hx₁ γ c c' v v' u u' kk hcc hc' hu hu' hband hdraw hprog hdist
  subst hv'
  have hs := WallSplitIndicesAux.s_lt_real g
  have hstrip : ∀ (w : ℤ) (z : ℤ × ℤ) (b : ℤ),
      (copyWalk π (gridRoad g n 0 (true, w)) x).val.1 b = z →
      |abPos g n z 1 - (copyWalk π (gridRoad g n 0 (true, w)) x).val.2 (b : ℝ)| ≤ 1 := by
    intro w z b hb
    have h := (hx₂ w b).2
    rw [hb] at h
    exact h.trans (by linarith)
  refine ⟨q', rfl, hq1, hq2,
    RegularPieceAux.center_mem_window π H x v kk _ _ u (hstrip v _ u hu) hc1 htp,
    RegularPieceAux.center_mem_window π H x (v + (q' : ℤ)) kk _ _ u' (hstrip _ _ u' hu') hc2 htp',
      ?_⟩
  exact RegularPieceAux.sum_links_le P F hPF p hp hMoment hAtom hμ g n π x kk v q' hq1 γ c c' hc' u
    u' j a a'
    hj0 hjq ha0 ha'q hjoin hsl

end AhlbergHoffman.Strict.Improvement
