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
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionIrregularAuxMain

/-!
# The irregular pieces `𝓘₀`, the failed terminal tests and the row of the fine polygon (step (4a))

Source: Part V, Section 8.3: "Start the fine polygon on row zero at the origin. Keep its current row
until it leaves the central sub-band of half-width `b_band/4`, then choose the nearest row. [...]
Let `𝓘₀` contain exactly the pieces whose closed
occurrence-time intervals meet a row change or a bad fine interval, or which are incident to a
failed terminal test. Define this set on the full selected list, regardless of membership in `R`.
[...] Thus `|𝓘₀| ≤ C_K η N + C_fixed ε^fine_n N + O(1)`.
On a piece outside `𝓘₀`, every fine interval meeting it chronologically is good. The polygon
calculation [...] keeps the whole piece in one full row band, with drawdown less than `b_back`.
[...] Two adjacent pieces outside `𝓘₀` have the same row."
Deterministic, for every geometry `g` (it involves neither the pair nor the world): only the path
`γ`, its coarse and fine marks and the data of `extraction_coarse` (the facts of its conclusion that
do not involve the world are the hypotheses here;
`ε₁` is the sequence of `extraction_coarse`). The fine rows are `row_tracking` applied to the
transverse heights `y = uy ·1` of the fine marks and of the end vertex; `Chg` is the set of fine
intervals at which the row changes; `Fail` the marks whose entry face is not `+ξ₁`
(each failed test is charged to a bad fine interval meeting its terminal arc, by `horizontal_face`,
with the hypotheses of `directionNeighborhood`: good fine intervals have trace diameter `≤ 2ϱ` and
increments in `𝒢_κ`, `H_w > 12ϱ ≥ 2(1+κ)/(1-κ) · 2ϱ`); `𝓘₀` is then defined and
counted with `intervalsMeetFew` (bad fine intervals, row changes, and the terminal arcs `[ea i, t
i]`, none of which is contained in a fine interval). Conclusions (for `n` at least a threshold, `N ≥
n²`): `|𝓘₀| ≤ (η/8 + ε₂ n) N` (`σ/b_band = 1/160`:
`2 · 5 V/b_band ≤ η N/16` for `V ≤ η σ N`, plus the bad part `≤ C ε₁ N`), the fine row sequence `kf`
has variation `≤ (3 η + ε₂ n) N` (`5V/(2σ)`, `row_tracking`), and for every piece outside `𝓘₀`: both
entry faces are `+ξ₁` (so the walls are `B`-walls),
its row `kk i = kf (aa i)` (a chronological subsequence of the fine rows: `aa` monotone, adjacent
regular pieces have the same row), and the conclusions of `pieceBand`: band `≤ b_band/2`, drawdown
`4ϱ` of the first `(A,B)` coordinate, progress `≥ K - 2H_w`.
Parameters (fixed before the directions): `ϱ` with `12ϱ < H_w`, `20 H_w < K`, `ϱ < σ/100`, `2(1+s)ϱ
< b_band/10`, `2r + 4dϱ < b_back` (hypotheses in terms of `g`); `η > 0`.
Uses `row_tracking`, `intervalsMeetFew`, `pieceBand`, `horizontal_face`, `exitMark_succ_spec`,
`terminalArcStart_spec`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Step (4a): the irregular pieces, the rows of the fine polygon and the band of the regular pieces
(Part V, Section 8.3).
-/
theorem extraction_irregular (μ : PlaneNorm) (f : FlatFace μ) (g : RoadGeometry f) (K Hw : ℕ) (ϱ η
  : ℝ)
    (hϱ : 0 < ϱ) (hη : 0 < η) (hH : 12 * ϱ < (Hw : ℝ)) (hK : 20 * Hw < K)
    (hϱσ : ϱ < rowSpacing g / 100) (hϱb : 2 * (1 + (g.s : ℝ)) * ϱ < bandWidth g / 10)
    (hϱback : 2 * ((g.s : ℝ) / 1000) + 4 * (1 - (g.s : ℝ) ^ 2) * ϱ < backAllowance g) :
    ∀ ε₁ : ℕ+ → ℝ, Tendsto ε₁ atTop (𝓝 0) →
      ∃ ε₂ : ℕ+ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧ ∃ N₀ : ℕ+, ∀ n : ℕ+, N₀ ≤ n → ∀ Nn : ℕ, (n : ℕ) ^ 2 ≤
        Nn →
        ∀ (z : ℤ × ℤ) (γ : grid.Walk 0 z) (m' : ℕ) (t c ea : ℕ → ℕ) (rf : ℕ) (mf : ℕ →
          ℕ) (Bf : Finset ℕ)
          (κ : ℝ) (incr : ℕ → Plane),
          (∀ i, i ≤ m' → exitMark g n (K : ℝ) γ (i + 1) = some (t i)) →
          exitMark g n (K : ℝ) γ (m' + 2) = none →
          (∀ i, i ≤ m' → terminalArcStart g n (Hw : ℝ) γ (t i) = some (ea i)) →
          (∀ i, i ≤ m' → ea i ≤ c i ∧ c i ≤ t i ∧ abDist g n (γ.support.getD (c i) 0)
            (γ.support.getD (t i) 0) < (Hw : ℝ) + 1) →
          (∀ i, i < m' → t i < ea (i + 1)) →
          (∀ i, i < m' → (K : ℝ) / 2 ≤ abDist g n (γ.support.getD (c i) 0) (γ.support.getD (c (i +
            1)) 0) ∧
        abDist g n (γ.support.getD (c i) 0) (γ.support.getD (c (i + 1)) 0) ≤ 2 * (K : ℝ) ∧
        ∀ k, c i ≤ k → k ≤ c (i + 1) → abDist g n (γ.support.getD (c i) 0) (γ.support.getD k 0) ≤
          3 * (K : ℝ)) →
          ((∀ k, k ≤ c 0 → abDist g n (γ.support.getD 0 0) (γ.support.getD k 0) ≤ 3 * (K : ℝ)) ∧
        ∀ k, c m' ≤ k → k < γ.support.length → abDist g n (γ.support.getD (c m') 0) (γ.support.getD
          k 0) ≤ 3 * (K : ℝ)) →
          (∀ i, i ≤ rf → exitMark g n ϱ γ i = some (mf i)) →
          exitMark g n ϱ γ (rf + 1) = none →
          (∀ i, incr i = (1 / (n : ℝ)) • (toPlane (if i < rf then γ.support.getD (mf (i + 1))
            0 else z) -
        toPlane (γ.support.getD (mf i) 0))) →
          (Bf ⊆ Finset.range (rf + 1) ∧ (Bf.card : ℝ) ≤ ε₁ n * Nn ∧ ∑ i ∈ Bf, μ.val (incr i) ≤
            ε₁ n * Nn ∧
        ∑ i ∈ Finset.range (rf + 1), μ.val (incr i) ≤ 2 * Nn ∧ 0 ≤ κ ∧ κ ≤ 1 / 2 ∧
        ∀ i, i ≤ rf → i ∉ Bf → 0 ≤ abCoord g (incr i) 0 ∧ |abCoord g (incr i) 1| ≤ κ * abCoord g
          (incr i) 0 ∧
          |uyCoord g (incr i) 1| ≤ (1 / 2) * η * rowSpacing g * μ.val (incr i)) →
          ∃ (Irr : Finset ℕ) (kf kk : ℕ → ℤ) (aa : ℕ → ℕ),
            Irr ⊆ Finset.range m' ∧
            (Irr.card : ℝ) ≤ (η / 8 + ε₂ n) * Nn ∧
            (((|kf 0| + ∑ i ∈ Finset.range (rf + 1), |kf (i + 1) - kf i| : ℤ)) : ℝ) ≤
              (3 * η + ε₂ n) * Nn ∧
            (∀ i, i < m' → i ∉ Irr →
          markFace g n (Hw : ℝ) γ (t i) = some Face.plusXi₁ ∧ markFace g n (Hw : ℝ) γ (t (i + 1)) =
            some Face.plusXi₁ ∧
          aa i ≤ rf + 1 ∧ kk i = kf (aa i) ∧
          (∀ k, c i ≤ k → k ≤ c (i + 1) → |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0))
            1 - rowHeight g (kk i)| ≤ bandWidth g / 2) ∧
          (∀ k k', c i ≤ k → k ≤ k' → k' ≤ c (i + 1) →
            abPos g n (γ.support.getD k 0) 0 - 4 * ϱ ≤ abPos g n (γ.support.getD k' 0) 0) ∧
          (K : ℝ) - 2 * (Hw : ℝ) ≤ abPos g n (γ.support.getD (c (i + 1)) 0) 0 - abPos g n
            (γ.support.getD (c i) 0) 0) ∧
            (∀ i i', i < i' → i' < m' → i ∉ Irr → i' ∉ Irr → aa i ≤ aa i') ∧
            (∀ i, i + 1 < m' → i ∉ Irr → i + 1 ∉ Irr → kk (i + 1) = kk i) := by
  exact ExtractionIrregularAux.extraction_irregular_core μ f g K Hw ϱ η hϱ hη hH hK hϱσ hϱb hϱback

end AhlbergHoffman.Strict.Improvement
