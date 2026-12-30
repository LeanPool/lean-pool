/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Excess
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.FineIncrementsAuxFinal

/-!
# The fine exit partition and the hypotheses of the extreme modulus lemma

Source: Part V, Section 8.3. "Use the fine exit partition of radius `ϱ` in the `(A,B)` maximum norm.
Each fine trace has diameter at most
`2ϱ`, including the final incomplete trace. The bound on edge count bounds the number of fine
segments by `C N/ϱ + 1`. For their increments
`z_i`, put `S_n = ∑ μ(z_i)`. Summing the metric lower bounds gives `n S_n ≤ n N + C + N/n + (C N/ϱ +
1) e_n + J_n`, while the triangle
inequality and endpoint rounding give `S_n ≥ N - C/n` and `|∑ z_i - N a| ≤ C/n`. Thus both errors in
Lemma `links:extreme`, divided by `N`,
are at most `d_n = C (1/(nN) + (1/n + t_n)/n + e_n/(nϱ) + e_n/(nN)) → 0`."
Deterministic, for every geometry `g` (the constants are used only in sequences after `g`). Data:
the comparison path `γ` (a simple path from
`0` to a lattice point `z` within `1` of `n N e`, `e` an endpoint of the flat; so `h(e) = μ(e) = 1`)
with `|γ| ≤ C₀ n N` and
`Q_n(γ) ≤ N/n` (the event of `comparisonPath_long`), the fine marks `m 0 = 0 < … < m r` of radius
`ϱ` (`exitMark g n ϱ γ`, defined by
hypotheses), the increments `incr i = n⁻¹ (γ_{m(i+1)} - γ_{m i})`, `i < r`, and the final incomplete
one `incr r = n⁻¹ (z - γ_{m r})` (defined by
hypothesis), and the marked-cell event `maxMarkedCells g n C_K ω (A N) ≤ τ N / n³` (the event of
`markedCells_sparse`, with
`τ = t_n/C_K`; `ϱ + 1 ≤ C_K` makes every fine piece lie in the enlargement of its starting cell).
Conclusions, with
`d = C_d (1/n² + 1/(n N) + n^{-1/10} + τ/n)` (the paper's `d_n` with `e_n = n^{9/10}` and the vertex
marks of `Core/Marks.lean`):
the number of fine marks `r ≤ C_r N` (`C_r ∝ 1/ϱ`), every full increment has `μ(z_i) ≥ c_μ ϱ`, and
the two hypotheses of
`extreme_modulus`: `‖∑ z_i - N e‖ ≤ d N` and `|∑ μ(z_i) - N| ≤ d N`.
Proof: `∑ z_i = z/n` telescopes; `S ≥ μ(∑ z_i) ≥ N - c/n`; the cost of `γ` is `Q_n(γ) + λ_n h(z) ≤
N/n + n N + ‖h‖` and is the sum of the segment
costs; each segment starting in an unmarked cell costs `≥ n μ(z_i) - n^{9/10}` (`unmarkedPieceCost`,
the piece lies in the enlargement),
every other segment costs `≥ 0 ≥ n μ(z_i) - n B` (`B` bounds `μ` of an increment); the number of
marked starts is `≤ C₂ n² maxMarkedCells`
(`marksOnPath`, with `A = C₃ (C_r + 1)`). Uses `marksOnPath` and `unmarkedPieceCost`. The mass
outside `U`, the number of bad fine increments and
their transverse variation then follow from `extreme_modulus` and `directionNeighborhood` in
`extraction_pathwise`.
-/

@[expose] public section

open scoped ENNReal

namespace AhlbergHoffman.Strict.Improvement

/-- The fine increments of the comparison path satisfy the two hypotheses of the extreme modulus
lemma with `d_n → 0`
(Part V, Section 8.3). -/
theorem fineIncrements (μ : PlaneNorm) (f : FlatFace μ) (g : RoadGeometry f) (e : Plane)
    (he : e = f.a ∨ e = f.b) (ϱ C₀ : ℝ) (hϱ : 0 < ϱ) (hC₀ : 0 ≤ C₀) (CK : ℕ) (hCK : ϱ + 1 ≤ (CK :
    ℝ)) :
    ∃ (A : ℕ) (C_d C_r c_μ : ℝ) (N₀ : ℕ+), 0 < C_d ∧ 0 < c_μ ∧
      ∀ n : ℕ+, N₀ ≤ n → ∀ N : ℕ, 1 ≤ N → ∀ z : ℤ × ℤ, ‖toPlane z - ((n : ℝ) * (N : ℝ)) • e‖ ≤ 1 →
      ∀ γ : grid.Walk 0 z, γ.IsPath → (γ.length : ℝ) ≤ C₀ * (n : ℝ) * (N : ℝ) →
      ∀ ω : Config, walkExcess f.h n ω γ ≤ (N : ℝ) / (n : ℝ) →
      ∀ τ : ℝ, 0 ≤ τ →
        maxMarkedCells g n CK ω (A * N) ≤ ENNReal.ofReal (τ * (N : ℝ) / (n : ℝ) ^ 3) →
      ∀ (r : ℕ) (m : ℕ → ℕ), (∀ i, i ≤ r → exitMark g n ϱ γ i = some (m i)) →
        exitMark g n ϱ γ (r + 1) = none →
      ∀ incr : ℕ → Plane, (∀ i, incr i = (1 / (n : ℝ)) •
          (toPlane (if i < r then γ.support.getD (m (i + 1)) 0 else z) - toPlane (γ.support.getD (m
          i) 0))) →
      ∀ d : ℝ, d = C_d * (1 / (n : ℝ) ^ 2 + 1 / ((n : ℝ) * (N : ℝ)) + (n : ℝ) ^ (-(1 / 10 : ℝ)) + τ
      / (n : ℝ)) →
        (r : ℝ) ≤ C_r * (N : ℝ) ∧ (∀ i, i < r → c_μ * ϱ ≤ μ.val (incr i)) ∧
        ‖∑ i ∈ Finset.range (r + 1), incr i - (N : ℝ) • e‖ ≤ d * (N : ℝ) ∧
        |∑ i ∈ Finset.range (r + 1), μ.val (incr i) - (N : ℝ)| ≤ d * (N : ℝ) := by
  exact FineIncrementsAux.fineIncrements_aux μ f g e he ϱ C₀ hϱ hC₀ CK hCK

end AhlbergHoffman.Strict.Improvement
