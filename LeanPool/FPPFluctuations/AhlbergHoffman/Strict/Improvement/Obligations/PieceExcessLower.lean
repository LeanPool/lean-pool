/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Excess
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PieceExcessLowerAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.UnmarkedPieceCost

/-!
# Lower bounds for the excess of a coarse piece

Source: Part V, Section 8.3. "Let `B₀` be the geometrically bad coarse indices in Lemma 8.2. In an
unmarked starting cell
each coarse piece has `Q_i ≥ -e_n`. The compact displacement annulus outside the interior of `𝒞₁`
has `min(μ - h) > 0`, since the contact cone misses
it. On this fixed annulus `μ - λ_n h` converges uniformly to `μ - h`. Thus on unmarked cells `Q_i ≥
c_* n` for bad pieces for a fixed `c_* > 0` and
large `n`. [The two terminal fragments each have `Q_n ≥ -C_K n`; a whole coarse subwalk always has
`Q_n ≥ -C_K n` by nonnegativity and bounded diameter
(Part V, Section 8.3).]" Deterministic, for every world, in the setting of a coarse piece: `γ[i, j]`
with `(A,B)` displacement between `K/2` and `2K` and contained
in the ball of radius `3K` about its start (consequences of `marks_cuts_geometry`: cuts at distance
`K ± 2H`, pieces within `K + 2H + 2 < 3K`;
`3K ≤ C_K` so the piece lies in the enlargement of the cell of its start). `C₁` is the closed cone
around the contact cone `𝒞 = {μ = h}`: all that is used is
`𝒞 ∖ {0} ⊂ int 𝒞₁` (`hC₁`). Conclusions, with `c_s, C_K` and the threshold depending on `g, K, C₁`
(used only in sequences after `g`):
(1) always `Q ≥ -C_K n` (`cost ≥ 0`, `|λ_n h(Δ)| ≤ μ(Δ) ≤ n C_K`); (2) if the starting cell is
unmarked, `Q ≥ -n^{9/10}` (`unmarkedPieceCost`,
`μ ≥ λ_n h`); (3) if moreover the normalized displacement `Δ/n ∉ int 𝒞₁` (the piece is bad), `Q ≥
c_s n` for `n ≥ N₀` (compactness of the annulus
`{K/2 ≤ |ξ|_∞ ≤ 2K} ∖ int 𝒞₁`, positivity of `μ - h` there, `|(1 - λ_n) h| ≤ ‖h‖ ‖Δ/n‖/(2 n²)`).
Used by `extraction_pathwise` to supply the
hypotheses of `retainedCost`. Uses `unmarkedPieceCost`.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

/-- Raw excess of a coarse piece: bounded below always, by `-n^{9/10}` in an unmarked cell, and by
`c_s n` there if the piece is bad (Part V, Section 8.3).
-/
theorem pieceExcessLower (μ : PlaneNorm) (f : FlatFace μ) (g : RoadGeometry f) (K : ℕ) (hK : 1 ≤
  K) (CK : ℕ)
    (hCK : 3 * K ≤ CK) (C₁ : Set Plane) (hC₁ : ∀ z : Plane, z ≠ 0 → μ.val z = f.h z → z ∈ interior
      C₁) :
    ∃ (c_s C_K : ℝ) (N₀ : ℕ+), 0 < c_s ∧ 0 ≤ C_K ∧ ∀ n : ℕ+, N₀ ≤ n → ∀ ω : Config,
      ∀ {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (i j : ℕ), i < j → j < γ.support.length →
        (K : ℝ) / 2 ≤ abDist g n (γ.support.getD i s₀) (γ.support.getD j s₀) →
        abDist g n (γ.support.getD i s₀) (γ.support.getD j s₀) ≤ 2 * (K : ℝ) →
        (∀ k, i ≤ k → k ≤ j → abDist g n (γ.support.getD i s₀) (γ.support.getD k s₀) ≤ 3 * (K : ℝ))
          →
        -(C_K * (n : ℝ)) ≤ segmentExcess f.h n ω γ i j ∧
        (¬ IsMarkedCell g n CK (cellOf g n (γ.support.getD i s₀)) ω →
          -((n : ℝ) ^ (9 / 10 : ℝ)) ≤ segmentExcess f.h n ω γ i j ∧
          ((1 / (n : ℝ)) • (toPlane (γ.support.getD j s₀) - toPlane (γ.support.getD i s₀)) ∉
            interior C₁ →
            c_s * (n : ℝ) ≤ segmentExcess f.h n ω γ i j)) := by
  obtain ⟨d, hd, hgap⟩ := PieceExcessLowerAux.annulus_gap g K hK C₁ hC₁
  obtain ⟨C, hC, hbound⟩ := PieceExcessLowerAux.displacement_bound g K
  obtain ⟨N, hN⟩ := PieceExcessLowerAux.error_small hd
  refine ⟨d / 4, C, N, by positivity, hC, ?_⟩
  intro n hn ω s₀ s₁ γ i j hij hj hlo hhi hball
  let z := toPlane (γ.support.getD j s₀) - toPlane (γ.support.getD i s₀)
  have hcost := segmentCost_nonneg ω γ i j
  have htilt := tilt_mul_le f n z
  have hb := hbound n (γ.support.getD i s₀) (γ.support.getD j s₀) hhi
  constructor
  · unfold segmentExcess
    linarith only [hcost, htilt, hb]
  · intro hun
    have hwin : ∀ k, i ≤ k → k ≤ j →
        inWindow g n CK (cellOf g n (γ.support.getD i s₀)) (γ.support.getD k s₀) := by
      intro k hik hkj
      apply PieceExcessLowerAux.inWindow_of_dist
      exact (hball k hik hkj).trans (by exact_mod_cast hCK)
    have hm := unmarkedPieceCost μ f g n CK _ ω γ i j hij.le hj hun hwin
    constructor
    · unfold segmentExcess
      linarith only [hm, htilt]
    · intro hbad
      have hzlo : (K : ℝ) / 2 ≤ ‖abCoord g ((1 / (n : ℝ)) • z)‖ := by
        rw [PieceExcessLowerAux.normalized_abDist]
        exact hlo
      have hzhi : ‖abCoord g ((1 / (n : ℝ)) • z)‖ ≤ 2 * (K : ℝ) := by
        rw [PieceExcessLowerAux.normalized_abDist]
        exact hhi
      have hg := hgap _ hzlo hzhi hbad
      have hh := PieceExcessLowerAux.half_gap_le (f := f) n ((1 / (n : ℝ)) • z)
      have hraw : (d / 2) * (n : ℝ) ≤ μ.val z - tilt n * f.h z := by
        rw [PieceExcessLowerAux.norm_unscale n z, PieceExcessLowerAux.form_unscale n z]
        have hp : (0 : ℝ) ≤ n := by positivity
        have he := mul_le_mul_of_nonneg_right (show d / 2 ≤
          μ.val ((1 / (n : ℝ)) • z) - tilt n * f.h ((1 / (n : ℝ)) • z) by
            linarith only [hg, hh]) hp
        nlinarith only [he]
      have herr := hN n hn
      unfold segmentExcess
      change d / 4 * (n : ℝ) ≤ segmentCost ω γ i j - tilt n * f.h z
      linarith only [hm, hraw, herr]

end AhlbergHoffman.Strict.Improvement
