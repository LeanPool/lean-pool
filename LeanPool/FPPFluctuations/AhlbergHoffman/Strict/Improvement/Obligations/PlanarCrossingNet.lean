/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PlanarCrossingNetAux
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# A finite-net form of planar separation

Source: Part V, Section 4.1 ("Planar separation gives an intersection."). Generic and deterministic.
Two finite nets
`p₀,…,p_K` and `q₀,…,q_L` in the plane (consecutive points at sup-distance at most `h`): the first
net runs in the
horizontal band `[y₀, y₁]` from the left of `x₀` to the right of `x₁`, the second in the vertical
band `[x₀, x₁]` from below
`y₀` to above `y₁`. Then some `p_k` and `q_l` are within `4h`. (The true constant is `2h`, by the
intersection of the two
polygonal curves through the nets; `4h` is what the Hex argument gives directly.) Proof: cover the
rectangle by squares of side `2h`, colour a square black when it meets the polygonal curve of `p`
and white otherwise,
read the chain of squares met by the curve of `p` as a black chain left to right in the triangulated
grid (consecutive
points are at distance `≤ h`, so consecutive squares are adjacent after thickening by one square),
and the squares met by the
curve of `q` as a white chain bottom to top unless some point of `q` is within `4h` of a point of
`p`; apply `hexBoard`
(`hexBoard`). Used by `planarCrossing` by uniform continuity and compactness.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement

/-- Nets crossing a rectangle in transverse senses come within `4h` of each other (Part V, Section
4.1).
-/
theorem planarCrossing_net (h x₀ x₁ y₀ y₁ : ℝ) (hh : 0 < h) (K L : ℕ) (p q : ℕ → ℝ × ℝ)
    (hp : ∀ k < K, ‖p (k + 1) - p k‖ ≤ h) (hq : ∀ l < L, ‖q (l + 1) - q l‖ ≤ h)
    (hp₀ : (p 0).1 ≤ x₀) (hpK : x₁ ≤ (p K).1) (hpy : ∀ k ≤ K, (p k).2 ∈ Icc y₀ y₁)
    (hq₀ : (q 0).2 ≤ y₀) (hqL : y₁ ≤ (q L).2) (hqx : ∀ l ≤ L, (q l).1 ∈ Icc x₀ x₁) :
    ∃ k ≤ K, ∃ l ≤ L, ‖p k - q l‖ ≤ 4 * h := by
  obtain ⟨k, hk, l, hl, hkl⟩ := PlanarCrossingNetAux.planarCrossing_net_aux h x₀ x₁ y₀ y₁ hh K L p q
    hp hq hp₀ hpK hpy hq₀ hqL hqx
  exact ⟨k, hk, l, hl, hkl.trans (by linarith)⟩

end AhlbergHoffman.Strict.Improvement
