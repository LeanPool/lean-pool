/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.HorizontalFaceAux

/-!
# The directional part of Lemma 7.3 (`access:selected-cuts`)

Source: Part V, Lemma 7.3 and Section 7.3 ("If all fine intervals meeting the terminal arc from the
last preceding
hit of the mark's `H_m`-square boundary have trace diameter at most `δ_f` and displacements in
`𝒢_κ = {z : z₁ ≥ 0, |z₂| ≤ κ z₁}`, `0 ≤ κ < 1`, `H_m > 2(1+κ)/(1-κ) δ_f`, the selected road there is
a `B`-wall to the
left of the mark. … Interpolate the fine cuts linearly in occurrence time. The polygon is within
`δ_f` of the path. On
the terminal arc its increment between two times is a sum of nonnegative multiples of increments in
`𝒢_κ`. … For
`Δ = x - x_-` of maximum norm `H_m`, condition `(access:horizontal-hyp)` forces `Δ₁ = H_m` and `|Δ₂|
< H_m`. Hence the
signed coordinate is `+ξ₁`.").
Deterministic. `ξ k` is the position of the `k`-th vertex of the walk in `(A,B)` coordinates, the
fine cuts are the
indices `ι 0 < ι 1 < … < ι s` (the fine intervals are `[ι a, ι (a+1)]`), the terminal arc is `[e,
m]` (`e` the last
visit to the boundary of the mark's `H`-square, `m` the mark). Every fine interval meeting the arc
has trace diameter
`≤ δ_f` and increment in `𝒢_κ`, and the fine cuts cover the arc. If `‖ξ m - ξ e‖ ≥ H` and
`H (1 - κ) > 2 (1 + κ) δ_f` (the paper's `H_m > 2(1+κ)/(1-κ) δ_f`) then the maximum of `‖ξ m - ξ e‖`
is
attained at the first coordinate with positive sign and only there: `Δ₁ = ‖Δ‖` and `|Δ₂| < ‖Δ‖`.
Hence the face of the
mark (first signed coordinate attaining the maximum norm) is `+ξ₁`, and its candidate walls
`candidateWall b Face.plusXi₁ j = (true, b₁ - 4j)` are `B`-roads to the left of the cell corner `b`.
The
interpolation sums are finite sums over fine intervals (polygon increments are the increments of `ξ`
at the fine
cuts, plus two end pieces of norm `≤ δ_f`).
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement

/-- Under the cone hypothesis the terminal arc exits through the face `+ξ₁` (Part V, Section 7.3).
-/
theorem horizontal_face (ξ : ℕ → Fin 2 → ℝ) (κ δf H : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hδf : 0 ≤ δf)
    (hH : 2 * (1 + κ) * δf < H * (1 - κ))
    (ι : ℕ → ℕ) (s : ℕ) (hι : ∀ a, a < s → ι a < ι (a + 1)) (e m : ℕ) (hem : e ≤ m)
    (hcover : ι 0 ≤ e ∧ m ≤ ι s)
    (hfine : ∀ a, a < s → e ≤ ι (a + 1) → ι a ≤ m →
      (∀ k k', ι a ≤ k → k ≤ ι (a + 1) → ι a ≤ k' → k' ≤ ι (a + 1) → ‖ξ k - ξ k'‖ ≤ δf) ∧
      0 ≤ ξ (ι (a + 1)) 0 - ξ (ι a) 0 ∧
      |ξ (ι (a + 1)) 1 - ξ (ι a) 1| ≤ κ * (ξ (ι (a + 1)) 0 - ξ (ι a) 0))
    (hmax : H ≤ ‖ξ m - ξ e‖) :
    ξ m 0 - ξ e 0 = ‖ξ m - ξ e‖ ∧ |ξ m 1 - ξ e 1| < ‖ξ m - ξ e‖ := by
  exact HorizontalFaceAux.horizontal_face_core ξ κ δf H hκ0 hκ1 hδf hH ι s hι e m hem hcover hfine
    hmax

end AhlbergHoffman.Strict.Improvement
