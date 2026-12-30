/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.DirectionNeighborhoodAux

/-!
# The neighborhood `U` of the extreme endpoint and `ε_f` (Part V, Section 8.3)

Source: Part V, Section 8.3: "The fine choices in the stated parameter order can be made as follows.
Choose the rational approximation to
`a`, a neighborhood `U`, and `ε_f > 0` so that every increment directed in `U` satisfies `u(z) ≥ 0`,
`|y(z)| ≤ ε_f u(z) ≤ ½ η σ μ(z)`.
`u(a) > 0`, `y(a) → 0` as `v → a`, and `u(z) ≤ C μ(z)` by fixed norm comparison. Take `ε_f` small
enough [...] so that
`κ = s + d ε_f ≤ ½`." Deterministic. `e` is the endpoint of the face toward which the road direction
`A = v + s w` points (`v ≈ e`,
`w ≈ e'`, the other endpoint: this is `NearFaceEndpoints` (`Core/Swap.lean`), unnormalized, for
either orientation, with `e = f.a`,
`e' = f.b` or the reverse). `u, y` are the coordinates in the basis `(v, B)` (`uyCoord`, Part V,
Section 8) of a direction vector.
For `δ₀` depending only on the face (the initial neighborhoods), every cycle `q_s` (`s = 8000/q_s`,
`σ = s/8000`) and every
`η > 0` there are `ε_f ∈ (0, 1/4]` (so `κ ≤ 1/2`), a tolerance `δ_dir ≤ δ₀` and a relatively open
neighborhood `U` of `e` in `{μ = 1}` such that,
for every geometry with `‖v - e‖, ‖w - e'‖ ≤ δ_dir` and every nonzero increment `z` with `z / μ(z) ∈
U`: `u(z) ≥ 0`, `|y(z)| ≤ ε_f u(z)`,
`ε_f u(z) ≤ ½ η σ μ(z)`, and `z ∈ 𝒢_κ` in `(A,B)` coordinates (`ξ₁ ≥ 0`, `|ξ₂| ≤ κ ξ₁`, `κ = s + d
ε_f`), the hypothesis of
Part V, (7.7) in Section 7.3, for the fine increments (used by `horizontal_face` and `pieceBand`).
Proof: at `v = e`, `w = e'` one has `A = e + s e'`, `B = e' + s e`, `ξ(e) = (1/d, -s/d)`, so `u(e) =
1`, `y(e) = 0`; the maps `g ↦ u, y`
(coordinates through `[v w]⁻¹`) are continuous with `‖[v w]⁻¹‖` bounded for `v, w` near the
independent vectors `e, e'` (`a ≠ b`, `μ a = μ b = 1`,
`h a = h b = 1` force independence); choose `ε_f = min(1/4, η σ/(2 C_u))`, `U` a small ball around
`e` and then `δ_dir`.
Uniform over the initial direction neighborhoods (Part V, Sections 3.2 and 8.3).
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement

/-- A neighborhood of the extreme endpoint in which increments are directed along the road (Part V,
Section 8.3).
-/
theorem directionNeighborhood (μ : PlaneNorm) (f : FlatFace μ) (e e' : Plane)
    (hee : (e = f.a ∧ e' = f.b) ∨ (e = f.b ∧ e' = f.a)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → ∀ η : ℝ, 0 < η →
      ∃ (ε_f δ_dir : ℝ) (U : Set Plane), 0 < ε_f ∧ ε_f ≤ 1 / 4 ∧ 0 < δ_dir ∧ δ_dir ≤ δ₀ ∧
        (∃ V : Set Plane, IsOpen V ∧ U = V ∩ {z : Plane | μ.val z = 1}) ∧ e ∈ U ∧
        ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → ‖frameV g - e‖ ≤ δ_dir →
          ‖frameW g - e'‖ ≤ δ_dir →
          ∀ z : Plane, z ≠ 0 → (μ.val z)⁻¹ • z ∈ U →
            0 ≤ uyCoord g z 0 ∧ |uyCoord g z 1| ≤ ε_f * uyCoord g z 0 ∧
            ε_f * uyCoord g z 0 ≤ (1 / 2) * η * rowSpacing g * μ.val z ∧
            0 ≤ abCoord g z 0 ∧
            |abCoord g z 1| ≤ ((g.s : ℝ) + (1 - (g.s : ℝ) ^ 2) * ε_f) * abCoord g z 0 := by
  exact DirectionNeighborhoodAux.main μ f e e' hee

end AhlbergHoffman.Strict.Improvement
