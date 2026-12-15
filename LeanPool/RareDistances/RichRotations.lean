/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.RichRot

/-!
Many rich direct isometries give a heavy circle, for point sets in which no non-zero
translation maps three points into the set. The proof is in `RichRotCount` (counting),
`RichRotGeom` (direct isometries of `ℂ`) and `RichRot` (assembly).
-/

@[expose] public section

open Finset

namespace RareDistances

open scoped Classical in
/-- **Rich rotations give a heavy circle.** Let `P` be a finite set of points such that
every vector `v ≠ 0` equals `q - p` for at most two pairs `(p, q)` of points of `P` (as
in strictly convex position). If at least `c₁ #P` direct isometries `z ↦ a * z + b` each
map at least `c₂ #P` points of `P` into `P`, then some circle contains at least `c₃ #P`
points of `P`.

Sketch, with `Dom g = {y ∈ P : g y ∈ P}`. By Cauchy–Schwarz there are isometries `g ≠ g'`
in the family and a positive proportion of isometries `h` of the family such that
`k = g'⁻¹ g` maps many points of `Dom h` into `Dom h`. As `k` maps three points of `P`
into `P` it is a rotation, with centre `w`. The conjugate `h k h⁻¹` is the rotation by the
same angle about `h w`, and it maps many points of `P` into `P`; two such conjugates
defined on three common points differ by a translation mapping three points of `P` into
`P`, so they are equal. Hence a positive proportion of the `h` send `w` to one point `w'`,
and each of them maps many points `y` of `P` to points of `P` at distance `|y - w|` from
`w'`. -/
theorem rich_rotations_circle {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ (P : Finset ℂ) (S : Finset (ℂ × ℂ)),
      (∀ v : ℂ, v ≠ 0 → #((P ×ˢ P).filter fun q => q.2 - q.1 = v) ≤ 2) →
      (∀ g ∈ S, ‖g.1‖ = 1) → c₁ * #P ≤ #S →
      (∀ g ∈ S, c₂ * #P ≤ #(P.filter fun z => ∃ w ∈ P, g.1 * w + g.2 = z)) →
      ∃ (z : ℂ) (ρ : ℝ), c₃ * #P ≤ #(P.filter fun p => dist p z = ρ) :=
  RichRot.rich_rotations_circle hc₁ hc₂

end RareDistances
