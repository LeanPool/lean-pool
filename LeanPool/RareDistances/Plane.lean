/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
Plane geometry. The plane is modelled by `ℂ`, so that direct
isometries are the maps `z ↦ a * z + b` with `‖a‖ = 1`; the main theorem is
transferred to `EuclideanSpace ℝ (Fin 2)` in `RareDistances.Main`.

Contents: convex layers (Section 4), chains (Section 3), convex polygons (the statement
of the fact of Morić and Pritchard), and coordinate identities for plane isometries.
-/

@[expose] public section

open Finset

namespace RareDistances

open scoped Real

/-! ### Coordinates and isometries -/

/-- A translation composed with multiplication by a unit complex number preserves distances. -/
theorem dist_mul_add_of_norm_eq_one {a : ℂ} (ha : ‖a‖ = 1) (b z w : ℂ) :
    dist (a * z + b) (a * w + b) = dist z w := by
  rw [dist_eq_norm, dist_eq_norm]
  have difference : a * z + b - (a * w + b) = a * (z - w) := by ring
  rw [difference, norm_mul, ha, one_mul]

/-- The real inner product in complex coordinates. -/
theorem inner_eq_re_im (z w : ℂ) : inner ℝ z w = z.re * w.re + z.im * w.im := by
  rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The squared norm in complex coordinates. -/
theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The signed area of the parallelogram spanned by two complex vectors. -/
def cross (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

/-- Multiplication of both vectors by `a` scales signed area by the squared norm of `a`. -/
theorem cross_mul_mul (a z w : ℂ) : cross (a * z) (a * w) = ‖a‖ ^ 2 * cross z w := by
  rw [norm_sq_eq]
  simp only [cross, Complex.mul_re, Complex.mul_im]
  ring

/-! ### Convex layers -/

open scoped Classical in
/-- The vertices of the convex hull of a finite set `S`: the points of `S` that are
not in the convex hull of the others. -/
noncomputable def hullVertices (S : Finset ℂ) : Finset ℂ :=
  S.filter fun p => p ∉ convexHull ℝ (↑(S.erase p) : Set ℂ)

open scoped Classical in
/-- `rest A i = A \ B_i`: what remains of `A` after removing the `i` outermost layers. -/
noncomputable def rest (A : Finset ℂ) : ℕ → Finset ℂ
  | 0 => A
  | i + 1 => rest A i \ hullVertices (rest A i)

open scoped Classical in
/-- The convex layers `L_1, L_2, …` of `A` (with `layer A 0 = ∅`). -/
noncomputable def layer (A : Finset ℂ) : ℕ → Finset ℂ
  | 0 => ∅
  | i + 1 => hullVertices (rest A i)

open scoped Classical in
/-- `B_i = L_1 ∪ ⋯ ∪ L_i`: the union of the `i` outermost layers. -/
noncomputable def outer (A : Finset ℂ) (i : ℕ) : Finset ℂ := A \ rest A i

/-! ### Chains -/

open scoped Classical in
/-- A set of points is in strictly convex position if no point is in the convex hull
of the others. -/
def StrictConvexPosition (S : Set ℂ) : Prop :=
  ∀ p ∈ S, p ∉ convexHull ℝ (S \ {p})

/-- A *chain* is a sequence `x 0, …, x (m - 1)` of distinct points in strictly convex
position such that the directions of the vectors `x (i + 1) - x i` lie in an interval
of length `π / 3`, that is, within `π / 6` of some unit vector `u`. -/
structure IsChain (m : ℕ) (x : ℕ → ℂ) : Prop where
  injOn : Set.InjOn x (Set.Iio m)
  convex : StrictConvexPosition (x '' Set.Iio m)
  dir : ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i, i + 1 < m →
    Real.cos (π / 6) * dist (x i) (x (i + 1)) ≤ inner ℝ u (x (i + 1) - x i)

open scoped Classical in
/-- The length of the sub-chain `x i, …, x j`. -/
noncomputable def chainLength (x : ℕ → ℂ) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico i j, dist (x k) (x (k + 1))

/-! ### Convex polygons -/

open scoped Classical in
/-- `v 0, …, v (N - 1)` are the vertices of a strictly convex polygon, listed
counterclockwise. -/
def IsConvexPolygon {N : ℕ} (v : Fin N → ℂ) : Prop :=
  ∀ i j k : Fin N, i < j → j < k → 0 < cross (v j - v i) (v k - v i)

open scoped Classical in
/-- The statement of **Morić–Pritchard**, *Counting large distances in convex polygons*,
Fact 3.3 (proved in `RareDistances.MoricAux`).
If `a ≤ b < c ≤ d` are vertices of a convex polygon in cyclic order, `|bc|` is among the
`i` largest distances of the polygon and `|ad|` among the `j` largest, then at most
`i + j - 3` vertices lie strictly between `a` and `b`, or strictly between `c` and `d`. -/
def MoricPritchard : Prop :=
  ∀ (N : ℕ) (v : Fin N → ℂ), IsConvexPolygon v → ∀ (a b c d : Fin N) (i j : ℕ),
    a ≤ b → b < c → c ≤ d → 1 ≤ i → 1 ≤ j →
    rank (univ.image v) (dist (v b) (v c)) < i →
    rank (univ.image v) (dist (v a) (v d)) < j →
    (b : ℕ) - a ≤ i + j - 2 ∨ (d : ℕ) - c ≤ i + j - 2

end RareDistances
