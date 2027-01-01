/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.SmallFacets

/-!
# A five-vertex three-polytope with a quadrilateral face has five facets

* `natCard_rank_three_eq_five_of_square`: a three-polytope with five vertices that has a `2`-face
  with four vertices has exactly five `2`-faces. By `five_vertex_counts` the pair
  `(f₁, f₂)` is `(8, 5)` or `(9, 6)`, and in the second case every `2`-face is a triangle
  (`ncard_extremePoints_twoFace_eq_three_of_nine`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

/-- A three-polytope `R` with five vertices that has a `2`-face (a face of rank `3`) with four
vertices has exactly five `2`-faces. -/
theorem natCard_rank_three_eq_five_of_square {R : Set E} (hR : PolytopeSet R)
    (h3 : finrank ℝ (vectorSpan ℝ R) = 3) (h5 : (extremePoints ℝ R).ncard = 5)
    {B : Face R} (hB : B.rank = 3) (h4 : (extremePoints ℝ (B : Set E)).ncard = 4) :
    Nat.card {K : Face R // K.rank = 3} = 5 := by
  rcases (five_vertex_counts hR h3 h5).1 with ⟨-, h⟩ | ⟨h9, -⟩
  · exact h
  · have := ncard_extremePoints_twoFace_eq_three_of_nine hR h3 h5 h9 hB
    omega

end PolytopeSet

end KalaiD5
