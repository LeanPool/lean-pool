/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
/- Copied from https://github.com/google-deepmind/formal-papers-2025,
commit 2b76adaaed316373e74e4d8467083fc1f8d8b6c7:
  `arxiv/2508.02392/Papers/arxiv_2508_02392/Coordinates.lean`.
Modified for Lean Pool: module paths and the namespace `SteffenPolyhedron`. -/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Victor Alexandrov and Evgenii Volokitin, "Steffen's flexible polyhedron is embedded. A proof via
symbolic computations", arXiv:2508.02392 (v1; also J. Geom. Graph. 29, No. 1, 79-88, 2025),
https://arxiv.org/abs/2508.02392v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.CrossProduct
public import LeanPool.SteffenPolyhedron.Complex

/-!
# Radical Coordinates, Edge Realization, and Volume of Steffen's Polyhedron (`arXiv:2508.02392`)

Formalization of the exact radical vertex coordinates $v_1,\dots,v_9 \in \mathbb{R}^3$
(`EuclideanSpace ℝ (Fin 3)`) of Steffen's polyhedron $S_0$, the hinge circle $\gamma$, the
algebraic solution and orientation selection for the trilateration system determining $v_6$,
verification of all $21$ edge lengths, rigorous numerical and integer-scaled coordinate bounds,
facewise affine independence, and the exact enclosed volume
$187\sqrt{83} / (6\sqrt{2})$.

## Main declarations

- `SteffenPolyhedron.steffenCircleGamma`,
  `SteffenPolyhedron.steffenCircleGamma_def`,
  `SteffenPolyhedron.mem_steffenCircleGamma_iff`,
  `SteffenPolyhedron.mem_steffenCircleGamma_iff_coords`,
  `SteffenPolyhedron.mem_steffenCircleGamma_iff_radius`:
  the circle $\gamma$ of points at distance $10$ from both $(-11/2, 0, 0)$ and $(11/2, 0, 0)$, and
  its $yz$-plane characterization of radius $3\sqrt{31}/2$.
- `SteffenPolyhedron.steffenRadicandA`, `SteffenPolyhedron.steffenRadicandA_def`,
  `SteffenPolyhedron.steffenRadicandA_pos`, `SteffenPolyhedron.steffenBranchX`,
  `SteffenPolyhedron.steffenBranchY`, `SteffenPolyhedron.steffenBranchZ`,
  `SteffenPolyhedron.steffenVertex`, `SteffenPolyhedron.steffenVertex_def`:
  radical parameter $a$, signed trilateration branches, and the $9$ vertices of $S_0$.
- `SteffenPolyhedron.steffenEq2_sq_iff`, `SteffenPolyhedron.steffenEq2_dist_iff`,
  `SteffenPolyhedron.steffen_mixedProduct_v3_pos`,
  `SteffenPolyhedron.steffen_mixedProduct_v6_neg`,
  `SteffenPolyhedron.steffen_mixedProduct_otherBranch_pos`,
  `SteffenPolyhedron.steffenVertex_five_eq_iff`,
  `SteffenPolyhedron.existsUnique_steffenVertex_five`:
  complete solution set of the trilateration system for $v_6$ and unique selection via opposite
  mixed-product sign relative to $v_3$.
- `SteffenPolyhedron.dist_steffenVertex_of_mem_steffenEdgePairs`,
  `SteffenPolyhedron.dist_steffenVertex_eq_steffenEdgeLength`,
  `SteffenPolyhedron.dist_steffenVertex_of_adj`,
  `SteffenPolyhedron.dist_steffenVertex_two_three`,
  `SteffenPolyhedron.pair_two_three_notMem_steffenComplex`,
  `SteffenPolyhedron.steffenCircleGamma_eq_sphere_inter`,
  `SteffenPolyhedron.steffenVertex_eight_mem_steffenCircleGamma`:
  verification of all $21$ exact edge lengths and geometric properties `(a)` and `(b)`.
- `SteffenPolyhedron.steffenVertexScaledLo`,
  `SteffenPolyhedron.steffenVertexScaledHi`,
  `SteffenPolyhedron.steffenVertexScaledLo_le_hi`,
  `SteffenPolyhedron.steffenVertexScaledHi_sub_lo_le_one`,
  `SteffenPolyhedron.steffenVertex_scaled_bounds`,
  `SteffenPolyhedron.steffenVertex_four_approx`,
  `SteffenPolyhedron.steffenVertex_five_approx`,
  `SteffenPolyhedron.steffenVertex_six_approx`,
  `SteffenPolyhedron.steffenVertex_seven_approx`:
  certified $10^{-4}$ integer-scaled enclosures for all coordinates and $10^{-5}$ decimal bounds
  for $v_5, v_6, v_7, v_8$.
- `SteffenPolyhedron.steffenVertex_crossProduct_ne_zero_of_mem_steffenTriangleTuples`,
  `SteffenPolyhedron.affineIndependent_of_mem_steffenComplex_of_dist_eq_steffenEdgeLength`,
  `SteffenPolyhedron.steffenVertex_affineIndependent_of_mem_steffenComplex`:
  nonvanishing face normals and affine independence on every simplex of `steffenComplex`.
- `SteffenPolyhedron.steffenSignedVolume`, `SteffenPolyhedron.steffenVolume`,
  `SteffenPolyhedron.steffenSignedVolume_steffenVertex`,
  `SteffenPolyhedron.steffenVolume_steffenVertex`,
  `SteffenPolyhedron.signedTetVolume_steffenVertex_firstFour`,
  `SteffenPolyhedron.abs_signedTetVolume_steffenVertex_firstFour`,
  `SteffenPolyhedron.steffenVolume_steffenVertex_eq_abs_signedTetVolume`:
  exact signed and unsigned volume $187\sqrt{83}/(6\sqrt{2})$ of $S_0$ and equality with the
  volume of the tetrahedron $\{v_1, v_2, v_3, v_4\}$.

## Source correspondence

- `av_steffen.tex` (`arXiv:2508.02392v1`):
  - `\label{sec2}` `(a)`, `(b)`, `\label{eq1}`: `steffenCircleGamma`,
    `mem_steffenCircleGamma_iff_coords`, `steffenVertex`, `dist_steffenVertex_two_three`,
    `pair_two_three_notMem_steffenComplex`, `steffenVertex_eight_mem_steffenCircleGamma`.
  - `\label{eq2}`, `\label{eq4}`: `steffenRadicandA`, `steffenBranchX`,
    `steffenBranchY`, `steffenBranchZ`, `steffenEq2_dist_iff`, `steffenVertex_five_eq_iff`,
    `existsUnique_steffenVertex_five`, `dist_steffenVertex_eq_steffenEdgeLength`.
  - `\label{eq5}`: `steffenVertex_four_approx`, `steffenVertex_five_approx`,
    `steffenVertex_six_approx`, `steffenVertex_seven_approx`, `steffenVertex_scaled_bounds`.
  - `\label{sec4}`: `steffenSignedVolume`, `steffenVolume`, `steffenSignedVolume_steffenVertex`,
    `steffenVolume_steffenVertex`, `abs_signedTetVolume_steffenVertex_firstFour`,
    `steffenVolume_steffenVertex_eq_abs_signedTetVolume`.

## Formalization Notes

None in the algebraic formulas formalized here; see `README.md#formalization-notes` regarding
the prose ray description preceding `(1)`.
-/

namespace SteffenPolyhedron

@[expose] public section

/-- Tight integer lower bounds for `10000 * steffenVertex i k` (`i : Fin 9`, `k : Fin 3`), with
interval width at most `1`. -/
def steffenVertexScaledLo (i : Fin 9) (k : Fin 3) : ℤ :=
  match i, k with
  | 0, 0 => 0 | 0, 1 => -85000 | 0, 2 => 64420
  | 1, 0 => 0 | 1, 1 => 85000 | 1, 2 => 64420
  | 2, 0 => -55000 | 2, 1 => 0 | 2, 2 => 0
  | 3, 0 => 55000 | 3, 1 => 0 | 3, 2 => 0
  | 4, 0 => -19825 | 4, 1 => 8349 | 4, 2 => 34539
  | 5, 0 => 68955 | 5, 1 => -47964 | 5, 2 => 2184
  | 6, 0 => -68956 | 6, 1 => 47963 | 6, 2 => 2184
  | 7, 0 => 19824 | 7, 1 => -8350 | 7, 2 => 34539
  | 8, 0 => 0 | 8, 1 => 0 | 8, 2 => -83517

/-- Definitional equation for `SteffenPolyhedron.steffenVertexScaledLo`. -/
theorem steffenVertexScaledLo_def (i : Fin 9) (k : Fin 3) :
    steffenVertexScaledLo i k =
      match i, k with
      | 0, 0 => 0 | 0, 1 => -85000 | 0, 2 => 64420
      | 1, 0 => 0 | 1, 1 => 85000 | 1, 2 => 64420
      | 2, 0 => -55000 | 2, 1 => 0 | 2, 2 => 0
      | 3, 0 => 55000 | 3, 1 => 0 | 3, 2 => 0
      | 4, 0 => -19825 | 4, 1 => 8349 | 4, 2 => 34539
      | 5, 0 => 68955 | 5, 1 => -47964 | 5, 2 => 2184
      | 6, 0 => -68956 | 6, 1 => 47963 | 6, 2 => 2184
      | 7, 0 => 19824 | 7, 1 => -8350 | 7, 2 => 34539
      | 8, 0 => 0 | 8, 1 => 0 | 8, 2 => -83517 := rfl

/-- Tight integer upper bounds for `10000 * steffenVertex i k` (`i : Fin 9`, `k : Fin 3`), with
interval width at most `1`. -/
def steffenVertexScaledHi (i : Fin 9) (k : Fin 3) : ℤ :=
  match i, k with
  | 0, 0 => 0 | 0, 1 => -85000 | 0, 2 => 64421
  | 1, 0 => 0 | 1, 1 => 85000 | 1, 2 => 64421
  | 2, 0 => -55000 | 2, 1 => 0 | 2, 2 => 0
  | 3, 0 => 55000 | 3, 1 => 0 | 3, 2 => 0
  | 4, 0 => -19824 | 4, 1 => 8350 | 4, 2 => 34540
  | 5, 0 => 68956 | 5, 1 => -47963 | 5, 2 => 2185
  | 6, 0 => -68955 | 6, 1 => 47964 | 6, 2 => 2185
  | 7, 0 => 19825 | 7, 1 => -8349 | 7, 2 => 34540
  | 8, 0 => 0 | 8, 1 => 0 | 8, 2 => -83516

/-- Definitional equation for `SteffenPolyhedron.steffenVertexScaledHi`. -/
theorem steffenVertexScaledHi_def (i : Fin 9) (k : Fin 3) :
    steffenVertexScaledHi i k =
      match i, k with
      | 0, 0 => 0 | 0, 1 => -85000 | 0, 2 => 64421
      | 1, 0 => 0 | 1, 1 => 85000 | 1, 2 => 64421
      | 2, 0 => -55000 | 2, 1 => 0 | 2, 2 => 0
      | 3, 0 => 55000 | 3, 1 => 0 | 3, 2 => 0
      | 4, 0 => -19824 | 4, 1 => 8350 | 4, 2 => 34540
      | 5, 0 => 68956 | 5, 1 => -47963 | 5, 2 => 2185
      | 6, 0 => -68955 | 6, 1 => 47964 | 6, 2 => 2185
      | 7, 0 => 19825 | 7, 1 => -8349 | 7, 2 => 34540
      | 8, 0 => 0 | 8, 1 => 0 | 8, 2 => -83516 := rfl

end

public section

open scoped Matrix

/-! ### Hinge Circle $\gamma$, Radical Parameters, and Vertex Coordinates -/

/-- The circle $\gamma \subset \mathbb{R}^3$ formed by the intersection of the two spheres of
radius $10$ centered at $v_3 = (-11/2, 0, 0)$ and $v_4 = (11/2, 0, 0)$. -/
def steffenCircleGamma : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | dist p (WithLp.toLp 2 ![-11 / 2, 0, 0]) = 10 ∧
    dist p (WithLp.toLp 2 ![11 / 2, 0, 0]) = 10}

/-- Definitional equation for `SteffenPolyhedron.steffenCircleGamma`. -/
theorem steffenCircleGamma_def :
    steffenCircleGamma =
      {p | dist p (WithLp.toLp 2 ![-11 / 2, 0, 0]) = 10 ∧
        dist p (WithLp.toLp 2 ![11 / 2, 0, 0]) = 10} := by rfl

/-- Membership characterization of `steffenCircleGamma` by equal distances `10` to $(-11/2, 0, 0)$
and $(11/2, 0, 0)$. -/
@[simp, grind =]
theorem mem_steffenCircleGamma_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ steffenCircleGamma ↔
      dist p (WithLp.toLp 2 ![-11 / 2, 0, 0]) = 10 ∧
        dist p (WithLp.toLp 2 ![11 / 2, 0, 0]) = 10 := by rfl

/-- A nonnegative distance is determined by the sum of the squared coordinate differences. -/
lemma dist_eq_iff_coord_sq {p q : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r) :
    dist p q = r ↔
      (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 = r ^ 2 := by
  have hd : 0 ≤ dist p q := dist_nonneg
  have hsq : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [Real.dist_eq, sq_abs]
  rw [← hsq]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith⟩

/-- Explicit $yz$-plane circle characterization of `steffenCircleGamma`:
$p \in \gamma \iff p_0 = 0 \wedge p_1^2 + p_2^2 = 279 / 4$. -/
theorem mem_steffenCircleGamma_iff_coords {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ steffenCircleGamma ↔ p 0 = 0 ∧ p 1 ^ 2 + p 2 ^ 2 = 279 / 4 := by
  rw [mem_steffenCircleGamma_iff, dist_eq_iff_coord_sq (by norm_num),
    dist_eq_iff_coord_sq (by norm_num)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : p 0 = 0 := by linear_combination (h1 - h2) / 22
    exact ⟨h0, by rw [h0] at h1; linarith⟩
  · rintro ⟨h0, h12⟩
    exact ⟨by rw [h0]; linarith, by rw [h0]; linarith⟩

/-- Radius characterization of `steffenCircleGamma` in the $yz$-plane: $\gamma$ has radius
$3\sqrt{31}/2$. -/
theorem mem_steffenCircleGamma_iff_radius {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ steffenCircleGamma ↔ p 0 = 0 ∧ Real.sqrt (p 1 ^ 2 + p 2 ^ 2) = 3 * Real.sqrt 31 / 2 := by
  rw [mem_steffenCircleGamma_iff_coords]
  refine and_congr_right fun _ ↦ ?_
  have hsum_nn : 0 ≤ p 1 ^ 2 + p 2 ^ 2 := by positivity
  have hr_nn : 0 ≤ 3 * Real.sqrt 31 / 2 := by positivity
  have hrsq : (3 * Real.sqrt 31 / 2) ^ 2 = (279 / 4 : ℝ) := by
    calc
      (3 * Real.sqrt 31 / 2) ^ 2 = 9 * Real.sqrt 31 ^ 2 / 4 := by ring
      _ = 279 / 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨fun h ↦ by rw [h, ← hrsq, Real.sqrt_sq hr_nn], fun h ↦ by
    have h2 := congrArg (· ^ 2) h
    rwa [Real.sq_sqrt hsum_nn, hrsq] at h2⟩

/-- The nested radical parameter $a = 23829556819105727 + 373057935372156\sqrt{5146}$ appearing in
the coordinates of $v_5, v_6, v_7, v_8$. -/
noncomputable def steffenRadicandA : ℝ :=
  23829556819105727 + 373057935372156 * Real.sqrt 5146

/-- Definitional equation for `SteffenPolyhedron.steffenRadicandA`. -/
theorem steffenRadicandA_def :
    steffenRadicandA = 23829556819105727 + 373057935372156 * Real.sqrt 5146 := by rfl

/-- The radical parameter `steffenRadicandA` is strictly positive. -/
theorem steffenRadicandA_pos : 0 < steffenRadicandA := by
  rw [steffenRadicandA_def]
  positivity

/-- Signed $x$-coordinate branch (`s = ±1`) of the trilateration system for $v_6$. -/
noncomputable def steffenBranchX (s : ℝ) : ℝ :=
  (258783870279 - 389769468 * Real.sqrt 5146 +
    s * 102 * Real.sqrt (31 * steffenRadicandA)) / 51998549858

/-- Definitional equation for `SteffenPolyhedron.steffenBranchX`. -/
theorem steffenBranchX_def (s : ℝ) :
    steffenBranchX s =
      (258783870279 - 389769468 * Real.sqrt 5146 +
        s * 102 * Real.sqrt (31 * steffenRadicandA)) / 51998549858 := by rfl

/-- Signed $y$-coordinate branch (`s = ±1`) of the trilateration system for $v_6$. -/
noncomputable def steffenBranchY (s : ℝ) : ℝ :=
  (-89746193059 + 533205663 * Real.sqrt 5146 -
    s * 33 * Real.sqrt (31 * steffenRadicandA) -
    s * 11 * Real.sqrt (166 * steffenRadicandA)) / 25999274929

/-- Definitional equation for `SteffenPolyhedron.steffenBranchY`. -/
theorem steffenBranchY_def (s : ℝ) :
    steffenBranchY s =
      (-89746193059 + 533205663 * Real.sqrt 5146 -
        s * 33 * Real.sqrt (31 * steffenRadicandA) -
        s * 11 * Real.sqrt (166 * steffenRadicandA)) / 25999274929 := by rfl

/-- Signed $z$-coordinate branch (`s = ±1`) of the trilateration system for $v_6$. -/
noncomputable def steffenBranchZ (s : ℝ) : ℝ :=
  (6920764197 * Real.sqrt 31 + 714577358 * Real.sqrt 166 -
    s * 187 * Real.sqrt steffenRadicandA) / 25999274929

/-- Definitional equation for `SteffenPolyhedron.steffenBranchZ`. -/
theorem steffenBranchZ_def (s : ℝ) :
    steffenBranchZ s =
      (6920764197 * Real.sqrt 31 + 714577358 * Real.sqrt 166 -
        s * 187 * Real.sqrt steffenRadicandA) / 25999274929 := by rfl

/-- Exact radical vertex positions `0..8` ($v_1,\dots,v_9$) of Steffen's polyhedron $S_0$ in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def steffenVertex : Fin 9 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![0, -17 / 2, Real.sqrt 166 / 2]
  | 1 => WithLp.toLp 2 ![0, 17 / 2, Real.sqrt 166 / 2]
  | 2 => WithLp.toLp 2 ![-11 / 2, 0, 0]
  | 3 => WithLp.toLp 2 ![11 / 2, 0, 0]
  | 4 => WithLp.toLp 2 ![-steffenBranchX (-1), steffenBranchY (-1), steffenBranchZ (-1)]
  | 5 => WithLp.toLp 2 ![steffenBranchX 1, steffenBranchY 1, steffenBranchZ 1]
  | 6 => WithLp.toLp 2 ![-steffenBranchX 1, -steffenBranchY 1, steffenBranchZ 1]
  | 7 => WithLp.toLp 2 ![steffenBranchX (-1), -steffenBranchY (-1), steffenBranchZ (-1)]
  | 8 => WithLp.toLp 2 ![0, 0, -3 * Real.sqrt 31 / 2]

/-- Definitional equation for `SteffenPolyhedron.steffenVertex`. -/
theorem steffenVertex_def (i : Fin 9) :
    steffenVertex i =
      match i with
      | 0 => WithLp.toLp 2 ![0, -17 / 2, Real.sqrt 166 / 2]
      | 1 => WithLp.toLp 2 ![0, 17 / 2, Real.sqrt 166 / 2]
      | 2 => WithLp.toLp 2 ![-11 / 2, 0, 0]
      | 3 => WithLp.toLp 2 ![11 / 2, 0, 0]
      | 4 => WithLp.toLp 2 ![-steffenBranchX (-1), steffenBranchY (-1), steffenBranchZ (-1)]
      | 5 => WithLp.toLp 2 ![steffenBranchX 1, steffenBranchY 1, steffenBranchZ 1]
      | 6 => WithLp.toLp 2 ![-steffenBranchX 1, -steffenBranchY 1, steffenBranchZ 1]
      | 7 => WithLp.toLp 2 ![steffenBranchX (-1), -steffenBranchY (-1), steffenBranchZ (-1)]
      | 8 => WithLp.toLp 2 ![0, 0, -3 * Real.sqrt 31 / 2] := by rfl

/-- Coordinates `(0, -17/2, √166/2)` of vertex $v_1$ (`steffenVertex 0`). -/
@[simp, grind =]
theorem steffenVertex_zero :
    steffenVertex 0 = WithLp.toLp 2 ![0, -17 / 2, Real.sqrt 166 / 2] := by rfl

/-- Coordinates `(0, 17/2, √166/2)` of vertex $v_2$ (`steffenVertex 1`). -/
@[simp, grind =]
theorem steffenVertex_one :
    steffenVertex 1 = WithLp.toLp 2 ![0, 17 / 2, Real.sqrt 166 / 2] := by rfl

/-- Coordinates `(-11/2, 0, 0)` of vertex $v_3$ (`steffenVertex 2`). -/
@[simp, grind =]
theorem steffenVertex_two :
    steffenVertex 2 = WithLp.toLp 2 ![-11 / 2, 0, 0] := by rfl

/-- Coordinates `(11/2, 0, 0)` of vertex $v_4$ (`steffenVertex 3`). -/
@[simp, grind =]
theorem steffenVertex_three :
    steffenVertex 3 = WithLp.toLp 2 ![11 / 2, 0, 0] := by rfl

/-- Radical coordinates of vertex $v_5$ (`steffenVertex 4`). -/
@[simp, grind =]
theorem steffenVertex_four :
    steffenVertex 4 =
      WithLp.toLp 2 ![-steffenBranchX (-1), steffenBranchY (-1), steffenBranchZ (-1)] := by rfl

/-- Radical coordinates `(4)` of vertex $v_6$ (`steffenVertex 5`). -/
@[simp, grind =]
theorem steffenVertex_five :
    steffenVertex 5 =
      WithLp.toLp 2 ![steffenBranchX 1, steffenBranchY 1, steffenBranchZ 1] := by rfl

/-- Radical coordinates of vertex $v_7$ (`steffenVertex 6`). -/
@[simp, grind =]
theorem steffenVertex_six :
    steffenVertex 6 =
      WithLp.toLp 2 ![-steffenBranchX 1, -steffenBranchY 1, steffenBranchZ 1] := by rfl

/-- Radical coordinates of vertex $v_8$ (`steffenVertex 7`). -/
@[simp, grind =]
theorem steffenVertex_seven :
    steffenVertex 7 =
      WithLp.toLp 2 ![steffenBranchX (-1), -steffenBranchY (-1), steffenBranchZ (-1)] := by rfl

/-- Coordinates `(0, 0, -3√31/2)` of vertex $v_9$ (`steffenVertex 8`). -/
@[simp, grind =]
theorem steffenVertex_eight :
    steffenVertex 8 = WithLp.toLp 2 ![0, 0, -3 * Real.sqrt 31 / 2] := by rfl

/-! ### Radical Reduction Infrastructure -/

private lemma sqrt_5146_eq : Real.sqrt 5146 = Real.sqrt 31 * Real.sqrt 166 := by
  rw [← Real.sqrt_mul (by norm_num)]
  norm_num

private lemma sqrt_31_mul_A :
    Real.sqrt (31 * steffenRadicandA) = Real.sqrt 31 * Real.sqrt steffenRadicandA :=
  Real.sqrt_mul (by norm_num) steffenRadicandA

private lemma sqrt_166_mul_A :
    Real.sqrt (166 * steffenRadicandA) = Real.sqrt 166 * Real.sqrt steffenRadicandA :=
  Real.sqrt_mul (by norm_num) steffenRadicandA

private lemma sq_sqrt_31 : Real.sqrt 31 ^ 2 = 31 := Real.sq_sqrt (by norm_num)
private lemma cube_sqrt_31 : Real.sqrt 31 ^ 3 = 31 * Real.sqrt 31 := by
  linear_combination Real.sqrt 31 * sq_sqrt_31

private lemma sq_sqrt_166 : Real.sqrt 166 ^ 2 = 166 := Real.sq_sqrt (by norm_num)
private lemma cube_sqrt_166 : Real.sqrt 166 ^ 3 = 166 * Real.sqrt 166 := by
  linear_combination Real.sqrt 166 * sq_sqrt_166

private lemma sq_sqrt_A :
    Real.sqrt steffenRadicandA ^ 2 =
      23829556819105727 + 373057935372156 * (Real.sqrt 31 * Real.sqrt 166) := by
  rw [Real.sq_sqrt steffenRadicandA_pos.le, steffenRadicandA_def, sqrt_5146_eq]

private lemma steffenBranchX_rad (s : ℝ) :
    steffenBranchX s =
      (258783870279 - 389769468 * (Real.sqrt 31 * Real.sqrt 166) +
        s * 102 * (Real.sqrt 31 * Real.sqrt steffenRadicandA)) / 51998549858 := by
  rw [steffenBranchX_def, sqrt_5146_eq, sqrt_31_mul_A]

private lemma steffenBranchY_rad (s : ℝ) :
    steffenBranchY s =
      (-89746193059 + 533205663 * (Real.sqrt 31 * Real.sqrt 166) -
        s * 33 * (Real.sqrt 31 * Real.sqrt steffenRadicandA) -
        s * 11 * (Real.sqrt 166 * Real.sqrt steffenRadicandA)) / 25999274929 := by
  rw [steffenBranchY_def, sqrt_5146_eq, sqrt_31_mul_A, sqrt_166_mul_A]

/-! ### Exact Solution of System (2) -/

private lemma branch_linear_x (s : ℝ) :
    11 * steffenBranchX s = 159 / 2 - 3 * Real.sqrt 31 * steffenBranchZ s := by
  rw [steffenBranchX_rad, steffenBranchZ_def]
  ring_nf
  simp only [sq_sqrt_31]
  ring

private lemma branch_linear_y (s : ℝ) :
    17 * steffenBranchY s =
      (Real.sqrt 166 + 3 * Real.sqrt 31) * steffenBranchZ s - 88 := by
  rw [steffenBranchY_rad, steffenBranchZ_def]
  ring_nf
  simp only [sq_sqrt_31, sq_sqrt_166]
  ring

private lemma branch_eq2_third_sq {s : ℝ} (hs : s ^ 2 = 1) :
    steffenBranchX s ^ 2 + steffenBranchY s ^ 2 +
      (steffenBranchZ s + 3 * Real.sqrt 31 / 2) ^ 2 = 12 ^ 2 := by
  rw [steffenBranchX_rad, steffenBranchY_rad, steffenBranchZ_def]
  ring_nf
  simp only [hs, sq_sqrt_A, sq_sqrt_31, sq_sqrt_166]
  ring_nf
  simp only [sq_sqrt_31, sq_sqrt_166]
  ring

private lemma branch_satisfies_eq2_sq {s : ℝ} (hs : s ^ 2 = 1) :
    let p : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![steffenBranchX s, steffenBranchY s, steffenBranchZ s]
    (p 0 - steffenVertex 0 0) ^ 2 + (p 1 - steffenVertex 0 1) ^ 2 +
        (p 2 - steffenVertex 0 2) ^ 2 = 10 ^ 2 ∧
      (p 0 - steffenVertex 3 0) ^ 2 + (p 1 - steffenVertex 3 1) ^ 2 +
        (p 2 - steffenVertex 3 2) ^ 2 = 5 ^ 2 ∧
      (p 0 - steffenVertex 8 0) ^ 2 + (p 1 - steffenVertex 8 1) ^ 2 +
        (p 2 - steffenVertex 8 2) ^ 2 = 12 ^ 2 := by
  have hx := branch_linear_x s
  have hy := branch_linear_y s
  have h3 := branch_eq2_third_sq hs
  simp only [steffenVertex_zero, steffenVertex_three, steffenVertex_eight,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, by linear_combination h3⟩
  · linear_combination h3 + hy - (9 / 4 : ℝ) * sq_sqrt_31 + (1 / 4 : ℝ) * sq_sqrt_166
  · linear_combination h3 - hx - (9 / 4 : ℝ) * sq_sqrt_31

private lemma quadratic_branchZ_factor (z : ℝ) :
    (169445 - 726 * (Real.sqrt 31 * Real.sqrt 166)) *
      (289 * (159 / 2 - 3 * Real.sqrt 31 * z) ^ 2 +
        121 * ((Real.sqrt 166 + 3 * Real.sqrt 31) * z - 88) ^ 2 +
        34969 * ((z + 3 * Real.sqrt 31 / 2) ^ 2 - 144)) =
      25999274929 * (z - steffenBranchZ 1) * (z - steffenBranchZ (-1)) := by
  rw [steffenBranchZ_def, steffenBranchZ_def]
  ring_nf
  simp only [sq_sqrt_A, sq_sqrt_31, cube_sqrt_31, sq_sqrt_166, cube_sqrt_166]
  ring

/-- Complete characterization of the real solutions `p : EuclideanSpace ℝ (Fin 3)` to the squared
trilateration system `(2)` for $v_6$: the system has exactly the two solutions given by `s = 1`
and `s = -1`. -/
theorem steffenEq2_sq_iff {p : EuclideanSpace ℝ (Fin 3)} :
    ((p 0 - steffenVertex 0 0) ^ 2 + (p 1 - steffenVertex 0 1) ^ 2 +
        (p 2 - steffenVertex 0 2) ^ 2 = 10 ^ 2 ∧
      (p 0 - steffenVertex 3 0) ^ 2 + (p 1 - steffenVertex 3 1) ^ 2 +
        (p 2 - steffenVertex 3 2) ^ 2 = 5 ^ 2 ∧
      (p 0 - steffenVertex 8 0) ^ 2 + (p 1 - steffenVertex 8 1) ^ 2 +
        (p 2 - steffenVertex 8 2) ^ 2 = 12 ^ 2) ↔
      p = WithLp.toLp 2 ![steffenBranchX 1, steffenBranchY 1, steffenBranchZ 1] ∨
        p = WithLp.toLp 2 ![steffenBranchX (-1), steffenBranchY (-1), steffenBranchZ (-1)] := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    simp only [steffenVertex_zero, steffenVertex_three, steffenVertex_eight,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
    have hx : 11 * p 0 = 159 / 2 - 3 * Real.sqrt 31 * p 2 := by
      linear_combination h3 - h2 - (9 / 4 : ℝ) * sq_sqrt_31
    have hy : 17 * p 1 = (Real.sqrt 166 + 3 * Real.sqrt 31) * p 2 - 88 := by
      linear_combination h1 - h3 + (9 / 4 : ℝ) * sq_sqrt_31 - (1 / 4 : ℝ) * sq_sqrt_166
    have hez :
        289 * (159 / 2 - 3 * Real.sqrt 31 * p 2) ^ 2 +
          121 * ((Real.sqrt 166 + 3 * Real.sqrt 31) * p 2 - 88) ^ 2 +
          34969 * ((p 2 + 3 * Real.sqrt 31 / 2) ^ 2 - 144) = 0 := by
      rw [← hx, ← hy]
      linear_combination 34969 * h3
    have hfac : 25999274929 * (p 2 - steffenBranchZ 1) * (p 2 - steffenBranchZ (-1)) = 0 := by
      rw [← quadratic_branchZ_factor (p 2), hez, mul_zero]
    have hprod : (p 2 - steffenBranchZ 1) * (p 2 - steffenBranchZ (-1)) = 0 := by
      linarith
    rcases mul_eq_zero.mp hprod with hz1 | hz2
    · left
      have hz : p 2 = steffenBranchZ 1 := sub_eq_zero.mp hz1
      have hp0 : p 0 = steffenBranchX 1 := by
        linarith [hx, branch_linear_x 1, congrArg (3 * Real.sqrt 31 * ·) hz]
      have hp1 : p 1 = steffenBranchY 1 := by
        linarith [hy, branch_linear_y 1, congrArg ((Real.sqrt 166 + 3 * Real.sqrt 31) * ·) hz]
      ext k; fin_cases k
      · exact hp0
      · exact hp1
      · exact hz
    · right
      have hz : p 2 = steffenBranchZ (-1) := sub_eq_zero.mp hz2
      have hp0 : p 0 = steffenBranchX (-1) := by
        linarith [hx, branch_linear_x (-1), congrArg (3 * Real.sqrt 31 * ·) hz]
      have hp1 : p 1 = steffenBranchY (-1) := by
        linarith [hy, branch_linear_y (-1), congrArg ((Real.sqrt 166 + 3 * Real.sqrt 31) * ·) hz]
      ext k; fin_cases k
      · exact hp0
      · exact hp1
      · exact hz
  · rintro (rfl | rfl)
    · exact branch_satisfies_eq2_sq (by norm_num)
    · exact branch_satisfies_eq2_sq (by norm_num)

/-- Metric form of system `(2)`: a point `p : EuclideanSpace ℝ (Fin 3)` has distances `10`, `5`,
and `12` from $v_1, v_4, v_9$ (`steffenVertex 0`, `steffenVertex 3`, `steffenVertex 8`) if and
only if `p` equals one of the two radical branches `s = 1` or `s = -1`. -/
theorem steffenEq2_dist_iff {p : EuclideanSpace ℝ (Fin 3)} :
    (dist p (steffenVertex 0) = 10 ∧
      dist p (steffenVertex 3) = 5 ∧
      dist p (steffenVertex 8) = 12) ↔
      p = WithLp.toLp 2 ![steffenBranchX 1, steffenBranchY 1, steffenBranchZ 1] ∨
        p = WithLp.toLp 2 ![steffenBranchX (-1), steffenBranchY (-1), steffenBranchZ (-1)] := by
  rw [dist_eq_iff_coord_sq (by norm_num), dist_eq_iff_coord_sq (by norm_num),
    dist_eq_iff_coord_sq (by norm_num), steffenEq2_sq_iff]

/-! ### Certified Radical Enclosures, Orientation Selection (3), and Approximations (5) -/

private lemma sqrt_bounds_of_sq {a x b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo : a ^ 2 ≤ x) (hhi : x ≤ b ^ 2) : a ≤ Real.sqrt x ∧ Real.sqrt x ≤ b := by
  have hx : 0 ≤ x := le_trans (sq_nonneg a) hlo
  exact ⟨by rw [← Real.sqrt_sq ha]; exact Real.sqrt_le_sqrt hlo,
    by rw [← Real.sqrt_sq hb]; exact Real.sqrt_le_sqrt hhi⟩

private lemma sqrt_31_bounds :
    (55677643 / 10000000 : ℝ) ≤ Real.sqrt 31 ∧ Real.sqrt 31 ≤ 55677644 / 10000000 :=
  sqrt_bounds_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma sqrt_166_bounds :
    (128840987 / 10000000 : ℝ) ≤ Real.sqrt 166 ∧ Real.sqrt 166 ≤ 128840988 / 10000000 :=
  sqrt_bounds_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma sqrt_5146_bounds :
    (55677643 / 10000000 : ℝ) * (128840987 / 10000000) ≤ Real.sqrt 5146 ∧
      Real.sqrt 5146 ≤ (55677644 / 10000000 : ℝ) * (128840988 / 10000000) := by
  rw [sqrt_5146_eq]
  exact ⟨mul_le_mul sqrt_31_bounds.1 sqrt_166_bounds.1 (by norm_num) (by positivity),
    mul_le_mul sqrt_31_bounds.2 sqrt_166_bounds.2 (by positivity) (by norm_num)⟩

private lemma sqrt_A_bounds :
    (224924656 : ℝ) ≤ Real.sqrt steffenRadicandA ∧ Real.sqrt steffenRadicandA ≤ 224924658 := by
  obtain ⟨h5_lo, h5_hi⟩ := sqrt_5146_bounds
  refine sqrt_bounds_of_sq (by norm_num) (by norm_num) ?_ ?_
  · rw [steffenRadicandA_def]; linarith
  · rw [steffenRadicandA_def]; linarith

private lemma sqrt_31_A_bounds :
    (55677643 / 10000000 : ℝ) * 224924656 ≤ Real.sqrt (31 * steffenRadicandA) ∧
      Real.sqrt (31 * steffenRadicandA) ≤ (55677644 / 10000000 : ℝ) * 224924658 := by
  rw [sqrt_31_mul_A]
  exact ⟨mul_le_mul sqrt_31_bounds.1 sqrt_A_bounds.1 (by norm_num) (by positivity),
    mul_le_mul sqrt_31_bounds.2 sqrt_A_bounds.2 (by positivity) (by norm_num)⟩

private lemma sqrt_166_A_bounds :
    (128840987 / 10000000 : ℝ) * 224924656 ≤ Real.sqrt (166 * steffenRadicandA) ∧
      Real.sqrt (166 * steffenRadicandA) ≤ (128840988 / 10000000 : ℝ) * 224924658 := by
  rw [sqrt_166_mul_A]
  exact ⟨mul_le_mul sqrt_166_bounds.1 sqrt_A_bounds.1 (by norm_num) (by positivity),
    mul_le_mul sqrt_166_bounds.2 sqrt_A_bounds.2 (by positivity) (by norm_num)⟩

private lemma branch_one_bounds :
    (6895594 / 1000000 : ℝ) < steffenBranchX 1 ∧ steffenBranchX 1 < 6895595 / 1000000 ∧
      (-4796312 / 1000000 : ℝ) < steffenBranchY 1 ∧ steffenBranchY 1 < -4796311 / 1000000 ∧
      (218427 / 1000000 : ℝ) < steffenBranchZ 1 ∧ steffenBranchZ 1 < 218428 / 1000000 := by
  obtain ⟨h31_lo, h31_hi⟩ := sqrt_31_bounds
  obtain ⟨h166_lo, h166_hi⟩ := sqrt_166_bounds
  obtain ⟨h5_lo, h5_hi⟩ := sqrt_5146_bounds
  obtain ⟨hA_lo, hA_hi⟩ := sqrt_A_bounds
  obtain ⟨h31A_lo, h31A_hi⟩ := sqrt_31_A_bounds
  obtain ⟨h166A_lo, h166A_hi⟩ := sqrt_166_A_bounds
  rw [steffenBranchX_def, steffenBranchY_def, steffenBranchZ_def]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma branch_neg_one_bounds :
    (1982480 / 1000000 : ℝ) < steffenBranchX (-1) ∧ steffenBranchX (-1) < 1982481 / 1000000 ∧
      (834943 / 1000000 : ℝ) < steffenBranchY (-1) ∧ steffenBranchY (-1) < 834944 / 1000000 ∧
      (3453972 / 1000000 : ℝ) < steffenBranchZ (-1) ∧ steffenBranchZ (-1) < 3453973 / 1000000 := by
  obtain ⟨h31_lo, h31_hi⟩ := sqrt_31_bounds
  obtain ⟨h166_lo, h166_hi⟩ := sqrt_166_bounds
  obtain ⟨h5_lo, h5_hi⟩ := sqrt_5146_bounds
  obtain ⟨hA_lo, hA_hi⟩ := sqrt_A_bounds
  obtain ⟨h31A_lo, h31A_hi⟩ := sqrt_31_A_bounds
  obtain ⟨h166A_lo, h166A_hi⟩ := sqrt_166_A_bounds
  rw [steffenBranchX_def, steffenBranchY_def, steffenBranchZ_def]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma mixedProduct_plane_v1_v2_v4 (p : EuclideanSpace ℝ (Fin 3)) :
    crossProduct (steffenVertex 1 - steffenVertex 0).ofLp
        (steffenVertex 3 - steffenVertex 0).ofLp ⬝ᵥ
        (p - steffenVertex 0).ofLp =
      -(17 * Real.sqrt 166 / 2) * p 0 - (187 / 2) * (p 2 - Real.sqrt 166 / 2) := by
  simp only [steffenVertex_zero, steffenVertex_one, steffenVertex_three, cross_apply, dotProduct,
    Fin.sum_univ_three, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- The mixed product `((v_2 - v_1) × (v_4 - v_1)) · (v_3 - v_1)` from `(3)` is strictly
positive (`187 * √166 / 2 > 0`). -/
theorem steffen_mixedProduct_v3_pos :
    0 < crossProduct (steffenVertex 1 - steffenVertex 0).ofLp
      (steffenVertex 3 - steffenVertex 0).ofLp ⬝ᵥ
      (steffenVertex 2 - steffenVertex 0).ofLp := by
  rw [mixedProduct_plane_v1_v2_v4]
  simp only [steffenVertex_two, Matrix.cons_val_zero, Matrix.cons_val]
  have h166 : 0 < Real.sqrt 166 := by positivity
  linarith

/-- The mixed product `((v_2 - v_1) × (v_4 - v_1)) · (v_6 - v_1)` from `(3)` is strictly
negative, confirming that $v_6$ and $v_3$ lie in opposite halfspaces of the plane through
$v_1, v_2, v_4$. -/
theorem steffen_mixedProduct_v6_neg :
    crossProduct (steffenVertex 1 - steffenVertex 0).ofLp
      (steffenVertex 3 - steffenVertex 0).ofLp ⬝ᵥ
      (steffenVertex 5 - steffenVertex 0).ofLp < 0 := by
  rw [mixedProduct_plane_v1_v2_v4]
  simp only [steffenVertex_five, Matrix.cons_val_zero, Matrix.cons_val]
  obtain ⟨hx_lo, -, -, -, hz_lo, -⟩ := branch_one_bounds
  obtain ⟨h166_lo, h166_hi⟩ := sqrt_166_bounds
  nlinarith

/-- The alternative root `s = -1` of system `(2)` has strictly positive mixed product
`((v_2 - v_1) × (v_4 - v_1)) · (v''_6 - v_1) > 0`, lying on the same side of the plane
$(v_1, v_2, v_4)$ as $v_3$. -/
theorem steffen_mixedProduct_otherBranch_pos :
    0 < crossProduct (steffenVertex 1 - steffenVertex 0).ofLp
      (steffenVertex 3 - steffenVertex 0).ofLp ⬝ᵥ
      (WithLp.toLp 2 ![steffenBranchX (-1), steffenBranchY (-1), steffenBranchZ (-1)] -
        steffenVertex 0).ofLp := by
  rw [mixedProduct_plane_v1_v2_v4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val]
  obtain ⟨-, hx_hi, -, -, -, hz_hi⟩ := branch_neg_one_bounds
  obtain ⟨h166_lo, h166_hi⟩ := sqrt_166_bounds
  nlinarith

/-- Characterization of $v_6$ (`steffenVertex 5`) as the sole solution to trilateration system
`(2)` whose mixed product `(3)` has sign opposite to that of $v_3$. -/
theorem steffenVertex_five_eq_iff {p : EuclideanSpace ℝ (Fin 3)} :
    ((dist p (steffenVertex 0) = 10 ∧
      dist p (steffenVertex 3) = 5 ∧
      dist p (steffenVertex 8) = 12) ∧
      (crossProduct (steffenVertex 1 - steffenVertex 0).ofLp
          (steffenVertex 3 - steffenVertex 0).ofLp ⬝ᵥ
          (steffenVertex 2 - steffenVertex 0).ofLp) *
        (crossProduct (steffenVertex 1 - steffenVertex 0).ofLp
          (steffenVertex 3 - steffenVertex 0).ofLp ⬝ᵥ
          (p - steffenVertex 0).ofLp) < 0) ↔
      p = steffenVertex 5 := by
  rw [steffenEq2_dist_iff]
  constructor
  · rintro ⟨hp | hp, hsign⟩
    · exact hp
    · rw [hp] at hsign
      exact absurd hsign (not_lt_of_ge (mul_pos steffen_mixedProduct_v3_pos
        steffen_mixedProduct_otherBranch_pos).le)
  · rintro rfl
    exact ⟨Or.inl rfl,
      mul_neg_of_pos_of_neg steffen_mixedProduct_v3_pos steffen_mixedProduct_v6_neg⟩

/-- Uniqueness theorem for $v_6$ (`steffenVertex 5`): there exists a unique point in $\mathbb{R}^3$
satisfying system `(2)` and opposite mixed-product orientation `(3)` relative to $v_3$. -/
theorem existsUnique_steffenVertex_five :
    ∃! p : EuclideanSpace ℝ (Fin 3),
      (dist p (steffenVertex 0) = 10 ∧
        dist p (steffenVertex 3) = 5 ∧
        dist p (steffenVertex 8) = 12) ∧
      (crossProduct (steffenVertex 1 - steffenVertex 0).ofLp
          (steffenVertex 3 - steffenVertex 0).ofLp ⬝ᵥ
          (steffenVertex 2 - steffenVertex 0).ofLp) *
        (crossProduct (steffenVertex 1 - steffenVertex 0).ofLp
          (steffenVertex 3 - steffenVertex 0).ofLp ⬝ᵥ
          (p - steffenVertex 0).ofLp) < 0 :=
  ⟨steffenVertex 5, steffenVertex_five_eq_iff.mpr rfl, fun _ hp ↦ steffenVertex_five_eq_iff.mp hp⟩

/-- Certified coordinatewise `< 10⁻⁵` approximation `(5)` for $v_5$ (`steffenVertex 4`). -/
theorem steffenVertex_four_approx :
    |steffenVertex 4 0 - (-1.98248 : ℝ)| < 10⁻¹ ^ 5 ∧
      |steffenVertex 4 1 - 0.834943| < 10⁻¹ ^ 5 ∧
      |steffenVertex 4 2 - 3.45397| < 10⁻¹ ^ 5 := by
  obtain ⟨hx_lo, hx_hi, hy_lo, hy_hi, hz_lo, hz_hi⟩ := branch_neg_one_bounds
  simp only [steffenVertex_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Certified coordinatewise `< 10⁻⁵` approximation `(5)` for $v_6$ (`steffenVertex 5`). -/
theorem steffenVertex_five_approx :
    |steffenVertex 5 0 - 6.89559| < 10⁻¹ ^ 5 ∧
      |steffenVertex 5 1 - (-4.79631 : ℝ)| < 10⁻¹ ^ 5 ∧
      |steffenVertex 5 2 - 0.218428| < 10⁻¹ ^ 5 := by
  obtain ⟨hx_lo, hx_hi, hy_lo, hy_hi, hz_lo, hz_hi⟩ := branch_one_bounds
  simp only [steffenVertex_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Certified coordinatewise `< 10⁻⁵` approximation `(5)` for $v_7$ (`steffenVertex 6`). -/
theorem steffenVertex_six_approx :
    |steffenVertex 6 0 - (-6.89559 : ℝ)| < 10⁻¹ ^ 5 ∧
      |steffenVertex 6 1 - 4.79631| < 10⁻¹ ^ 5 ∧
      |steffenVertex 6 2 - 0.218428| < 10⁻¹ ^ 5 := by
  obtain ⟨hx_lo, hx_hi, hy_lo, hy_hi, hz_lo, hz_hi⟩ := branch_one_bounds
  simp only [steffenVertex_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Certified coordinatewise `< 10⁻⁵` approximation `(5)` for $v_8$ (`steffenVertex 7`). -/
theorem steffenVertex_seven_approx :
    |steffenVertex 7 0 - 1.98248| < 10⁻¹ ^ 5 ∧
      |steffenVertex 7 1 - (-0.834943 : ℝ)| < 10⁻¹ ^ 5 ∧
      |steffenVertex 7 2 - 3.45397| < 10⁻¹ ^ 5 := by
  obtain ⟨hx_lo, hx_hi, hy_lo, hy_hi, hz_lo, hz_hi⟩ := branch_neg_one_bounds
  simp only [steffenVertex_seven, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every entry of `steffenVertexScaledLo` is at most the corresponding entry of
`steffenVertexScaledHi`. -/
theorem steffenVertexScaledLo_le_hi (i : Fin 9) (k : Fin 3) :
    steffenVertexScaledLo i k ≤ steffenVertexScaledHi i k := by
  revert i k
  decide

/-- Every interval `[steffenVertexScaledLo i k, steffenVertexScaledHi i k]` has width at most
`1`. -/
theorem steffenVertexScaledHi_sub_lo_le_one (i : Fin 9) (k : Fin 3) :
    steffenVertexScaledHi i k - steffenVertexScaledLo i k ≤ 1 := by
  revert i k
  decide

/-- Tight integer-scaled bounds `lo ≤ 10000 * steffenVertex i k ≤ hi` for all `i : Fin 9` and
`k : Fin 3`. -/
theorem steffenVertex_scaled_bounds (i : Fin 9) (k : Fin 3) :
    (steffenVertexScaledLo i k : ℝ) ≤ 10000 * steffenVertex i k ∧
      10000 * steffenVertex i k ≤ (steffenVertexScaledHi i k : ℝ) := by
  obtain ⟨h31_lo, h31_hi⟩ := sqrt_31_bounds
  obtain ⟨h166_lo, h166_hi⟩ := sqrt_166_bounds
  obtain ⟨hx1_lo, hx1_hi, hy1_lo, hy1_hi, hz1_lo, hz1_hi⟩ := branch_one_bounds
  obtain ⟨hx2_lo, hx2_hi, hy2_lo, hy2_hi, hz2_lo, hz2_hi⟩ := branch_neg_one_bounds
  fin_cases i <;> fin_cases k <;>
    simp only [steffenVertex_def, steffenVertexScaledLo_def, steffenVertexScaledHi_def,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Int.cast_zero, Int.cast_neg, Int.cast_ofNat] <;>
    exact ⟨by linarith, by linarith⟩

/-! ### Exact Verification of All 21 Edge Lengths and Section 2 Properties (a), (b) -/

private def reflectX (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-p 0, p 1, p 2]

/-- Half-turn ($180^\circ$) rotation about the $z$-axis in $\mathbb{R}^3$. -/
@[expose] def steffenRotateZ (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-p 0, -p 1, p 2]

/-- Definitional equation for `SteffenPolyhedron.steffenRotateZ`. -/
theorem steffenRotateZ_def (p : EuclideanSpace ℝ (Fin 3)) :
    steffenRotateZ p = WithLp.toLp 2 ![-p 0, -p 1, p 2] := rfl

private lemma steffenVertex_rotateZ :
    steffenVertex 1 = steffenRotateZ (steffenVertex 0) ∧
      steffenVertex 2 = steffenRotateZ (steffenVertex 3) ∧
      steffenVertex 3 = steffenRotateZ (steffenVertex 2) ∧
      steffenVertex 6 = steffenRotateZ (steffenVertex 5) ∧
      steffenVertex 7 = steffenRotateZ (steffenVertex 4) ∧
      steffenVertex 8 = steffenRotateZ (steffenVertex 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext k; fin_cases k <;> dsimp [steffenRotateZ, steffenVertex] <;> ring)

private lemma dist_reflectX (p q : EuclideanSpace ℝ (Fin 3)) :
    dist (reflectX p) (reflectX q) = dist p q := by
  have hsq : dist (reflectX p) (reflectX q) ^ 2 = dist p q ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [reflectX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.dist_eq, sq_abs]
    ring
  nlinarith [dist_nonneg (x := reflectX p) (y := reflectX q), dist_nonneg (x := p) (y := q)]

/-- A half-turn about the z-axis preserves Euclidean distances. -/
lemma dist_steffenRotateZ (p q : EuclideanSpace ℝ (Fin 3)) :
    dist (steffenRotateZ p) (steffenRotateZ q) = dist p q := by
  have hsq : dist (steffenRotateZ p) (steffenRotateZ q) ^ 2 = dist p q ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [steffenRotateZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.dist_eq, sq_abs]
    ring
  nlinarith [dist_nonneg (x := steffenRotateZ p) (y := steffenRotateZ q),
    dist_nonneg (x := p) (y := q)]

private lemma dist_steffenVertex_four_five :
    dist (steffenVertex 4) (steffenVertex 5) = 11 := by
  rw [dist_eq_iff_coord_sq (by norm_num)]
  simp only [steffenVertex_four, steffenVertex_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, steffenBranchX_rad, steffenBranchY_rad, steffenBranchZ_def]
  ring_nf
  simp only [sq_sqrt_A, sq_sqrt_31, sq_sqrt_166]
  ring_nf
  simp only [sq_sqrt_31, sq_sqrt_166]
  ring

private lemma base_vertex_dists :
    dist (steffenVertex 0) (steffenVertex 1) = 17 ∧
      dist (steffenVertex 0) (steffenVertex 2) = 12 ∧
      dist (steffenVertex 0) (steffenVertex 3) = 12 ∧
      dist (steffenVertex 1) (steffenVertex 2) = 12 ∧
      dist (steffenVertex 1) (steffenVertex 3) = 12 ∧
      dist (steffenVertex 2) (steffenVertex 8) = 10 ∧
      dist (steffenVertex 3) (steffenVertex 8) = 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dist_eq_iff_coord_sq (by norm_num)]
    simp only [steffenVertex_zero, steffenVertex_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  · rw [dist_eq_iff_coord_sq (by norm_num)]
    simp only [steffenVertex_zero, steffenVertex_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring_nf; rw [sq_sqrt_166]; norm_num
  · rw [dist_eq_iff_coord_sq (by norm_num)]
    simp only [steffenVertex_zero, steffenVertex_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring_nf; rw [sq_sqrt_166]; norm_num
  · rw [dist_eq_iff_coord_sq (by norm_num)]
    simp only [steffenVertex_one, steffenVertex_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring_nf; rw [sq_sqrt_166]; norm_num
  · rw [dist_eq_iff_coord_sq (by norm_num)]
    simp only [steffenVertex_one, steffenVertex_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring_nf; rw [sq_sqrt_166]; norm_num
  · rw [dist_eq_iff_coord_sq (by norm_num)]
    simp only [steffenVertex_two, steffenVertex_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring_nf; rw [sq_sqrt_31]; norm_num
  · rw [dist_eq_iff_coord_sq (by norm_num)]
    simp only [steffenVertex_three, steffenVertex_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring_nf; rw [sq_sqrt_31]; norm_num

/-- Every edge `(a, b) ∈ steffenEdgePairs` of Steffen's polyhedron $S_0$ realizes its exact
prescribed edge length `steffenEdgeLength a b`. -/
theorem dist_steffenVertex_of_mem_steffenEdgePairs :
    ∀ p ∈ steffenEdgePairs, dist (steffenVertex p.1) (steffenVertex p.2) =
      steffenEdgeLength p.1 p.2 := by
  obtain ⟨d01, d02, d03, d12, d13, d28, d38⟩ := base_vertex_dists
  obtain ⟨hv1_rz, hv2_rz, hv3_rz, hv6_rz, hv7_rz, hv8_rz⟩ := steffenVertex_rotateZ
  have hbr1 :
      dist (steffenVertex 5) (steffenVertex 0) = 10 ∧
        dist (steffenVertex 5) (steffenVertex 3) = 5 ∧
        dist (steffenVertex 5) (steffenVertex 8) = 12 :=
    steffenEq2_dist_iff.mpr (Or.inl rfl)
  let qNeg : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![steffenBranchX (-1), steffenBranchY (-1), steffenBranchZ (-1)]
  have hbr2 :
      dist qNeg (steffenVertex 0) = 10 ∧
        dist qNeg (steffenVertex 3) = 5 ∧
        dist qNeg (steffenVertex 8) = 12 :=
    steffenEq2_dist_iff.mpr (Or.inr rfl)
  have hv4 : steffenVertex 4 = reflectX qNeg := by
    ext k; fin_cases k <;> simp [reflectX, qNeg]
  have hv0_rx : steffenVertex 0 = reflectX (steffenVertex 0) := by
    ext k; fin_cases k <;> simp [reflectX]
  have hv2_rx : steffenVertex 2 = reflectX (steffenVertex 3) := by
    ext k; fin_cases k
    · dsimp [reflectX, steffenVertex]; ring
    · rfl
    · rfl
  have hv8_rx : steffenVertex 8 = reflectX (steffenVertex 8) := by
    ext k; fin_cases k <;> simp [reflectX]
  have d04 : dist (steffenVertex 0) (steffenVertex 4) = 10 := by
    rw [hv0_rx, hv4, dist_reflectX, dist_comm]; exact hbr2.1
  have d24 : dist (steffenVertex 2) (steffenVertex 4) = 5 := by
    rw [hv2_rx, hv4, dist_reflectX, dist_comm]; exact hbr2.2.1
  have d48 : dist (steffenVertex 4) (steffenVertex 8) = 12 := by
    rw [hv4, hv8_rx, dist_reflectX]; exact hbr2.2.2
  have d05 : dist (steffenVertex 0) (steffenVertex 5) = 10 := by rw [dist_comm]; exact hbr1.1
  have d35 : dist (steffenVertex 3) (steffenVertex 5) = 5 := by rw [dist_comm]; exact hbr1.2.1
  have d58 : dist (steffenVertex 5) (steffenVertex 8) = 12 := hbr1.2.2
  have d45 : dist (steffenVertex 4) (steffenVertex 5) = 11 := dist_steffenVertex_four_five
  have d16 : dist (steffenVertex 1) (steffenVertex 6) = 10 := by
    rw [hv1_rz, hv6_rz, dist_steffenRotateZ]; exact d05
  have d26 : dist (steffenVertex 2) (steffenVertex 6) = 5 := by
    rw [hv2_rz, hv6_rz, dist_steffenRotateZ]; exact d35
  have d68 : dist (steffenVertex 6) (steffenVertex 8) = 12 := by
    rw [hv6_rz, hv8_rz, dist_steffenRotateZ]; exact d58
  have d17 : dist (steffenVertex 1) (steffenVertex 7) = 10 := by
    rw [hv1_rz, hv7_rz, dist_steffenRotateZ]; exact d04
  have d37 : dist (steffenVertex 3) (steffenVertex 7) = 5 := by
    rw [hv3_rz, hv7_rz, dist_steffenRotateZ]; exact d24
  have d78 : dist (steffenVertex 7) (steffenVertex 8) = 12 := by
    rw [hv7_rz, hv8_rz, dist_steffenRotateZ]; exact d48
  have d67 : dist (steffenVertex 6) (steffenVertex 7) = 11 := by
    rw [hv6_rz, hv7_rz, dist_steffenRotateZ, dist_comm]; exact d45
  rw [steffenEdgePairs_def]
  rintro ⟨a, b⟩ hp
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [d01, d02, d03, d04, d05, d12, d13, d16, d17, d24, d26, d28, d35, d37, d38,
      d45, d48, d58, d67, d68, d78, steffenEdgeLength_def]
    norm_num

private lemma dist_eq_steffenEdgeLength_of_mem_pairs {v : Fin 9 → EuclideanSpace ℝ (Fin 3)}
    (hdist : ∀ p ∈ steffenEdgePairs, dist (v p.1) (v p.2) = steffenEdgeLength p.1 p.2)
    (i j : Fin 9) (hmem : ({i, j} : Finset (Fin 9)) ∈ steffenComplex) (hij : i ≠ j) :
    dist (v i) (v j) = steffenEdgeLength i j := by
  obtain ⟨⟨a, b⟩, hp, heq⟩ :=
    (mem_steffenComplex_card_two_iff {i, j}).mp ⟨hmem, Finset.card_pair hij⟩
  have hij_mem : i ∈ ({a, b} : Finset (Fin 9)) ∧ j ∈ ({a, b} : Finset (Fin 9)) := by
    rw [← heq]
    exact ⟨Finset.mem_insert_self i {j}, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hij_mem
  rcases hij_mem with ⟨rfl | rfl, rfl | rfl⟩
  · exact absurd rfl hij
  · exact hdist (i, j) hp
  · rw [dist_comm, steffenEdgeLength_symm]
    exact hdist (j, i) hp
  · exact absurd rfl hij

/-- Every $1$-simplex `{i, j}` (`i ≠ j`) of `steffenComplex` has Euclidean distance
`dist (steffenVertex i) (steffenVertex j) = steffenEdgeLength i j`. -/
theorem dist_steffenVertex_eq_steffenEdgeLength (i j : Fin 9)
    (hmem : ({i, j} : Finset (Fin 9)) ∈ steffenComplex) (hij : i ≠ j) :
    dist (steffenVertex i) (steffenVertex j) = steffenEdgeLength i j :=
  dist_eq_steffenEdgeLength_of_mem_pairs dist_steffenVertex_of_mem_steffenEdgePairs i j hmem hij

/-- Adjacency form of the $21$ edge-length identities on `steffenComplex.oneSkeleton`. -/
theorem dist_steffenVertex_of_adj {i j : Fin 9} (hadj : steffenComplex.oneSkeleton.Adj i j) :
    dist (steffenVertex i) (steffenVertex j) = steffenEdgeLength i j := by
  rw [AbstractSimplicialComplex.oneSkeleton_adj] at hadj
  exact dist_steffenVertex_eq_steffenEdgeLength i j hadj.2 hadj.1

/-- Section 2 property `(a)`: the spatial distance between $v_3$ (`steffenVertex 2`) and $v_4$
(`steffenVertex 3`) equals `11`. -/
theorem dist_steffenVertex_two_three : dist (steffenVertex 2) (steffenVertex 3) = 11 := by
  rw [dist_eq_iff_coord_sq (by norm_num)]
  simp only [steffenVertex_two, steffenVertex_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num

/-- Section 2 property `(a)`: vertices $v_3$ and $v_4$ (`2` and `3`) do not form an edge of
`steffenComplex`. -/
theorem pair_two_three_notMem_steffenComplex : ({2, 3} : Finset (Fin 9)) ∉ steffenComplex := by
  intro hmem
  have hpos : 0 < steffenEdgeLength 2 3 :=
    (steffenEdgeLength_pos_iff 2 3).mpr
      (AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨by decide, hmem⟩)
  rw [steffenEdgeLength_def] at hpos
  norm_num at hpos

/-- Section 2 property `(b)`: `steffenCircleGamma` coincides with the intersection of the two
spheres of radius `10` centered at `steffenVertex 2` ($v_3$) and `steffenVertex 3` ($v_4$). -/
theorem steffenCircleGamma_eq_sphere_inter :
    steffenCircleGamma =
      {p | dist p (steffenVertex 2) = 10 ∧ dist p (steffenVertex 3) = 10} := by
  rw [steffenCircleGamma_def, steffenVertex_two, steffenVertex_three]

/-- Section 2 property `(b)`: vertex $v_9$ (`steffenVertex 8`) lies on the circle
`steffenCircleGamma`. -/
theorem steffenVertex_eight_mem_steffenCircleGamma : steffenVertex 8 ∈ steffenCircleGamma := by
  rw [mem_steffenCircleGamma_iff_coords]
  simp only [steffenVertex_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    true_and]
  ring_nf
  rw [sq_sqrt_31]
  norm_num

/-! ### Facewise Cross-Product Nonvanishing and Affine Independence -/

private lemma four_mul_crossProduct_self_eq_heron (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    4 * (crossProduct (p₁ - p₀).ofLp (p₂ - p₀).ofLp ⬝ᵥ
        crossProduct (p₁ - p₀).ofLp (p₂ - p₀).ofLp) =
      4 * dist p₀ p₁ ^ 2 * dist p₀ p₂ ^ 2 -
        (dist p₀ p₁ ^ 2 + dist p₀ p₂ ^ 2 - dist p₁ p₂ ^ 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, WithLp.ofLp_sub, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.dist_eq, sq_abs]
  ring

private lemma steffenTriangleTuples_sorted :
    ∀ t ∈ steffenTriangleTuples, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
  have hall : (steffenTriangleTuples.all fun t ↦ decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) = true := by
    rw [steffenTriangleTuples_def]
    decide
  exact fun t ht ↦ of_decide_eq_true (List.all_eq_true.mp hall t ht)

private lemma heron_steffenTriangleTuples_pos :
    ∀ t ∈ steffenTriangleTuples,
      0 < 4 * steffenEdgeLength t.1 t.2.1 ^ 2 * steffenEdgeLength t.1 t.2.2 ^ 2 -
        (steffenEdgeLength t.1 t.2.1 ^ 2 + steffenEdgeLength t.1 t.2.2 ^ 2 -
          steffenEdgeLength t.2.1 t.2.2 ^ 2) ^ 2 := by
  rw [steffenTriangleTuples_def]
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [steffenEdgeLength_def]
    norm_num

private lemma crossProduct_ne_zero_of_dist_eq_steffenEdgeLength
    {v : Fin 9 → EuclideanSpace ℝ (Fin 3)}
    (hdist : ∀ p ∈ steffenEdgePairs, dist (v p.1) (v p.2) = steffenEdgeLength p.1 p.2) :
    ∀ t ∈ steffenTriangleTuples,
      crossProduct (v t.2.1 - v t.1).ofLp (v t.2.2 - v t.1).ofLp ≠ 0 := by
  intro t ht hzero
  obtain ⟨h12, h23⟩ := steffenTriangleTuples_sorted t ht
  have h13 : t.1 < t.2.2 := h12.trans h23
  have hm12 : ({t.1, t.2.1} : Finset (Fin 9)) ∈ steffenComplex :=
    mem_steffenComplex_iff.mpr ⟨Finset.insert_nonempty _ _, t, ht, by intro x hx; aesop⟩
  have hm13 : ({t.1, t.2.2} : Finset (Fin 9)) ∈ steffenComplex :=
    mem_steffenComplex_iff.mpr ⟨Finset.insert_nonempty _ _, t, ht, by intro x hx; aesop⟩
  have hm23 : ({t.2.1, t.2.2} : Finset (Fin 9)) ∈ steffenComplex :=
    mem_steffenComplex_iff.mpr ⟨Finset.insert_nonempty _ _, t, ht, by intro x hx; aesop⟩
  have d12 := dist_eq_steffenEdgeLength_of_mem_pairs hdist t.1 t.2.1 hm12 h12.ne
  have d13 := dist_eq_steffenEdgeLength_of_mem_pairs hdist t.1 t.2.2 hm13 h13.ne
  have d23 := dist_eq_steffenEdgeLength_of_mem_pairs hdist t.2.1 t.2.2 hm23 h23.ne
  have hheron := four_mul_crossProduct_self_eq_heron (v t.1) (v t.2.1) (v t.2.2)
  rw [hzero, zero_dotProduct, mul_zero, d12, d13, d23] at hheron
  linarith [heron_steffenTriangleTuples_pos t ht]

/-- Every triangular face `(a, b, c) ∈ steffenTriangleTuples` of $S_0$ has a nonzero edge cross
product, certifying geometric nondegeneracy of all $14$ faces. -/
theorem steffenVertex_crossProduct_ne_zero_of_mem_steffenTriangleTuples :
    ∀ t ∈ steffenTriangleTuples,
      crossProduct (steffenVertex t.2.1 - steffenVertex t.1).ofLp
        (steffenVertex t.2.2 - steffenVertex t.1).ofLp ≠ 0 :=
  crossProduct_ne_zero_of_dist_eq_steffenEdgeLength dist_steffenVertex_of_mem_steffenEdgePairs

private lemma affineIndependent_triple_of_crossProduct_ne_zero
    {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hcp : crossProduct (p₁ - p₀).ofLp (p₂ - p₀).ofLp ≠ 0) :
    AffineIndependent ℝ ![p₀, p₁, p₂] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨x, hx⟩; fin_cases x
    · exact (hx rfl).elim
    · simp
    · simp
  change ∑ x ∈ (Finset.univ : Finset {x : Fin 3 // x ≠ 0}),
    g x • (![p₀, p₁, p₂] x -ᵥ ![p₀, p₁, p₂] 0) = 0 at hg
  rw [huniv, Finset.sum_pair (by decide)] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, vsub_eq_sub] at hg
  have hg_lp : g ⟨1, by decide⟩ • (p₁ - p₀).ofLp + g ⟨2, by decide⟩ • (p₂ - p₀).ofLp = 0 := by
    simpa only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero] using
      congrArg WithLp.ofLp hg
  have hg1 : g ⟨1, by decide⟩ = 0 := by
    have hc : crossProduct (g ⟨1, by decide⟩ • (p₁ - p₀).ofLp +
        g ⟨2, by decide⟩ • (p₂ - p₀).ofLp) (p₂ - p₀).ofLp = 0 := by
      rw [hg_lp, map_zero, LinearMap.zero_apply]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self,
      smul_zero, add_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_right hcp
  have hg2 : g ⟨2, by decide⟩ = 0 := by
    have hc : crossProduct (p₁ - p₀).ofLp (g ⟨1, by decide⟩ • (p₁ - p₀).ofLp +
        g ⟨2, by decide⟩ • (p₂ - p₀).ofLp) = 0 := by
      rw [hg_lp, map_zero]
    simp only [map_add, map_smul, cross_self, smul_zero, zero_add] at hc
    exact (smul_eq_zero.mp hc).resolve_right hcp
  rcases i with ⟨x, hx⟩
  fin_cases x
  · exact (hx rfl).elim
  · exact hg1
  · exact hg2

/-- Any vertex map `v : Fin 9 → EuclideanSpace ℝ (Fin 3)` realizing all $21$ edge lengths of
`steffenEdgePairs` restricts to an affinely independent family on every simplex
`σ ∈ steffenComplex`. -/
theorem affineIndependent_of_mem_steffenComplex_of_dist_eq_steffenEdgeLength
    {v : Fin 9 → EuclideanSpace ℝ (Fin 3)}
    (hdist : ∀ p ∈ steffenEdgePairs, dist (v p.1) (v p.2) = steffenEdgeLength p.1 p.2) :
    ∀ σ ∈ steffenComplex, AffineIndependent ℝ (fun i : σ ↦ v i.val) := by
  intro σ hσ
  obtain ⟨_, t, ht, hsub⟩ := mem_steffenComplex_iff.mp hσ
  obtain ⟨h12, h23⟩ := steffenTriangleTuples_sorted t ht
  have h13 : t.1 < t.2.2 := h12.trans h23
  have haff3 : AffineIndependent ℝ ![v t.1, v t.2.1, v t.2.2] :=
    affineIndependent_triple_of_crossProduct_ne_zero
      (crossProduct_ne_zero_of_dist_eq_steffenEdgeLength hdist t ht)
  let idx : σ → Fin 3 := fun x ↦
    if x.val = t.1 then 0 else if x.val = t.2.1 then 1 else 2
  have hidx_val : ∀ x : σ, ![t.1, t.2.1, t.2.2] (idx x) = x.val := by
    intro ⟨x, hx⟩
    have hxt := hsub hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxt
    rcases hxt with rfl | rfl | rfl
    · simp [idx]
    · simp [idx, h12.ne']
    · simp [idx, h13.ne', h23.ne']
  have hinj : Function.Injective idx := fun x y hxy ↦
    Subtype.ext ((hidx_val x).symm.trans ((congrArg ![t.1, t.2.1, t.2.2] hxy).trans (hidx_val y)))
  have hcomp : (fun i : σ ↦ v i.val) = ![v t.1, v t.2.1, v t.2.2] ∘ idx := by
    ext x : 1
    change v x.val = ![v t.1, v t.2.1, v t.2.2] (idx x)
    have h := congrArg v (hidx_val x)
    generalize hk : idx x = k
    rw [hk] at h
    fin_cases k <;> simpa using h.symm
  rw [hcomp]
  exact haff3.comp_embedding ⟨idx, hinj⟩

/-- Every simplex `σ ∈ steffenComplex` has affinely independent vertices under `steffenVertex`. -/
theorem steffenVertex_affineIndependent_of_mem_steffenComplex :
    ∀ σ ∈ steffenComplex, AffineIndependent ℝ (fun i : σ ↦ steffenVertex i.val) :=
  affineIndependent_of_mem_steffenComplex_of_dist_eq_steffenEdgeLength
    dist_steffenVertex_of_mem_steffenEdgePairs

/-! ### Section 4 Exact Enclosed Volume Identity -/

/-- Signed volume enclosed by the oriented triangulation `steffenOrientedFaces` under a vertex
placement `v : Fin 9 → EuclideanSpace ℝ (Fin 3)`, defined as the sum of the $14$ signed
origin-pyramid volumes. -/
noncomputable def steffenSignedVolume (v : Fin 9 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (steffenOrientedFaces.map fun f ↦
    EuclideanGeometry.signedTriOriginVol (fun k ↦ (v (f k)).ofLp)).sum

/-- Definitional equation for `SteffenPolyhedron.steffenSignedVolume`. -/
theorem steffenSignedVolume_def (v : Fin 9 → EuclideanSpace ℝ (Fin 3)) :
    steffenSignedVolume v =
      (steffenOrientedFaces.map fun f ↦
        EuclideanGeometry.signedTriOriginVol (fun k ↦ (v (f k)).ofLp)).sum := by rfl

/-- Enclosed volume `|steffenSignedVolume v|` of the oriented triangulation
`steffenOrientedFaces`. -/
noncomputable def steffenVolume (v : Fin 9 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  |steffenSignedVolume v|

/-- Definitional equation for `SteffenPolyhedron.steffenVolume`. -/
theorem steffenVolume_def (v : Fin 9 → EuclideanSpace ℝ (Fin 3)) :
    steffenVolume v = |steffenSignedVolume v| := by rfl

/-- Coordinate expansion of the determinant of three rows in dimension three. -/
lemma det3_of_fn (a b c : Fin 3 → ℝ) :
    Matrix.det ![a, b, c] = a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2
      + a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0 :=
  Matrix.det_fin_three (Matrix.of ![a, b, c])

/-- A common half-turn about the z-axis preserves the signed volume with apex at the origin. -/
lemma signedTriOriginVol_rotateZ (a b c : EuclideanSpace ℝ (Fin 3)) :
    EuclideanGeometry.signedTriOriginVol
        ![(steffenRotateZ a).ofLp, (steffenRotateZ b).ofLp, (steffenRotateZ c).ofLp] =
      EuclideanGeometry.signedTriOriginVol ![a.ofLp, b.ofLp, c.ofLp] := by
  rw [EuclideanGeometry.signedTriOriginVol_def, EuclideanGeometry.signedTriOriginVol_def,
    det3_of_fn, det3_of_fn]
  simp only [steffenRotateZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    WithLp.ofLp_toLp]
  ring

private lemma sqrt_166_eq_sqrt_2_mul_sqrt_83 :
    Real.sqrt 166 = Real.sqrt 2 * Real.sqrt 83 := by
  rw [← Real.sqrt_mul (by norm_num)]
  norm_num

private lemma vol_target_eq :
    187 * Real.sqrt 83 / (6 * Real.sqrt 2) = 187 * Real.sqrt 166 / 12 := by
  rw [sqrt_166_eq_sqrt_2_mul_sqrt_83]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [h2]
  ring_nf
  rw [hsq2]
  ring

private lemma steffen_bricard_lobe_signedVol_eq_zero :
    EuclideanGeometry.signedTriOriginVol
        (fun k ↦ (steffenVertex (![0, 2, 4] k)).ofLp) +
      EuclideanGeometry.signedTriOriginVol
        (fun k ↦ (steffenVertex (![0, 4, 5] k)).ofLp) +
      EuclideanGeometry.signedTriOriginVol
        (fun k ↦ (steffenVertex (![0, 5, 3] k)).ofLp) +
      EuclideanGeometry.signedTriOriginVol
        (fun k ↦ (steffenVertex (![2, 8, 4] k)).ofLp) +
      EuclideanGeometry.signedTriOriginVol
        (fun k ↦ (steffenVertex (![4, 8, 5] k)).ofLp) +
      EuclideanGeometry.signedTriOriginVol
        (fun k ↦ (steffenVertex (![3, 5, 8] k)).ofLp) = 0 := by
  have heq (a b c : Fin 9) :
      (fun k : Fin 3 ↦ (steffenVertex (![a, b, c] k)).ofLp) =
        ![(steffenVertex a).ofLp, (steffenVertex b).ofLp, (steffenVertex c).ofLp] := by
    ext k j; fin_cases k <;> rfl
  simp only [heq, EuclideanGeometry.signedTriOriginVol_def, det3_of_fn, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, steffenVertex_zero, steffenVertex_two,
    steffenVertex_three, steffenVertex_four, steffenVertex_five, steffenVertex_eight,
    WithLp.ofLp_toLp, steffenBranchX_rad, steffenBranchY_rad, steffenBranchZ_def]
  ring_nf
  simp only [sq_sqrt_A, sq_sqrt_31, cube_sqrt_31, sq_sqrt_166, cube_sqrt_166]
  ring_nf
  simp only [sq_sqrt_31, sq_sqrt_166]
  ring

/-- The signed volume of Steffen's polyhedron $S_0$ with respect to `steffenOrientedFaces` equals
$187\sqrt{83} / (6\sqrt{2})$. -/
theorem steffenSignedVolume_steffenVertex :
    steffenSignedVolume steffenVertex = 187 * Real.sqrt 83 / (6 * Real.sqrt 2) := by
  have heq (a b c : Fin 9) :
      (fun k : Fin 3 ↦ (steffenVertex (![a, b, c] k)).ofLp) =
        ![(steffenVertex a).ofLp, (steffenVertex b).ofLp, (steffenVertex c).ofLp] := by
    ext k j; fin_cases k <;> rfl
  obtain ⟨hv1_rz, hv2_rz, hv3_rz, hv6_rz, hv7_rz, hv8_rz⟩ := steffenVertex_rotateZ
  have hlobe1 := steffen_bricard_lobe_signedVol_eq_zero
  simp only [heq] at hlobe1
  have hlobe2 :
      EuclideanGeometry.signedTriOriginVol
          ![(steffenVertex 1).ofLp, (steffenVertex 6).ofLp, (steffenVertex 2).ofLp] +
        EuclideanGeometry.signedTriOriginVol
          ![(steffenVertex 1).ofLp, (steffenVertex 7).ofLp, (steffenVertex 6).ofLp] +
        EuclideanGeometry.signedTriOriginVol
          ![(steffenVertex 1).ofLp, (steffenVertex 3).ofLp, (steffenVertex 7).ofLp] +
        EuclideanGeometry.signedTriOriginVol
          ![(steffenVertex 2).ofLp, (steffenVertex 6).ofLp, (steffenVertex 8).ofLp] +
        EuclideanGeometry.signedTriOriginVol
          ![(steffenVertex 6).ofLp, (steffenVertex 7).ofLp, (steffenVertex 8).ofLp] +
        EuclideanGeometry.signedTriOriginVol
          ![(steffenVertex 3).ofLp, (steffenVertex 8).ofLp, (steffenVertex 7).ofLp] = 0 := by
    rw [hv1_rz, hv6_rz, hv7_rz,
      show ![(steffenRotateZ (steffenVertex 0)).ofLp, (steffenRotateZ (steffenVertex 5)).ofLp,
          (steffenVertex 2).ofLp] =
        ![(steffenRotateZ (steffenVertex 0)).ofLp, (steffenRotateZ (steffenVertex 5)).ofLp,
          (steffenRotateZ (steffenVertex 3)).ofLp] by rw [← hv2_rz],
      show ![(steffenRotateZ (steffenVertex 0)).ofLp, (steffenVertex 3).ofLp,
          (steffenRotateZ (steffenVertex 4)).ofLp] =
        ![(steffenRotateZ (steffenVertex 0)).ofLp, (steffenRotateZ (steffenVertex 2)).ofLp,
          (steffenRotateZ (steffenVertex 4)).ofLp] by rw [← hv3_rz],
      show ![(steffenVertex 2).ofLp, (steffenRotateZ (steffenVertex 5)).ofLp,
          (steffenVertex 8).ofLp] =
        ![(steffenRotateZ (steffenVertex 3)).ofLp, (steffenRotateZ (steffenVertex 5)).ofLp,
          (steffenRotateZ (steffenVertex 8)).ofLp] by rw [← hv2_rz, ← hv8_rz],
      show ![(steffenRotateZ (steffenVertex 5)).ofLp, (steffenRotateZ (steffenVertex 4)).ofLp,
          (steffenVertex 8).ofLp] =
        ![(steffenRotateZ (steffenVertex 5)).ofLp, (steffenRotateZ (steffenVertex 4)).ofLp,
          (steffenRotateZ (steffenVertex 8)).ofLp] by rw [← hv8_rz],
      show ![(steffenVertex 3).ofLp, (steffenVertex 8).ofLp,
          (steffenRotateZ (steffenVertex 4)).ofLp] =
        ![(steffenRotateZ (steffenVertex 2)).ofLp, (steffenRotateZ (steffenVertex 8)).ofLp,
          (steffenRotateZ (steffenVertex 4)).ofLp] by rw [← hv3_rz, ← hv8_rz]]
    simp only [signedTriOriginVol_rotateZ]
    have hcyc :
        EuclideanGeometry.signedTriOriginVol
          ![(steffenVertex 5).ofLp, (steffenVertex 4).ofLp, (steffenVertex 8).ofLp] =
        EuclideanGeometry.signedTriOriginVol
          ![(steffenVertex 4).ofLp, (steffenVertex 8).ofLp, (steffenVertex 5).ofLp] := by
      simp only [EuclideanGeometry.signedTriOriginVol_def, det3_of_fn, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    linarith [hlobe1, hcyc]
  have htop :
      EuclideanGeometry.signedTriOriginVol
          ![(steffenVertex 0).ofLp, (steffenVertex 1).ofLp, (steffenVertex 2).ofLp] +
        EuclideanGeometry.signedTriOriginVol
          ![(steffenVertex 0).ofLp, (steffenVertex 3).ofLp, (steffenVertex 1).ofLp] =
        187 * Real.sqrt 166 / 12 := by
    simp only [EuclideanGeometry.signedTriOriginVol_def, det3_of_fn, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, steffenVertex_zero, steffenVertex_one,
      steffenVertex_two, steffenVertex_three, WithLp.ofLp_toLp]
    ring
  rw [vol_target_eq, steffenSignedVolume_def, steffenOrientedFaces_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, heq]
  linarith [htop, hlobe1, hlobe2]

/-- The enclosed volume of Steffen's polyhedron $S_0$ equals $187\sqrt{83} / (6\sqrt{2})$. -/
theorem steffenVolume_steffenVertex :
    steffenVolume steffenVertex = 187 * Real.sqrt 83 / (6 * Real.sqrt 2) := by
  rw [steffenVolume_def, steffenSignedVolume_steffenVertex, abs_of_nonneg (by positivity)]

/-- Signed volume of the tetrahedron $\{v_1, v_2, v_3, v_4\}$ (`steffenVertex 0..3`):
`signedTetVolume = -187 * √83 / (6 * √2)`. -/
theorem signedTetVolume_steffenVertex_firstFour :
    EuclideanGeometry.signedTetVolume (fun k ↦ (steffenVertex (k.castAdd 5)).ofLp) =
      -(187 * Real.sqrt 83 / (6 * Real.sqrt 2)) := by
  rw [vol_target_eq, EuclideanGeometry.signedTetVolume_def, det3_of_fn]
  have h0 : (0 : Fin 4).castAdd 5 = (0 : Fin 9) := rfl
  have h1 : (1 : Fin 4).castAdd 5 = (1 : Fin 9) := rfl
  have h2 : (2 : Fin 4).castAdd 5 = (2 : Fin 9) := rfl
  have h3 : (3 : Fin 4).castAdd 5 = (3 : Fin 9) := rfl
  simp only [Pi.sub_apply, h0, h1, h2, h3, steffenVertex_zero, steffenVertex_one,
    steffenVertex_two, steffenVertex_three, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The unsigned volume of the tetrahedron $\{v_1, v_2, v_3, v_4\}$ (`steffenVertex 0..3`) equals
$187\sqrt{83} / (6\sqrt{2})$. -/
theorem abs_signedTetVolume_steffenVertex_firstFour :
    |EuclideanGeometry.signedTetVolume (fun k ↦ (steffenVertex (k.castAdd 5)).ofLp)| =
      187 * Real.sqrt 83 / (6 * Real.sqrt 2) := by
  rw [signedTetVolume_steffenVertex_firstFour, abs_neg, abs_of_nonneg (by positivity)]

/-- Section 4 volume coincidence: the volume of Steffen's polyhedron $S_0$ equals the volume of
the tetrahedron $\{v_1, v_2, v_3, v_4\}$. -/
theorem steffenVolume_steffenVertex_eq_abs_signedTetVolume :
    steffenVolume steffenVertex =
      |EuclideanGeometry.signedTetVolume (fun k ↦ (steffenVertex (k.castAdd 5)).ofLp)| := by
  rw [steffenVolume_steffenVertex, abs_signedTetVolume_steffenVertex_firstFour]

end

end SteffenPolyhedron
