/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
/- Copied from https://github.com/google-deepmind/formal-papers-2024,
commit 386f845dce130a8604f86e8df99303918c544a9f:
  `arxiv/2406.14147/Papers/arxiv_2406_14147/Steffen.lean`.
Modified for Lean Pool: module paths and the namespace `FlexibleDihedralAngles`. -/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Alexandrov, Evgenii Volokitin, "A
   flexible polyhedron without self-intersections in Euclidean 3-space, all of whose dihedral
   angles change during a flex", arXiv:2406.14147 (v2), https://arxiv.org/abs/2406.14147v2, DOI:
   https://doi.org/10.1134/S003744662406003X. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import LeanPool.FlexibleDihedralAngles.Flex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Embeddedness and Flexibility of $\mathscr{S}$ and the Four-Parameter Flex of $\mathscr{P}$

Exact radical coordinates, half-turn symmetry, edge lengths on all $21$ edges, scale-$1000$ integer
interval enclosures, orientation-determinant non-vanishing, embeddedness without
self-intersections, sphere homeomorphism, open stability, and explicit $1$-parameter spatial
flexibility for the unmodified Steffen polyhedron $\mathscr{S}$, plus the four-parameter flex
family of $\mathscr{P}$, under standard Lean axioms.

## Main definitions and results
- **Unmodified Steffen polyhedron $\mathscr{S}$**: `steffenC2`, `steffenA2`, `steffenB1`,
  `steffenRotL`, `steffenA2b`, `steffenB1b`, `steffenPos`, `steffenRotL_steffen_invariant`,
  `steffenB1_eq_bricardOppositeVertex`, `dist_steffenC2_steffenT2` .. `dist_steffenA2b_steffenB1b`,
  `dist_steffenPos_eq_modSteffenPos_of_ne`, `steffenBoxLo`, `steffenBoxHi`, `steffenPos_mem_box`,
  `isStep34Certified_steffen`, `steffen_no_exceptional_cases`, `affineIndependent_face_steffen`,
  `hasNoSelfIntersections_steffen`, `nonempty_homeomorph_sphere_steffen`, and
  `eventually_hasNoSelfIntersections_steffen`.
- **One-parameter flex of $\mathscr{S}$**: `steffenC2Curve`, `steffenA2Curve`, `steffenB1Curve`,
  `steffenA2bCurve`, `steffenB1bCurve`, `steffenFlex`, `steffenFlexRadius`,
  `steffenFlexRadius_pos`, `dist_steffenFlex_eq_of_mem`, `hasNoSelfIntersections_steffenFlex`,
  `isSpatialFlex_steffenFlex`, `isFlexiblePolyhedron_steffen`, and `dist_steffenFlex_T2_T3`.
- **Four-parameter flex family of $\mathscr{P}$**: `polyPSource_fst_lt_four`,
  `polyPFourParamFlex`, `polyPFourParamFlex_diagonal`, `polyPFourParamFlex_zero`,
  `dist_polyPFourParamFlex_eq_of_mem`, and `eventually_hasNoSelfIntersections_polyPFourParamFlex`.

## Source correspondence
- `alex_volok_eng.tex` (`arXiv:2406.14147v2`): Section 3, Section 5, Section 7, and Section 8.

## Formalization Notes
None.
-/

public section

namespace FlexibleDihedralAngles

open Finset Set Metric Filter
open scoped InnerProductSpace Topology

/-! ### 1. Exact Vertex Coordinates and Half-Turn Symmetry of $\mathscr{S}$ -/

private lemma dist_sq_coords (p q : EuclideanSpace ℝ (Fin 3)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]; simp [Real.dist_eq, sq_abs, add_assoc]
private lemma dist_eq_of_sq_coords {p q : EuclideanSpace ℝ (Fin 3)} {d : ℝ} (hd : 0 ≤ d)
    (hsq : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 = d ^ 2) : dist p q = d :=
  (sq_eq_sq₀ dist_nonneg hd).mp (by rw [dist_sq_coords, hsq])

private noncomputable def sYc : ℝ := (Real.sqrt 166 + 3 * Real.sqrt 31) / 2
private noncomputable def sAlphaY : ℝ := (sYc ^ 2 - 465 / 4) / (2 * sYc)
private noncomputable def sBetaY : ℝ := 17 / (2 * sYc)
private noncomputable def sAlphaX : ℝ := (Real.sqrt 166 * sAlphaY - 149 / 2) / 11
private noncomputable def sBetaX : ℝ := (Real.sqrt 166 * sBetaY - 17) / 11
private noncomputable def sQuadA : ℝ := 1 + sBetaX ^ 2 + sBetaY ^ 2
private noncomputable def sQuadB : ℝ := sAlphaX * sBetaX + sAlphaY * sBetaY - 17 / 2
private noncomputable def sQuadC : ℝ := sAlphaX ^ 2 + sAlphaY ^ 2 - 111 / 4
private noncomputable def sDisc : ℝ := sQuadB ^ 2 - sQuadA * sQuadC
private noncomputable def sZPlus : ℝ := (-sQuadB + Real.sqrt sDisc) / sQuadA
private noncomputable def sZMinus : ℝ := (-sQuadB - Real.sqrt sDisc) / sQuadA

/-- Vertex $C_2 = \bigl(0, \frac{\sqrt{166} + 3\sqrt{31}}{2}, 0\bigr)$ of the unmodified Steffen
polyhedron $\mathscr{S}$, where the $+y$ ray through $\frac{1}{2}(T_2 + T_3)$ meets $\gamma$. -/
noncomputable def steffenC2 : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, (Real.sqrt 166 + 3 * Real.sqrt 31) / 2, 0]
/-- Explicit coordinate vector formula for `steffenC2`. -/
theorem steffenC2_def : steffenC2 = !₂[0, (Real.sqrt 166 + 3 * Real.sqrt 31) / 2, 0] := by rfl
/-- Coordinate values of `steffenC2`. -/
@[simp] theorem steffenC2_coords :
    steffenC2 0 = 0 ∧ steffenC2 1 = (Real.sqrt 166 + 3 * Real.sqrt 31) / 2 ∧ steffenC2 2 = 0 := by
  simp [steffenC2]
/-- Vertex $C_2$ of $\mathscr{S}$ lies at distance `steffenCircleRadius` from the midpoint
$\frac{1}{2}(T_2 + T_3)$ along the $+y$ ray. -/
theorem dist_steffenC2_midpoint_T2_T3 :
    dist steffenC2 ((1 / 2 : ℝ) • (steffenT2 + steffenT3)) = steffenCircleRadius := by
  apply dist_eq_of_sq_coords steffenCircleRadius_pos.le
  rw [steffenC2_def, steffenT2_def, steffenT3_def, steffenCircleRadius_def]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Vertex $A_2$ of the unmodified Steffen polyhedron $\mathscr{S}$, given by the larger-$z$
algebraic root of $|A_2 T_1| = 10$, $|A_2 T_2| = 5$, $|A_2 C_2| = 12$. -/
noncomputable def steffenA2 : EuclideanSpace ℝ (Fin 3) :=
  !₂[sAlphaX + sBetaX * sZPlus, sAlphaY + sBetaY * sZPlus, sZPlus]
/-- Explicit radical formula for `steffenA2` in terms of the quadratic root $z_+$. -/
theorem steffenA2_def :
    let yc := (Real.sqrt 166 + 3 * Real.sqrt 31) / 2
    let αy := (yc ^ 2 - 465 / 4) / (2 * yc); let βy := 17 / (2 * yc)
    let αx := (Real.sqrt 166 * αy - 149 / 2) / 11; let βx := (Real.sqrt 166 * βy - 17) / 11
    let qA := 1 + βx ^ 2 + βy ^ 2; let qB := αx * βx + αy * βy - 17 / 2
    let qC := αx ^ 2 + αy ^ 2 - 111 / 4; let z := (-qB + Real.sqrt (qB ^ 2 - qA * qC)) / qA
    steffenA2 = !₂[αx + βx * z, αy + βy * z, z] := by rfl
/-- Vertex $B_1$ of the unmodified Steffen polyhedron $\mathscr{S}$, given by the smaller-$z$
algebraic root of $|B_1 T_1| = 10$, $|B_1 T_3| = 5$, $|B_1 C_2| = 12$. -/
noncomputable def steffenB1 : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(sAlphaX + sBetaX * sZMinus), sAlphaY + sBetaY * sZMinus, sZMinus]
/-- Explicit radical formula for `steffenB1` in terms of the quadratic root $z_-$. -/
theorem steffenB1_def :
    let yc := (Real.sqrt 166 + 3 * Real.sqrt 31) / 2
    let αy := (yc ^ 2 - 465 / 4) / (2 * yc); let βy := 17 / (2 * yc)
    let αx := (Real.sqrt 166 * αy - 149 / 2) / 11; let βx := (Real.sqrt 166 * βy - 17) / 11
    let qA := 1 + βx ^ 2 + βy ^ 2; let qB := αx * βx + αy * βy - 17 / 2
    let qC := αx ^ 2 + αy ^ 2 - 111 / 4; let z := (-qB - Real.sqrt (qB ^ 2 - qA * qC)) / qA
    steffenB1 = !₂[-(αx + βx * z), αy + βy * z, z] := by rfl

private def steffenRotLMatrix : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, -1]
/-- Half-turn symmetry $(x, y, z) \mapsto (-x, y, -z)$ around the $y$-axis in $\mathbb{R}^3$,
bundled as a linear isometric equivalence. -/
noncomputable def steffenRotL : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[-p 0, p 1, -p 2]
  invFun p := !₂[-p 0, p 1, -p 2]
  map_add' p q := by ext i; fin_cases i <;> simp [PiLp.add_apply, add_comm]
  map_smul' c p := by ext i; fin_cases i <;> simp [PiLp.smul_apply]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    congr 1; change (-p 0) ^ 2 + p 1 ^ 2 + (-p 2) ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2; ring
/-- First coordinate of `steffenRotL p`. -/
@[simp, grind =] theorem steffenRotL_apply_zero (p) : steffenRotL p 0 = -p 0 := by rfl
/-- Second coordinate of `steffenRotL p`. -/
@[simp, grind =] theorem steffenRotL_apply_one (p) : steffenRotL p 1 = p 1 := by rfl
/-- Third coordinate of `steffenRotL p`. -/
@[simp, grind =] theorem steffenRotL_apply_two (p) : steffenRotL p 2 = -p 2 := by rfl
/-- `steffenRotL` is self-inverse. -/
@[simp, grind =] theorem steffenRotL_symm : steffenRotL.symm = steffenRotL := by rfl
/-- Involution property of `steffenRotL`. -/
@[simp, grind =] theorem steffenRotL_steffenRotL (p) : steffenRotL (steffenRotL p) = p := by
  ext i; fin_cases i <;> simp
/-- The half-turn `steffenRotL` is orientation-preserving (`det = 1`). -/
theorem steffenRotL_det_one : steffenRotL.toLinearEquiv.toLinearMap.det = 1 := by
  have hlin : steffenRotL.toLinearEquiv.toLinearMap = steffenRotLMatrix.toEuclideanLin := by
    ext p i; fin_cases i <;>
      simp [Matrix.toLpLin_apply, steffenRotLMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hlin, LinearMap.det_toLpLin, steffenRotLMatrix, Matrix.det_diagonal, Fin.prod_univ_three]
  norm_num

/-- Vertex $\overline{A}_2$ of $\mathscr{S}$, obtained from $B_1$ by `steffenRotL`. -/
noncomputable def steffenA2b : EuclideanSpace ℝ (Fin 3) := steffenRotL steffenB1
/-- Explicit symmetry formula for `steffenA2b`. -/
theorem steffenA2b_def : steffenA2b = steffenRotL steffenB1 := by rfl
/-- Vertex $\overline{B}_1$ of $\mathscr{S}$, obtained from $A_2$ by `steffenRotL`. -/
noncomputable def steffenB1b : EuclideanSpace ℝ (Fin 3) := steffenRotL steffenA2
/-- Explicit symmetry formula for `steffenB1b`. -/
theorem steffenB1b_def : steffenB1b = steffenRotL steffenA2 := by rfl

private lemma steffenRotL_verts :
    steffenRotL steffenT1 = steffenT4 ∧ steffenRotL steffenT4 = steffenT1 ∧
    steffenRotL steffenT2 = steffenT3 ∧ steffenRotL steffenT3 = steffenT2 ∧
    steffenRotL steffenC2 = steffenC2 :=
  ⟨by ext i; fin_cases i <;> simp [steffenT1_def, steffenT4_def],
   by ext i; fin_cases i <;> simp [steffenT1_def, steffenT4_def],
   by (ext i; fin_cases i <;> simp [steffenT2_def, steffenT3_def]); ring,
   by (ext i; fin_cases i <;> simp [steffenT2_def, steffenT3_def]); ring,
   by ext i; fin_cases i <;> simp [steffenC2_def]⟩

/-- Canonical $9$-vertex coordinate map of the unmodified Steffen polyhedron $\mathscr{S}$:
`0 = T₁`, `1 = T₂`, `2 = T₃`, `3 = T₄`, `4 = C₂`, `5 = A₂`, `6 = B₁`, `7 = Ā₂`, `8 = B̄₁`. -/
noncomputable def steffenPos : Fin 9 → EuclideanSpace ℝ (Fin 3)
  | 0 => steffenT1 | 1 => steffenT2 | 2 => steffenT3 | 3 => steffenT4 | 4 => steffenC2
  | 5 => steffenA2 | 6 => steffenB1 | 7 => steffenA2b | 8 => steffenB1b
/-- Explicit pattern-matching formula for `steffenPos`. -/
theorem steffenPos_def (v : Fin 9) :
    steffenPos v = match v with
      | 0 => steffenT1 | 1 => steffenT2 | 2 => steffenT3 | 3 => steffenT4 | 4 => steffenC2
      | 5 => steffenA2 | 6 => steffenB1 | 7 => steffenA2b | 8 => steffenB1b := by rfl
/-- Evaluation of `steffenPos` at vertex `0` ($T_1$). -/
@[simp, grind =] theorem steffenPos_0 : steffenPos 0 = steffenT1 := by rfl
/-- Evaluation of `steffenPos` at vertex `1` ($T_2$). -/
@[simp, grind =] theorem steffenPos_1 : steffenPos 1 = steffenT2 := by rfl
/-- Evaluation of `steffenPos` at vertex `2` ($T_3$). -/
@[simp, grind =] theorem steffenPos_2 : steffenPos 2 = steffenT3 := by rfl
/-- Evaluation of `steffenPos` at vertex `3` ($T_4$). -/
@[simp, grind =] theorem steffenPos_3 : steffenPos 3 = steffenT4 := by rfl
/-- Evaluation of `steffenPos` at vertex `4` ($C_2$). -/
@[simp, grind =] theorem steffenPos_4 : steffenPos 4 = steffenC2 := by rfl
/-- Evaluation of `steffenPos` at vertex `5` ($A_2$). -/
@[simp, grind =] theorem steffenPos_5 : steffenPos 5 = steffenA2 := by rfl
/-- Evaluation of `steffenPos` at vertex `6` ($B_1$). -/
@[simp, grind =] theorem steffenPos_6 : steffenPos 6 = steffenB1 := by rfl
/-- Evaluation of `steffenPos` at vertex `7` ($\overline{A}_2$). -/
@[simp, grind =] theorem steffenPos_7 : steffenPos 7 = steffenA2b := by rfl
/-- Evaluation of `steffenPos` at vertex `8` ($\overline{B}_1$). -/
@[simp, grind =] theorem steffenPos_8 : steffenPos 8 = steffenB1b := by rfl
/-- Equivariance of `steffenPos` under the half-turn `steffenRotL` and `modSteffenLIdx`. -/
@[simp, grind =] theorem steffenRotL_steffenPos (v : Fin 9) :
    steffenRotL (steffenPos v) = steffenPos (modSteffenLIdx v) := by
  obtain ⟨h14, h41, h23, h32, hc2⟩ := steffenRotL_verts
  have hv : (v, modSteffenLIdx v) ∈ ([(0, 3), (1, 2), (2, 1), (3, 0), (4, 4), (5, 8),
      (6, 7), (7, 6), (8, 5)] : List (Fin 9 × Fin 9)) := by revert v; decide
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv
  rcases hv with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    (rw [h]; simp [steffenA2b_def, steffenB1b_def, h14, h41, h23, h32, hc2])
/-- Surface-level half-turn symmetry of the unmodified Steffen polyhedron $\mathscr{S}$:
`steffenRotL` maps `polyhedronSet modSteffenComplex steffenPos` onto itself. -/
theorem steffenRotL_steffen_invariant :
    (steffenRotL : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ''
      polyhedronSet modSteffenComplex steffenPos = polyhedronSet modSteffenComplex steffenPos :=
  image_polyhedronSet_of_equiv modSteffenComplex steffenPos modSteffenLIdx
    map_modSteffenComplex_modSteffenLIdx steffenRotL steffenRotL_steffenPos

/-! ### 2. Certified Scale-$1000$ Interval Enclosures for $\mathscr{S}$ -/

private lemma sqrt_166_tight_bounds :
    (128840987 : ℝ) / 10000000 < Real.sqrt 166 ∧ Real.sqrt 166 < (128840988 : ℝ) / 10000000 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
private lemma sqrt_31_tight_bounds :
    (55677643 : ℝ) / 10000000 < Real.sqrt 31 ∧ Real.sqrt 31 < (55677644 : ℝ) / 10000000 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
private lemma sYc_bounds : (2958739 : ℝ) / 200000 < sYc ∧ sYc < (14793697 : ℝ) / 1000000 := by
  obtain ⟨h166l, h166h⟩ := sqrt_166_tight_bounds; obtain ⟨h31l, h31h⟩ := sqrt_31_tight_bounds
  dsimp only [sYc]; exact ⟨by linarith, by linarith⟩
private lemma sYc_pos : 0 < sYc := lt_trans (by norm_num) sYc_bounds.1
private lemma sAlphaY_bounds :
    (108369 : ℝ) / 31250 < sAlphaY ∧ sAlphaY < (3467811 : ℝ) / 1000000 := by
  obtain ⟨hycl, hych⟩ := sYc_bounds; have h2yc : 0 < 2 * sYc := by linarith
  dsimp only [sAlphaY]; rw [lt_div_iff₀ h2yc, div_lt_iff₀ h2yc]; exact ⟨by nlinarith, by nlinarith⟩
private lemma sBetaY_bounds :
    (574569 : ℝ) / 1000000 < sBetaY ∧ sBetaY < (57457 : ℝ) / 100000 := by
  obtain ⟨hycl, hych⟩ := sYc_bounds; have h2yc : 0 < 2 * sYc := by linarith
  dsimp only [sBetaY]; rw [lt_div_iff₀ h2yc, div_lt_iff₀ h2yc]; exact ⟨by linarith, by linarith⟩
private lemma sAlphaX_bounds :
    (-677737 : ℝ) / 250000 < sAlphaX ∧ sAlphaX < (-2710943 : ℝ) / 1000000 := by
  obtain ⟨h166l, h166h⟩ := sqrt_166_tight_bounds; obtain ⟨hayl, hayh⟩ := sAlphaY_bounds
  dsimp only [sAlphaX]; exact ⟨by nlinarith, by nlinarith⟩
private lemma sBetaX_bounds :
    (-872473 : ℝ) / 1000000 < sBetaX ∧ sBetaX < (-872471 : ℝ) / 1000000 := by
  obtain ⟨h166l, h166h⟩ := sqrt_166_tight_bounds; obtain ⟨hbyl, hbyh⟩ := sBetaY_bounds
  dsimp only [sBetaX]; exact ⟨by nlinarith, by nlinarith⟩
private lemma sQuadA_bounds :
    (418267 : ℝ) / 200000 < sQuadA ∧ sQuadA < (104567 : ℝ) / 50000 := by
  obtain ⟨hbxl, hbxh⟩ := sBetaX_bounds; obtain ⟨hbyl, hbyh⟩ := sBetaY_bounds
  dsimp only [sQuadA]; exact ⟨by nlinarith, by nlinarith⟩
private lemma sQuadA_pos : 0 < sQuadA := lt_trans (by norm_num) sQuadA_bounds.1
private lemma sQuadB_bounds :
    (-2071143 : ℝ) / 500000 < sQuadB ∧ sQuadB < (-414227 : ℝ) / 100000 := by
  obtain ⟨haxl, haxh⟩ := sAlphaX_bounds; obtain ⟨hbxl, hbxh⟩ := sBetaX_bounds
  obtain ⟨hayl, hayh⟩ := sAlphaY_bounds; obtain ⟨hbyl, hbyh⟩ := sBetaY_bounds
  dsimp only [sQuadB]; exact ⟨by nlinarith, by nlinarith⟩
private lemma sQuadC_bounds :
    (-1046887 : ℝ) / 125000 < sQuadC ∧ sQuadC < (-8375047 : ℝ) / 1000000 := by
  obtain ⟨haxl, haxh⟩ := sAlphaX_bounds; obtain ⟨hayl, hayh⟩ := sAlphaY_bounds
  dsimp only [sQuadC]; exact ⟨by nlinarith, by nlinarith⟩
private lemma sDisc_bounds :
    (34673429 : ℝ) / 1000000 < sDisc ∧ sDisc < (34673707 : ℝ) / 1000000 := by
  obtain ⟨hqAl, hqAh⟩ := sQuadA_bounds; obtain ⟨hqBl, hqBh⟩ := sQuadB_bounds
  obtain ⟨hqCl, hqCh⟩ := sQuadC_bounds; dsimp only [sDisc]; exact ⟨by nlinarith, by nlinarith⟩
private lemma sDisc_pos : 0 < sDisc := lt_trans (by norm_num) sDisc_bounds.1
private lemma sqrt_sDisc_bounds :
    (2944207 : ℝ) / 500000 < Real.sqrt sDisc ∧ Real.sqrt sDisc < (5888439 : ℝ) / 1000000 := by
  obtain ⟨hdl, hdh⟩ := sDisc_bounds
  exact ⟨Real.lt_sqrt_of_sq_lt (by linarith), (Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩
private lemma sZPlus_bounds :
    (959259 : ℝ) / 200000 < sZPlus ∧ sZPlus < (4796327 : ℝ) / 1000000 := by
  obtain ⟨hqAl, hqAh⟩ := sQuadA_bounds; obtain ⟨hqBl, hqBh⟩ := sQuadB_bounds
  obtain ⟨hsdl, hsdh⟩ := sqrt_sDisc_bounds; dsimp only [sZPlus]
  rw [lt_div_iff₀ sQuadA_pos, div_lt_iff₀ sQuadA_pos]; exact ⟨by linarith, by linarith⟩
private lemma sZMinus_bounds :
    (-166991 : ℝ) / 200000 < sZMinus ∧ sZMinus < (-208733 : ℝ) / 250000 := by
  obtain ⟨hqAl, hqAh⟩ := sQuadA_bounds; obtain ⟨hqBl, hqBh⟩ := sQuadB_bounds
  obtain ⟨hsdl, hsdh⟩ := sqrt_sDisc_bounds; dsimp only [sZMinus]
  rw [lt_div_iff₀ sQuadA_pos, div_lt_iff₀ sQuadA_pos]; exact ⟨by linarith, by linarith⟩

/-- Lower integer endpoints of scale-$1000$ interval enclosures for the $9$ vertices of
$\mathscr{S}$. -/
def steffenBoxLo : Fin 9 → Fin 3 → ℤ
  | 0 => ![0, 0, 8500] | 1 => ![-5500, 6442, 0] | 2 => ![5500, 6442, 0]
  | 3 => ![0, 0, -8500] | 4 => ![0, 14793, 0] | 5 => ![-6896, 6223, 4796]
  | 6 => ![1982, 2988, -835] | 7 => ![-1983, 2988, 834] | 8 => ![6895, 6223, -4797]
/-- Upper integer endpoints of scale-$1000$ interval enclosures for the $9$ vertices of
$\mathscr{S}$. -/
def steffenBoxHi : Fin 9 → Fin 3 → ℤ
  | 0 => ![0, 0, 8500] | 1 => ![-5500, 6443, 0] | 2 => ![5500, 6443, 0]
  | 3 => ![0, 0, -8500] | 4 => ![0, 14794, 0] | 5 => ![-6895, 6224, 4797]
  | 6 => ![1983, 2989, -834] | 7 => ![-1982, 2989, 835] | 8 => ![6896, 6224, -4796]

private lemma steffenA2_mem_box :
    ((-6896 : ℝ) ≤ 1000 * steffenA2 0 ∧ 1000 * steffenA2 0 ≤ -6895) ∧
    ((6223 : ℝ) ≤ 1000 * steffenA2 1 ∧ 1000 * steffenA2 1 ≤ 6224) ∧
    ((4796 : ℝ) ≤ 1000 * steffenA2 2 ∧ 1000 * steffenA2 2 ≤ 4797) := by
  obtain ⟨haxl, haxh⟩ := sAlphaX_bounds; obtain ⟨hbxl, hbxh⟩ := sBetaX_bounds
  obtain ⟨hayl, hayh⟩ := sAlphaY_bounds; obtain ⟨hbyl, hbyh⟩ := sBetaY_bounds
  obtain ⟨hzpl, hzph⟩ := sZPlus_bounds
  simp only [steffenA2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, ⟨by linarith, by linarith⟩⟩
private lemma steffenB1_mem_box :
    ((1982 : ℝ) ≤ 1000 * steffenB1 0 ∧ 1000 * steffenB1 0 ≤ 1983) ∧
    ((2988 : ℝ) ≤ 1000 * steffenB1 1 ∧ 1000 * steffenB1 1 ≤ 2989) ∧
    ((-835 : ℝ) ≤ 1000 * steffenB1 2 ∧ 1000 * steffenB1 2 ≤ -834) := by
  obtain ⟨haxl, haxh⟩ := sAlphaX_bounds; obtain ⟨hbxl, hbxh⟩ := sBetaX_bounds
  obtain ⟨hayl, hayh⟩ := sAlphaY_bounds; obtain ⟨hbyl, hbyh⟩ := sBetaY_bounds
  obtain ⟨hzml, hzmh⟩ := sZMinus_bounds
  simp only [steffenB1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Certified scale-$1000$ integer interval enclosure for all $9$ vertices of $\mathscr{S}$. -/
theorem steffenPos_mem_box (v : Fin 9) (i : Fin 3) :
    (steffenBoxLo v i : ℝ) ≤ 1000 * steffenPos v i ∧
      1000 * steffenPos v i ≤ (steffenBoxHi v i : ℝ) := by
  obtain ⟨h166l, h166h⟩ := sqrt_166_tight_bounds; obtain ⟨h31l, h31h⟩ := sqrt_31_tight_bounds
  obtain ⟨ha0, ha1, ha2⟩ := steffenA2_mem_box; obtain ⟨hb0, hb1, hb2⟩ := steffenB1_mem_box
  fin_cases v <;> fin_cases i <;>
    dsimp [steffenBoxLo, steffenBoxHi, steffenPos, steffenA2b, steffenB1b, steffenRotL, steffenC2]
  all_goals try (rw [steffenT1_def]; dsimp)
  all_goals try (rw [steffenT2_def]; dsimp)
  all_goals try (rw [steffenT3_def]; dsimp)
  all_goals try (rw [steffenT4_def]; dsimp)
  all_goals push_cast; exact ⟨by linarith, by linarith⟩

/-! ### 3. Bricard Characterization of $B_1$ and Exact Edge Lengths of $\mathscr{S}$ -/

/-- Exact edge length $|C_2 T_2| = 10$ of $\mathscr{S}$. -/
theorem dist_steffenC2_steffenT2 : dist steffenC2 steffenT2 = 10 := by
  apply dist_eq_of_sq_coords (by norm_num); rw [steffenC2_def, steffenT2_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (9 / 4 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 31)
/-- Exact edge length $|C_2 T_3| = 10$ of $\mathscr{S}$. -/
theorem dist_steffenC2_steffenT3 : dist steffenC2 steffenT3 = 10 := by
  rw [← steffenRotL.dist_map steffenC2 steffenT3, steffenRotL_verts.2.2.2.2,
    steffenRotL_verts.2.2.2.1]; exact dist_steffenC2_steffenT2

private lemma steffen_quad_branch_dists {z : ℝ} (hsq : (sQuadA * z + sQuadB) ^ 2 = sDisc) :
    let p : EuclideanSpace ℝ (Fin 3) := !₂[sAlphaX + sBetaX * z, sAlphaY + sBetaY * z, z]
    dist p steffenT1 = 10 ∧ dist p steffenT2 = 5 ∧ dist p steffenC2 = 12 := by
  intro p; have hA_ne : sQuadA ≠ 0 := sQuadA_pos.ne'; have hyc_ne : sYc ≠ 0 := sYc_pos.ne'
  have hquad : sQuadA * z ^ 2 + 2 * sQuadB * z + sQuadC = 0 := by
    have h1 : sQuadA * (sQuadA * z ^ 2 + 2 * sQuadB * z + sQuadC) =
        (sQuadA * z + sQuadB) ^ 2 - sDisc := by dsimp only [sDisc]; ring
    exact (mul_eq_zero.mp (by rw [h1, hsq, sub_self])).resolve_left hA_ne
  have hT1 : (p 0 - steffenT1 0) ^ 2 + (p 1 - steffenT1 1) ^ 2 + (p 2 - steffenT1 2) ^ 2 =
      10 ^ 2 := by
    rw [steffenT1_def]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero]
    dsimp only [sQuadA, sQuadB, sQuadC] at hquad; linear_combination hquad
  have hsum : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 111 / 4 + 17 * z := by
    rw [steffenT1_def] at hT1
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero] at hT1 ⊢
    linear_combination hT1
  have hy_rel : 2 * sYc * p 1 = (sYc ^ 2 - 465 / 4) + 17 * z := by
    simp only [p, Matrix.cons_val_one, Matrix.cons_val_zero, sAlphaY, sBetaY]; field_simp [hyc_ne]
  have hC2 : (p 0 - steffenC2 0) ^ 2 + (p 1 - steffenC2 1) ^ 2 + (p 2 - steffenC2 2) ^ 2 =
      12 ^ 2 := by
    have hc : steffenC2 0 = 0 ∧ steffenC2 1 = sYc ∧ steffenC2 2 = 0 := ⟨rfl, rfl, rfl⟩
    rw [hc.1, hc.2.1, hc.2.2, show (p 0 - 0) ^ 2 + (p 1 - sYc) ^ 2 + (p 2 - 0) ^ 2 =
      (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) - 2 * sYc * p 1 + sYc ^ 2 by ring, hsum, hy_rel]; ring
  have hx_rel : 11 * p 0 = Real.sqrt 166 * p 1 - 17 * z - 149 / 2 := by
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, sAlphaX, sBetaX]; ring
  have hT2 : (p 0 - steffenT2 0) ^ 2 + (p 1 - steffenT2 1) ^ 2 + (p 2 - steffenT2 2) ^ 2 =
      5 ^ 2 := by
    rw [steffenT2_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show (p 0 - -(11 : ℝ) / 2) ^ 2 + (p 1 - Real.sqrt 166 / 2) ^ 2 + (p 2 - 0) ^ 2 =
      (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) + 11 * p 0 - Real.sqrt 166 * p 1 +
        121 / 4 + Real.sqrt 166 ^ 2 / 4 by ring,
      hsum, hx_rel, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 166)]; ring
  exact ⟨dist_eq_of_sq_coords (by norm_num) hT1, dist_eq_of_sq_coords (by norm_num) hT2,
    dist_eq_of_sq_coords (by norm_num) hC2⟩

private lemma sZPlus_sq : (sQuadA * sZPlus + sQuadB) ^ 2 = sDisc := by
  rw [show sQuadA * sZPlus + sQuadB = Real.sqrt sDisc by
    dsimp only [sZPlus]; field_simp [sQuadA_pos.ne']; ring, Real.sq_sqrt sDisc_pos.le]
private lemma sZMinus_sq : (sQuadA * sZMinus + sQuadB) ^ 2 = sDisc := by
  rw [show sQuadA * sZMinus + sQuadB = -Real.sqrt sDisc by
    dsimp only [sZMinus]; field_simp [sQuadA_pos.ne']; ring, neg_sq, Real.sq_sqrt sDisc_pos.le]

/-- Exact edge length $|A_2 T_1| = 10$ of $\mathscr{S}$. -/
theorem dist_steffenA2_steffenT1 : dist steffenA2 steffenT1 = 10 :=
  (steffen_quad_branch_dists sZPlus_sq).1
/-- Exact edge length $|A_2 T_2| = 5$ of $\mathscr{S}$. -/
theorem dist_steffenA2_steffenT2 : dist steffenA2 steffenT2 = 5 :=
  (steffen_quad_branch_dists sZPlus_sq).2.1
/-- Exact edge length $|A_2 C_2| = 12$ of $\mathscr{S}$. -/
theorem dist_steffenA2_steffenC2 : dist steffenA2 steffenC2 = 12 :=
  (steffen_quad_branch_dists sZPlus_sq).2.2

private def reflectX (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-p 0, p 1, p 2]
private lemma dist_reflectX (p q : EuclideanSpace ℝ (Fin 3)) :
    dist (reflectX p) (reflectX q) = dist p q := by
  apply dist_eq_of_sq_coords dist_nonneg; rw [dist_sq_coords]
  simp only [reflectX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
private lemma reflectX_involutive (p : EuclideanSpace ℝ (Fin 3)) : reflectX (reflectX p) = p := by
  ext i; fin_cases i <;> simp [reflectX]
private lemma reflectX_verts :
    reflectX steffenB1 = !₂[sAlphaX + sBetaX * sZMinus, sAlphaY + sBetaY * sZMinus, sZMinus] ∧
    reflectX steffenT1 = steffenT1 ∧ reflectX steffenT3 = steffenT2 ∧
    reflectX steffenC2 = steffenC2 :=
  ⟨by ext i; fin_cases i <;> simp [reflectX, steffenB1],
   by ext i; fin_cases i <;> simp [reflectX, steffenT1_def],
   by (ext i; fin_cases i <;> simp [reflectX, steffenT2_def, steffenT3_def]); ring,
   by ext i; fin_cases i <;> simp [reflectX, steffenC2_def]⟩

/-- Exact edge length $|B_1 T_1| = 10$ of $\mathscr{S}$. -/
theorem dist_steffenB1_steffenT1 : dist steffenB1 steffenT1 = 10 := by
  rw [← dist_reflectX steffenB1 steffenT1, reflectX_verts.1, reflectX_verts.2.1]
  exact (steffen_quad_branch_dists sZMinus_sq).1
/-- Exact edge length $|B_1 T_3| = 5$ of $\mathscr{S}$. -/
theorem dist_steffenB1_steffenT3 : dist steffenB1 steffenT3 = 5 := by
  rw [← dist_reflectX steffenB1 steffenT3, reflectX_verts.1, reflectX_verts.2.2.1]
  exact (steffen_quad_branch_dists sZMinus_sq).2.1
/-- Exact edge length $|B_1 C_2| = 12$ of $\mathscr{S}$. -/
theorem dist_steffenB1_steffenC2 : dist steffenB1 steffenC2 = 12 := by
  rw [← dist_reflectX steffenB1 steffenC2, reflectX_verts.1, reflectX_verts.2.2.2]
  exact (steffen_quad_branch_dists sZMinus_sq).2.2

private lemma eq_steffenA2_or_reflectX_steffenB1 {p : EuclideanSpace ℝ (Fin 3)}
    (h1 : dist p steffenT1 = 10) (h2 : dist p steffenT2 = 5) (h3 : dist p steffenC2 = 12) :
    p = steffenA2 ∨ p = reflectX steffenB1 := by
  have hA_ne : sQuadA ≠ 0 := sQuadA_pos.ne'; have hyc_ne : sYc ≠ 0 := sYc_pos.ne'
  have h1sq : p 0 ^ 2 + p 1 ^ 2 + (p 2 - 17 / 2) ^ 2 = 100 := by
    have hd := congrArg (· ^ 2) h1; rw [dist_sq_coords, steffenT1_def] at hd
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero] at hd; linarith
  have hsum : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 111 / 4 + 17 * p 2 := by linear_combination h1sq
  have h3sq : p 0 ^ 2 + (p 1 - sYc) ^ 2 + p 2 ^ 2 = 144 := by
    have hd := congrArg (· ^ 2) h3
    have hc : steffenC2 0 = 0 ∧ steffenC2 1 = sYc ∧ steffenC2 2 = 0 := ⟨rfl, rfl, rfl⟩
    rw [dist_sq_coords, hc.1, hc.2.1, hc.2.2, sub_zero, sub_zero] at hd; linarith
  have hy_mul : 2 * sYc * p 1 = (sYc ^ 2 - 465 / 4) + 17 * p 2 := by
    rw [show p 0 ^ 2 + (p 1 - sYc) ^ 2 + p 2 ^ 2 =
      (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) - 2 * sYc * p 1 + sYc ^ 2 by ring, hsum] at h3sq; linarith
  have hy_eq : p 1 = sAlphaY + sBetaY * p 2 := by
    dsimp only [sAlphaY, sBetaY]; field_simp [hyc_ne]; linarith [hy_mul]
  have h2sq : (p 0 + 11 / 2) ^ 2 + (p 1 - Real.sqrt 166 / 2) ^ 2 + p 2 ^ 2 = 25 := by
    have hd := congrArg (· ^ 2) h2; rw [dist_sq_coords, steffenT2_def] at hd
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero] at hd
    linarith [congrArg (· ^ 2) (show p 0 - -(11 : ℝ) / 2 = p 0 + 11 / 2 by ring)]
  have hx_mul : 11 * p 0 = Real.sqrt 166 * p 1 - 17 * p 2 - 149 / 2 := by
    rw [show (p 0 + 11 / 2) ^ 2 + (p 1 - Real.sqrt 166 / 2) ^ 2 + p 2 ^ 2 =
      (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) + 11 * p 0 - Real.sqrt 166 * p 1 +
        121 / 4 + Real.sqrt 166 ^ 2 / 4 by ring,
      hsum, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 166)] at h2sq; linarith
  have hx_eq : p 0 = sAlphaX + sBetaX * p 2 := by
    rw [hy_eq] at hx_mul; dsimp only [sAlphaX, sBetaX]; linarith
  have hquad : sQuadA * p 2 ^ 2 + 2 * sQuadB * p 2 + sQuadC = 0 := by
    dsimp only [sQuadA, sQuadB, sQuadC]
    linear_combination (by rw [← hx_eq, ← hy_eq]; linear_combination h1sq :
      (sAlphaX + sBetaX * p 2) ^ 2 + (sAlphaY + sBetaY * p 2) ^ 2 + (p 2 - 17 / 2) ^ 2 - 100 = 0)
  have hsq : (sQuadA * p 2 + sQuadB) ^ 2 = Real.sqrt sDisc ^ 2 := by
    rw [Real.sq_sqrt sDisc_pos.le]; dsimp only [sDisc]; linear_combination sQuadA * hquad
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hplus | hminus
  · left; have hz : p 2 = sZPlus := by dsimp only [sZPlus]; field_simp [hA_ne]; linarith
    ext i; fin_cases i <;> simp [steffenA2, hx_eq, hy_eq, hz]
  · right; have hz : p 2 = sZMinus := by dsimp only [sZMinus]; field_simp [hA_ne]; linarith
    ext i; fin_cases i <;> simp [reflectX, steffenB1, hx_eq, hy_eq, hz]

private lemma steffen_midpoint_bricard_ne :
    (1 / 2 : ℝ) • (steffenT3 + steffenA2) ≠ (1 / 2 : ℝ) • (steffenT1 + steffenC2) := by
  intro heq; have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) heq
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, steffenT3_def, steffenT1_def,
    steffenC2_def, Matrix.cons_val_zero] at h0; linarith [steffenA2_mem_box.1.2]

/-- Agreement of the algebraic quadratic solver for $B_1$ with the constructive Bricard
$180^{\circ}$ opposite-vertex formula across the midpoint line of $(T_3, A_2)$ and $(T_1, C_2)$. -/
theorem steffenB1_eq_bricardOppositeVertex :
    steffenB1 = bricardOppositeVertex steffenT3 steffenA2 steffenT1 steffenC2 steffenT2 := by
  obtain ⟨hbT3, hbA2, hbT1, hbC2⟩ := dist_bricardOppositeVertex (b₂ := steffenT2)
    (by rw [dist_comm steffenT3, dist_steffenT1_steffenT3, dist_steffenA2_steffenC2])
    (by rw [dist_comm steffenT3, dist_steffenC2_steffenT3, dist_steffenA2_steffenT1])
    steffen_midpoint_bricard_ne
  let b := bricardOppositeVertex steffenT3 steffenA2 steffenT1 steffenC2 steffenT2
  change dist b steffenT3 = _ at hbT3; change dist b steffenA2 = _ at hbA2
  change dist b steffenT1 = _ at hbT1; change dist b steffenC2 = _ at hbC2
  rw [dist_comm steffenT2, dist_steffenA2_steffenT2] at hbT3; rw [dist_steffenT2_steffenT3] at hbA2
  rw [dist_comm steffenT2, dist_steffenC2_steffenT2] at hbT1
  rw [dist_comm steffenT2, dist_steffenT1_steffenT2] at hbC2
  have hrT1 : dist (reflectX b) steffenT1 = 10 := by
    rw [← reflectX_verts.2.1, dist_reflectX]; exact hbT1
  have hrT2 : dist (reflectX b) steffenT2 = 5 := by
    rw [← reflectX_verts.2.2.1, dist_reflectX]; exact hbT3
  have hrC2 : dist (reflectX b) steffenC2 = 12 := by
    rw [← reflectX_verts.2.2.2, dist_reflectX]; exact hbC2
  rcases eq_steffenA2_or_reflectX_steffenB1 hrT1 hrT2 hrC2 with hwrong | hright
  · exfalso; have hb_eq : b = reflectX steffenA2 := by rw [← reflectX_involutive b, hwrong]
    have hdsq := congrArg (· ^ 2) hbA2; rw [hb_eq, dist_sq_coords] at hdsq
    simp only [reflectX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sub_self] at hdsq; nlinarith [steffenA2_mem_box.1.2]
  · have hb_eq := congrArg reflectX hright
    rwa [reflectX_involutive, reflectX_involutive, eq_comm] at hb_eq

/-- Exact edge length $|A_2 B_1| = 11$ of $\mathscr{S}$. -/
theorem dist_steffenA2_steffenB1 : dist steffenA2 steffenB1 = 11 := by
  obtain ⟨-, hbA2, -, -⟩ := dist_bricardOppositeVertex (b₂ := steffenT2)
    (by rw [dist_comm steffenT3, dist_steffenT1_steffenT3, dist_steffenA2_steffenC2])
    (by rw [dist_comm steffenT3, dist_steffenC2_steffenT3, dist_steffenA2_steffenT1])
    steffen_midpoint_bricard_ne
  rw [dist_comm, steffenB1_eq_bricardOppositeVertex, hbA2, dist_steffenT2_steffenT3]
/-- Exact edge length $|\overline{A}_2 T_4| = 10$ of $\mathscr{S}$. -/
theorem dist_steffenA2b_steffenT4 : dist steffenA2b steffenT4 = 10 := by
  rw [steffenA2b_def, ← steffenRotL_verts.1, steffenRotL.dist_map]; exact dist_steffenB1_steffenT1
/-- Exact edge length $|\overline{A}_2 T_2| = 5$ of $\mathscr{S}$. -/
theorem dist_steffenA2b_steffenT2 : dist steffenA2b steffenT2 = 5 := by
  rw [steffenA2b_def, ← steffenRotL_verts.2.2.2.1, steffenRotL.dist_map]
  exact dist_steffenB1_steffenT3
/-- Exact edge length $|\overline{A}_2 C_2| = 12$ of $\mathscr{S}$. -/
theorem dist_steffenA2b_steffenC2 : dist steffenA2b steffenC2 = 12 := by
  rw [steffenA2b_def, ← steffenRotL_verts.2.2.2.2, steffenRotL.dist_map]
  exact dist_steffenB1_steffenC2
/-- Exact edge length $|\overline{B}_1 T_4| = 10$ of $\mathscr{S}$. -/
theorem dist_steffenB1b_steffenT4 : dist steffenB1b steffenT4 = 10 := by
  rw [steffenB1b_def, ← steffenRotL_verts.1, steffenRotL.dist_map]; exact dist_steffenA2_steffenT1
/-- Exact edge length $|\overline{B}_1 T_3| = 5$ of $\mathscr{S}$. -/
theorem dist_steffenB1b_steffenT3 : dist steffenB1b steffenT3 = 5 := by
  rw [steffenB1b_def, ← steffenRotL_verts.2.2.1, steffenRotL.dist_map]
  exact dist_steffenA2_steffenT2
/-- Exact edge length $|\overline{B}_1 C_2| = 12$ of $\mathscr{S}$. -/
theorem dist_steffenB1b_steffenC2 : dist steffenB1b steffenC2 = 12 := by
  rw [steffenB1b_def, ← steffenRotL_verts.2.2.2.2, steffenRotL.dist_map]
  exact dist_steffenA2_steffenC2
/-- Exact edge length $|\overline{A}_2 \overline{B}_1| = 11$ of $\mathscr{S}$. -/
theorem dist_steffenA2b_steffenB1b : dist steffenA2b steffenB1b = 11 := by
  rw [steffenA2b_def, steffenB1b_def, steffenRotL.dist_map, dist_comm, dist_steffenA2_steffenB1]

/-- Every edge of `modSteffenEdges` other than $\{T_1, T_4\}$ (`{0, 3}`) has the exact same
Euclidean length in the unmodified Steffen polyhedron $\mathscr{S}$ (`steffenPos`) as in the
modified Steffen polyhedron $\mathscr{M}$ (`modSteffenPos`). -/
theorem dist_steffenPos_eq_modSteffenPos_of_ne {u v : Fin 9}
    (he : ({u, v} : Finset (Fin 9)) ∈ modSteffenEdges)
    (hne : ({u, v} : Finset (Fin 9)) ≠ {0, 3}) :
    dist (steffenPos u) (steffenPos v) = dist (modSteffenPos u) (modSteffenPos v) := by
  have huv_ne : u ≠ v := fun h ↦ by
    subst h; have hc := card_eq_two_of_mem_modSteffenEdges he; simp at hc
  obtain ⟨a, b, c, d, habcd, heq⟩ := exists_mem_modSteffenEdgeData_of_mem_modSteffenEdges he
  have hne_ab : (a, b) ≠ (0, 3) := fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hne heq
  suffices hd : dist (steffenPos a) (steffenPos b) = dist (modSteffenPos a) (modSteffenPos b) by
    have hu : u = a ∨ u = b := by
      simpa using (heq ▸ Finset.mem_insert_self u {v} : u ∈ ({a, b} : Finset (Fin 9)))
    have hv : v = a ∨ v = b := by
      simpa using (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v) :
        v ∈ ({a, b} : Finset (Fin 9)))
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv_ne
    · exact hd
    · rw [dist_comm (steffenPos u), dist_comm (modSteffenPos u)]; exact hd
    · exact absurd rfl huv_ne
  have hmap : modSteffenEdgeData.map (fun p ↦ (p.1, p.2.1)) =
      [(0, 1), (0, 2), (0, 3), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 7), (2, 3), (2, 4),
        (2, 6), (2, 8), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 6), (7, 8)] := rfl
  have hab := hmap ▸ List.mem_map_of_mem
    (f := fun p : Fin 9 × Fin 9 × Fin 9 × Fin 9 ↦ (p.1, p.2.1)) habcd
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals try exact absurd rfl hne_ab
  all_goals simp only [steffenPos_0, steffenPos_1, steffenPos_2, steffenPos_3, steffenPos_4,
    steffenPos_5, steffenPos_6, steffenPos_7, steffenPos_8, modSteffenPos_0, modSteffenPos_1,
    modSteffenPos_2, modSteffenPos_3, modSteffenPos_4, modSteffenPos_5, modSteffenPos_6,
    modSteffenPos_7, modSteffenPos_8]
  all_goals first
    | simp only [dist_steffenT1_steffenT2, dist_steffenT1_steffenT3, dist_steffenT2_steffenT4,
        dist_steffenT3_steffenT4, dist_steffenA2_steffenB1, dist_steffenA2b_steffenB1b,
        dist_ptT1_ptT2, dist_ptT1_ptT3, dist_ptT2_ptT4, dist_ptT3_ptT4, dist_ptA2_ptB1,
        dist_ptA2b_ptB1b]
    | (rw [dist_comm, eq_comm, dist_comm]; simp only [dist_steffenA2_steffenT1,
        dist_steffenB1_steffenT1, dist_steffenC2_steffenT2, dist_steffenA2_steffenT2,
        dist_steffenA2b_steffenT2, dist_steffenC2_steffenT3, dist_steffenB1_steffenT3,
        dist_steffenB1b_steffenT3, dist_steffenA2b_steffenT4, dist_steffenB1b_steffenT4,
        dist_steffenA2_steffenC2, dist_steffenB1_steffenC2, dist_steffenA2b_steffenC2,
        dist_steffenB1b_steffenC2, dist_ptA2_ptT1, dist_ptB1_ptT1, dist_ptC2_ptT2, dist_ptA2_ptT2,
        dist_ptA2b_ptT2, dist_ptC2_ptT3, dist_ptB1_ptT3, dist_ptB1b_ptT3, dist_ptA2b_ptT4,
        dist_ptB1b_ptT4, dist_ptA2_ptC2, dist_ptB1_ptC2, dist_ptA2b_ptC2, dist_ptB1b_ptC2])

/-! ### 4. Embeddedness, Non-Vanishing Determinants, and Open Stability of $\mathscr{S}$ -/

private lemma ne_zero_of_steffen_boxSign {x₀ x₁ x₂ x₃ : Fin 9}
    (hs : boxSign (sixVolBox steffenBoxLo steffenBoxHi x₀ x₁ x₂ x₃) ≠ 0) :
    sixVol (steffenPos x₀) (steffenPos x₁) (steffenPos x₂) (steffenPos x₃) ≠ 0 := by
  let iv := sixVolBox steffenBoxLo steffenBoxHi x₀ x₁ x₂ x₃
  have hmem := sixVol_mem_box steffenPos_mem_box x₀ x₁ x₂ x₃
  by_cases hpos : 0 < iv.1
  · intro h0; rw [h0, mul_zero] at hmem; linarith [Int.cast_pos (R := ℝ).mpr hpos]
  · by_cases hneg : iv.2 < 0
    · intro h0; rw [h0, mul_zero] at hmem; linarith [Int.cast_lt_zero (R := ℝ).mpr hneg]
    · exact absurd (by change (if 0 < iv.1 then (1 : ℤ) else if iv.2 < 0 then -1 else 0) = 0
                       split_ifs; omega) hs

private def steffenCheckTris1 : List (Fin 9 × Fin 9 × Fin 9) :=
  [(0, 1, 5), (0, 2, 6), (0, 5, 6), (1, 3, 7), (1, 4, 5), (1, 4, 7), (2, 3, 8)]
private def steffenCheckTris2 : List (Fin 9 × Fin 9 × Fin 9) :=
  [(2, 4, 6), (2, 4, 8), (3, 7, 8), (4, 5, 6), (4, 7, 8), (0, 1, 3), (0, 2, 3)]
private def steffenCheckEdges : List (Fin 9 × Fin 9) :=
  [(0, 1), (0, 2), (0, 3), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 7), (2, 3), (2, 4),
   (2, 6), (2, 8), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 6), (7, 8)]
private lemma steffenCheck1_ok :
    (steffenCheckTris1.all fun t ↦ steffenCheckEdges.all fun e ↦
      pairStep34Bool steffenBoxLo steffenBoxHi t e) = true := by decide
private lemma steffenCheck2_ok :
    (steffenCheckTris2.all fun t ↦ steffenCheckEdges.all fun e ↦
      pairStep34Bool steffenBoxLo steffenBoxHi t e) = true := by decide

private lemma mem_steffenCheckTris_of_mem {t : Finset (Fin 9)} (ht : t ∈ modSteffenTriangles) :
    ∃ x ∈ steffenCheckTris1 ++ steffenCheckTris2, t = {x.1, x.2.1, x.2.2} := by
  rw [modSteffenTriangles_def] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact ⟨(0, 1, 5), by decide, rfl⟩ | exact ⟨(0, 2, 6), by decide, rfl⟩
    | exact ⟨(0, 5, 6), by decide, rfl⟩ | exact ⟨(1, 3, 7), by decide, rfl⟩
    | exact ⟨(1, 4, 5), by decide, rfl⟩ | exact ⟨(1, 4, 7), by decide, rfl⟩
    | exact ⟨(2, 3, 8), by decide, rfl⟩ | exact ⟨(2, 4, 6), by decide, rfl⟩
    | exact ⟨(2, 4, 8), by decide, rfl⟩ | exact ⟨(3, 7, 8), by decide, rfl⟩
    | exact ⟨(4, 5, 6), by decide, rfl⟩ | exact ⟨(4, 7, 8), by decide, rfl⟩
    | exact ⟨(0, 1, 3), by decide, rfl⟩ | exact ⟨(0, 2, 3), by decide, rfl⟩
private lemma mem_steffenCheckEdges_of_mem {e : Finset (Fin 9)} (he : e ∈ modSteffenEdges) :
    ∃ x ∈ steffenCheckEdges, e = {x.1, x.2} := by
  obtain ⟨a, b, c, d, habcd, rfl⟩ := exists_mem_modSteffenEdgeData_of_mem_modSteffenEdges he
  have hmap : modSteffenEdgeData.map (fun p ↦ (p.1, p.2.1)) = steffenCheckEdges := rfl
  exact ⟨(a, b), hmap ▸ List.mem_map.mpr ⟨(a, b, c, d), habcd, rfl⟩, rfl⟩

/-- Certified open orientation-determinant disjointness property for the unmodified Steffen
polyhedron $\mathscr{S}$. -/
theorem isStep34Certified_steffen :
    IsStep34Certified modSteffenTriangles modSteffenEdges steffenPos := by
  have hall (t) (ht : t ∈ steffenCheckTris1 ++ steffenCheckTris2) (e)
      (he : e ∈ steffenCheckEdges) : pairStep34Bool steffenBoxLo steffenBoxHi t e = true := by
    rcases List.mem_append.mp ht with h1 | h2
    · exact List.all_eq_true.mp (List.all_eq_true.mp steffenCheck1_ok t h1) e he
    · exact List.all_eq_true.mp (List.all_eq_true.mp steffenCheck2_ok t h2) e he
  constructor
  · intro t ht y₁ _ y₂ _ y₃ _ ht_eq hy12 hy13 hy23 e he z₁ _ z₂ _ he_eq hz12 hdisj
    obtain ⟨⟨a, b, c⟩, ht_mem, rfl⟩ := mem_steffenCheckTris_of_mem ht
    obtain ⟨⟨u₁, u₂⟩, he_mem, rfl⟩ := mem_steffenCheckEdges_of_mem he
    exact (pairStep34Bool_sound steffenPos_mem_box (hall _ ht_mem _ he_mem)).1
      y₁ y₂ y₃ ht_eq hy12 hy13 hy23 z₁ z₂ he_eq hz12 hdisj
  · intro t ht y₁ _ y₂ _ y₃ _ ht_eq hy12 hy13 hy23 e he w _ he_eq hy1w hw_not
    obtain ⟨⟨a, b, c⟩, ht_mem, rfl⟩ := mem_steffenCheckTris_of_mem ht
    obtain ⟨⟨u₁, u₂⟩, he_mem, rfl⟩ := mem_steffenCheckEdges_of_mem he
    exact (pairStep34Bool_sound steffenPos_mem_box (hall _ ht_mem _ he_mem)).2
      y₁ y₂ y₃ w ht_eq hy12 hy13 hy23 he_eq hy1w hw_not

private def steffenNoExceptionalBool (t : Fin 9 × Fin 9 × Fin 9) (e : Fin 9 × Fin 9) : Bool :=
  let (a, b, c) := t; let (z₁, z₂) := e
  if z₁ != a && z₁ != b && z₁ != c && z₂ != a && z₂ != b && z₂ != c then
    boxSign (sixVolBox steffenBoxLo steffenBoxHi a b c z₁) != 0 &&
    boxSign (sixVolBox steffenBoxLo steffenBoxHi a b c z₂) != 0 &&
    boxSign (sixVolBox steffenBoxLo steffenBoxHi z₁ z₂ a b) != 0 &&
    boxSign (sixVolBox steffenBoxLo steffenBoxHi z₁ z₂ b c) != 0 &&
    boxSign (sixVolBox steffenBoxLo steffenBoxHi z₁ z₂ c a) != 0
  else true
private lemma steffenNoEx1_ok :
    (steffenCheckTris1.all fun t ↦ steffenCheckEdges.all fun e ↦
      steffenNoExceptionalBool t e) = true := by decide
private lemma steffenNoEx2_ok :
    (steffenCheckTris2.all fun t ↦ steffenCheckEdges.all fun e ↦
      steffenNoExceptionalBool t e) = true := by decide

/-- For every triangle `t` and edge `e` of $\mathscr{S}$, if `t` and `e` are disjoint then all five
orientation determinants are strictly nonzero, and if `t ∩ e = {y₁}` with `e = {y₁, w}` and
`w ∉ t` then `sixVol` on `(t, w)` is strictly nonzero. -/
theorem steffen_no_exceptional_cases :
    (∀ t ∈ modSteffenTriangles, ∀ y₁ ∈ t, ∀ y₂ ∈ t, ∀ y₃ ∈ t, t = {y₁, y₂, y₃} →
      y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      ∀ e ∈ modSteffenEdges, ∀ z₁ ∈ e, ∀ z₂ ∈ e, e = {z₁, z₂} → z₁ ≠ z₂ → Disjoint t e →
        sixVol (steffenPos y₁) (steffenPos y₂) (steffenPos y₃) (steffenPos z₁) ≠ 0 ∧
        sixVol (steffenPos y₁) (steffenPos y₂) (steffenPos y₃) (steffenPos z₂) ≠ 0 ∧
        sixVol (steffenPos z₁) (steffenPos z₂) (steffenPos y₁) (steffenPos y₂) ≠ 0 ∧
        sixVol (steffenPos z₁) (steffenPos z₂) (steffenPos y₂) (steffenPos y₃) ≠ 0 ∧
        sixVol (steffenPos z₁) (steffenPos z₂) (steffenPos y₃) (steffenPos y₁) ≠ 0) ∧
    (∀ t ∈ modSteffenTriangles, ∀ y₁ ∈ t, ∀ y₂ ∈ t, ∀ y₃ ∈ t, t = {y₁, y₂, y₃} →
      y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      ∀ e ∈ modSteffenEdges, ∀ w ∈ e, e = {y₁, w} → y₁ ≠ w → w ∉ t →
        sixVol (steffenPos y₁) (steffenPos y₂) (steffenPos y₃) (steffenPos w) ≠ 0) := by
  refine ⟨?_, isStep34Certified_steffen.2⟩
  intro t ht y₁ _ y₂ _ y₃ _ ht_eq hy12 hy13 hy23 e he z₁ _ z₂ _ he_eq hz12 hdisj
  obtain ⟨⟨a, b, c⟩, ht_mem, rfl⟩ := mem_steffenCheckTris_of_mem ht
  obtain ⟨⟨u₁, u₂⟩, he_mem, rfl⟩ := mem_steffenCheckEdges_of_mem he
  have hbool : steffenNoExceptionalBool (a, b, c) (u₁, u₂) = true := by
    rcases List.mem_append.mp ht_mem with h1 | h2
    · exact List.all_eq_true.mp (List.all_eq_true.mp steffenNoEx1_ok (a, b, c) h1) (u₁, u₂) he_mem
    · exact List.all_eq_true.mp (List.all_eq_true.mp steffenNoEx2_ok (a, b, c) h2) (u₁, u₂) he_mem
  have hnot : (u₁ != a && u₁ != b && u₁ != c && u₂ != a && u₂ != b && u₂ != c) = true := by
    have hz1 : u₁ ∉ ({a, b, c} : Finset (Fin 9)) := Finset.disjoint_right.mp hdisj (by simp)
    have hz2 : u₂ ∉ ({a, b, c} : Finset (Fin 9)) := Finset.disjoint_right.mp hdisj (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz1 hz2
    simp [hz1.1, hz1.2.1, hz1.2.2, hz2.1, hz2.2.1, hz2.2.2]
  dsimp only [steffenNoExceptionalBool] at hbool
  simp only [hnot, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hbool
  rcases hbool with ⟨⟨⟨⟨hu1, hu2⟩, he1⟩, he2⟩, he3⟩
  have hnz_u1 := ne_zero_of_steffen_boxSign hu1; have hnz_u2 := ne_zero_of_steffen_boxSign hu2
  have hnz_e1 := ne_zero_of_steffen_boxSign he1; have hnz_e2 := ne_zero_of_steffen_boxSign he2
  have hnz_e3 := ne_zero_of_steffen_boxSign he3
  have hz_perm : (z₁ = u₁ ∧ z₂ = u₂) ∨ (z₁ = u₂ ∧ z₂ = u₁) := by
    have hz1 : z₁ = u₁ ∨ z₁ = u₂ := by
      simpa using (he_eq.symm ▸ by simp : z₁ ∈ ({u₁, u₂} : Finset (Fin 9)))
    have hz2 : z₂ = u₁ ∨ z₂ = u₂ := by
      simpa using (he_eq.symm ▸ by simp : z₂ ∈ ({u₁, u₂} : Finset (Fin 9)))
    rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> simp_all
  have hd_fun (u : Fin 9) :
      sixVol (steffenPos y₁) (steffenPos y₂) (steffenPos y₃) (steffenPos u) ≠ 0 ↔
      sixVol (steffenPos a) (steffenPos b) (steffenPos c) (steffenPos u) ≠ 0 := by
    rcases sixVol_perm3_sign_eq steffenPos hy12 hy13 hy23 ht_eq.symm with hs | hs
    · rw [hs (steffenPos u)]
    · rw [hs (steffenPos u), neg_ne_zero]
  have he_fun (p q : Fin 9) :
      sixVol (steffenPos z₁) (steffenPos z₂) (steffenPos p) (steffenPos q) ≠ 0 ↔
      sixVol (steffenPos u₁) (steffenPos u₂) (steffenPos p) (steffenPos q) ≠ 0 := by
    rcases hz_perm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [show sixVol (steffenPos z₁) (steffenPos z₂) (steffenPos p) (steffenPos q) =
        -sixVol (steffenPos z₂) (steffenPos z₁) (steffenPos p) (steffenPos q) by
          rw [sixVol_def, sixVol_def]; ring, neg_ne_zero]
  have hym (y : Fin 9) (hy : y ∈ ({y₁, y₂, y₃} : Finset (Fin 9))) : y = a ∨ y = b ∨ y = c := by
    simpa using (ht_eq ▸ hy : y ∈ ({a, b, c} : Finset (Fin 9)))
  have hpair {p q : Fin 9} (hp : p = a ∨ p = b ∨ p = c) (hq : q = a ∨ q = b ∨ q = c)
      (hpq : p ≠ q) :
      sixVol (steffenPos u₁) (steffenPos u₂) (steffenPos p) (steffenPos q) ≠ 0 := by
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first | exact absurd rfl hpq | assumption | rwa [sixVol_swap23, neg_ne_zero]
  refine ⟨?_, ?_, (he_fun y₁ y₂).mpr (hpair (hym y₁ (by simp)) (hym y₂ (by simp)) hy12),
    (he_fun y₂ y₃).mpr (hpair (hym y₂ (by simp)) (hym y₃ (by simp)) hy23),
    (he_fun y₃ y₁).mpr (hpair (hym y₃ (by simp)) (hym y₁ (by simp)) hy13.symm)⟩
  · rw [hd_fun]; rcases hz_perm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  · rw [hd_fun]; rcases hz_perm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption

private lemma steffenEdgeData_sixVol_ok :
    (modSteffenEdgeData.all fun p ↦
      boxSign (sixVolBox steffenBoxLo steffenBoxHi p.1 p.2.1 p.2.2.1 p.2.2.2) != 0) = true := by
  decide

private lemma affineIndependent_steffen_perm {a b c y₁ y₂ y₃ : Fin 9}
    (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) (hy23 : y₂ ≠ y₃)
    (heq : ({y₁, y₂, y₃} : Finset (Fin 9)) = {a, b, c})
    (haff : AffineIndependent ℝ ![steffenPos a, steffenPos b, steffenPos c]) :
    AffineIndependent ℝ ![steffenPos y₁, steffenPos y₂, steffenPos y₃] := by
  have h1 : AffineIndependent ℝ (fun v : ({a, b, c} : Finset (Fin 9)) ↦ steffenPos v.1) := by
    by_cases hab : a = b
    · subst hab; exact absurd (haff.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)
    · by_cases hac : a = c
      · subst hac; exact absurd (haff.injective (a₁ := 0) (a₂ := 2) rfl) (by decide)
      · by_cases hbc : b = c
        · subst hbc; exact absurd (haff.injective (a₁ := 1) (a₂ := 2) rfl) (by decide)
        · exact (affineIndependent_finset_of_triple hab hac hbc rfl).mpr haff
  exact (affineIndependent_finset_of_triple hy12 hy13 hy23 rfl).mp (heq ▸ h1)

/-- Every triangular face of the unmodified Steffen polyhedron $\mathscr{S}$ has affinely
independent vertices in $\mathbb{R}^3$. -/
theorem affineIndependent_face_steffen :
    ∀ t ∈ modSteffenTriangles, AffineIndependent ℝ (fun v : t ↦ steffenPos v.1) := by
  intro t ht
  obtain ⟨y₁, y₂, y₃, hy12, hy13, hy23, ht_eq⟩ :=
    Finset.card_eq_three.mp (card_eq_three_of_mem_modSteffenTriangles ht)
  have he : ({y₁, y₂} : Finset (Fin 9)) ∈ modSteffenEdges := mem_edgesOfTriangles_iff.mpr
    ⟨Finset.card_pair hy12, t, ht, by rw [ht_eq]; intro z hz; simp at hz ⊢; tauto⟩
  obtain ⟨a, b, c, d, habcd, he_eq⟩ := exists_mem_modSteffenEdgeData_of_mem_modSteffenEdges he
  have hnz : sixVol (steffenPos a) (steffenPos b) (steffenPos c) (steffenPos d) ≠ 0 :=
    ne_zero_of_steffen_boxSign
      (by simpa using List.all_eq_true.mp steffenEdgeData_sixVol_ok (a, b, c, d) habcd)
  have h4 := (sixVol_ne_zero_iff_affineIndependent _ _ _ _).mp hnz
  have hmem_t : t = {a, b, c} ∨ t = {a, b, d} := (modSteffenEdgeData_spec habcd).2.2.2.2.2.2 t ht
    (by rw [← he_eq, ht_eq]; intro z hz; simp at hz ⊢; tauto)
  have haff3 : AffineIndependent ℝ ![steffenPos y₁, steffenPos y₂, steffenPos y₃] := by
    rcases hmem_t with htc | htd
    · let f : Fin 3 ↪ Fin 4 :=
        ⟨![0, 1, 2], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
      have hc : (![steffenPos a, steffenPos b, steffenPos c, steffenPos d] ∘ f) =
          ![steffenPos a, steffenPos b, steffenPos c] := by ext i j; fin_cases i <;> rfl
      exact affineIndependent_steffen_perm hy12 hy13 hy23 (ht_eq.symm.trans htc)
        (hc ▸ h4.comp_embedding f)
    · let f : Fin 3 ↪ Fin 4 :=
        ⟨![0, 1, 3], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
      have hc : (![steffenPos a, steffenPos b, steffenPos c, steffenPos d] ∘ f) =
          ![steffenPos a, steffenPos b, steffenPos d] := by ext i j; fin_cases i <;> rfl
      exact affineIndependent_steffen_perm hy12 hy13 hy23 (ht_eq.symm.trans htd)
        (hc ▸ h4.comp_embedding f)
  exact (affineIndependent_finset_of_triple hy12 hy13 hy23 ht_eq).mpr haff3

/-- The unmodified Steffen polyhedron $\mathscr{S}$ has no self-intersections. -/
theorem hasNoSelfIntersections_steffen :
    HasNoSelfIntersections modSteffenComplex steffenPos :=
  hasNoSelfIntersections_of_isStep34Certified
    (fun _ hσ ↦ (mem_complexOfTriangles_iff.mp hσ).2)
    (fun _ ht ↦ card_eq_three_of_mem_modSteffenTriangles ht)
    affineIndependent_face_steffen (modSteffenEdges_def ▸ isStep34Certified_steffen)
/-- The geometric realization of the unmodified Steffen polyhedron $\mathscr{S}$ in $\mathbb{R}^3$
is homeomorphic to the unit $2$-sphere $\mathbb{S}^2$. -/
theorem nonempty_homeomorph_sphere_steffen :
    Nonempty (polyhedronSet modSteffenComplex steffenPos ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  nonempty_homeomorph_sphere_of_isCombinatorialSphere
    isCombinatorialSphere_modSteffenComplex hasNoSelfIntersections_steffen
/-- Open stability of embeddedness for $\mathscr{S}$: every vertex placement sufficiently close to
`steffenPos` also yields a polyhedron without self-intersections. -/
theorem eventually_hasNoSelfIntersections_steffen :
    ∀ᶠ q in nhds steffenPos, HasNoSelfIntersections modSteffenComplex q :=
  eventually_hasNoSelfIntersections
    (fun _ hσ ↦ (mem_complexOfTriangles_iff.mp hσ).2)
    (fun _ ht ↦ card_eq_three_of_mem_modSteffenTriangles ht)
    affineIndependent_face_steffen (modSteffenEdges_def ▸ isStep34Certified_steffen)

/-! ### 5. One-Parameter Spatial Flex of the Unmodified Steffen Polyhedron $\mathscr{S}$ -/

private lemma vec3_basis_sum (a b c : ℝ) :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) =
      a • !₂[1, 0, 0] + b • !₂[0, 1, 0] + c • !₂[0, 0, 1] := by
  ext i; fin_cases i <;> simp

private lemma continuousAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {t₀ : ℝ}
    (h0 : ContinuousAt f₀ t₀) (h1 : ContinuousAt f₁ t₀) (h2 : ContinuousAt f₂ t₀) :
    ContinuousAt (fun t ↦ (!₂[f₀ t, f₁ t, f₂ t] : EuclideanSpace ℝ (Fin 3))) t₀ := by
  rw [show (fun t ↦ (!₂[f₀ t, f₁ t, f₂ t] : EuclideanSpace ℝ (Fin 3))) =
    fun t ↦ f₀ t • !₂[1, 0, 0] + f₁ t • !₂[0, 1, 0] + f₂ t • !₂[0, 0, 1] from
      funext fun t ↦ vec3_basis_sum (f₀ t) (f₁ t) (f₂ t)]
  exact ((h0.smul continuousAt_const).add (h1.smul continuousAt_const)).add
    (h2.smul continuousAt_const)

/-- Unit-speed trajectory $C_2(t)$ along the circle $\gamma$ centered at $\frac{1}{2}(T_2 + T_3)$
in the plane $x = 0$, starting at `steffenC2`. -/
noncomputable def steffenC2Curve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, Real.sqrt 166 / 2 + steffenCircleRadius * Real.cos (t / steffenCircleRadius),
     steffenCircleRadius * Real.sin (t / steffenCircleRadius)]
/-- Explicit coordinate vector formula for `steffenC2Curve`. -/
theorem steffenC2Curve_def (t : ℝ) : steffenC2Curve t =
    !₂[0, Real.sqrt 166 / 2 + steffenCircleRadius * Real.cos (t / steffenCircleRadius),
       steffenCircleRadius * Real.sin (t / steffenCircleRadius)] := by rfl
/-- At $t = 0$, `steffenC2Curve` evaluates to `steffenC2`. -/
@[simp, grind =] theorem steffenC2Curve_zero : steffenC2Curve 0 = steffenC2 := by
  ext i; fin_cases i
  (· simp [steffenC2Curve_def, steffenC2_def])
  (· simp [steffenC2Curve_def, steffenC2_def, steffenCircleRadius_def]; ring)
  simp [steffenC2Curve_def, steffenC2_def]
/-- Continuity of `steffenC2Curve`. -/
theorem continuous_steffenC2Curve : Continuous steffenC2Curve :=
  continuous_iff_continuousAt.mpr fun _ ↦
    continuousAt_vec3 (by fun_prop) (by fun_prop) (by fun_prop)
/-- Reversing the flex parameter swaps `steffenC2Curve` via `steffenRotL`. -/
@[simp, grind =] theorem steffenRotL_steffenC2Curve (t : ℝ) :
    steffenRotL (steffenC2Curve t) = steffenC2Curve (-t) := by
  ext i; fin_cases i <;> simp [steffenC2Curve_def, neg_div]
/-- Along $\gamma$, $|C_2(t) T_2| = 10$ for all $t \in \mathbb{R}$. -/
theorem dist_steffenC2Curve_steffenT2 (t : ℝ) : dist (steffenC2Curve t) steffenT2 = 10 := by
  apply dist_eq_of_sq_coords (by norm_num); rw [steffenC2Curve_def, steffenT2_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero]
  set θ := t / steffenCircleRadius
  have hsc : (steffenCircleRadius * Real.cos θ) ^ 2 + (steffenCircleRadius * Real.sin θ) ^ 2 =
      279 / 4 := by
    rw [mul_pow, mul_pow, ← mul_add, steffenCircleRadius_sq, Real.cos_sq_add_sin_sq, mul_one]
  linear_combination hsc
/-- Along $\gamma$, $|C_2(t) T_3| = 10$ for all $t \in \mathbb{R}$. -/
theorem dist_steffenC2Curve_steffenT3 (t : ℝ) : dist (steffenC2Curve t) steffenT3 = 10 := by
  rw [← steffenRotL.dist_map (steffenC2Curve t) steffenT3, steffenRotL_steffenC2Curve,
    steffenRotL_verts.2.2.2.1]
  exact dist_steffenC2Curve_steffenT2 (-t)

private noncomputable def sAlphaYCurve (t : ℝ) : ℝ :=
  (steffenC2Curve t 1 ^ 2 + steffenC2Curve t 2 ^ 2 - 465 / 4) / (2 * steffenC2Curve t 1)
private noncomputable def sBetaYCurve (t : ℝ) : ℝ :=
  (17 - 2 * steffenC2Curve t 2) / (2 * steffenC2Curve t 1)
private noncomputable def sAlphaXCurve (t : ℝ) : ℝ :=
  (Real.sqrt 166 * sAlphaYCurve t - 149 / 2) / 11
private noncomputable def sBetaXCurve (t : ℝ) : ℝ :=
  (Real.sqrt 166 * sBetaYCurve t - 17) / 11
private noncomputable def sQuadACurve (t : ℝ) : ℝ := 1 + sBetaXCurve t ^ 2 + sBetaYCurve t ^ 2
private noncomputable def sQuadBCurve (t : ℝ) : ℝ :=
  sAlphaXCurve t * sBetaXCurve t + sAlphaYCurve t * sBetaYCurve t - 17 / 2
private noncomputable def sQuadCCurve (t : ℝ) : ℝ :=
  sAlphaXCurve t ^ 2 + sAlphaYCurve t ^ 2 - 111 / 4
private noncomputable def sDiscCurve (t : ℝ) : ℝ :=
  sQuadBCurve t ^ 2 - sQuadACurve t * sQuadCCurve t
private noncomputable def sZPlusCurve (t : ℝ) : ℝ :=
  (-sQuadBCurve t + Real.sqrt (sDiscCurve t)) / sQuadACurve t

/-- Trajectory $A_2(t)$ of $\mathscr{S}$ solving $|A_2(t) T_1| = 10$, $|A_2(t) T_2| = 5$,
$|A_2(t) C_2(t)| = 12$ via the larger-$z$ quadratic branch. -/
noncomputable def steffenA2Curve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[sAlphaXCurve t + sBetaXCurve t * sZPlusCurve t,
     sAlphaYCurve t + sBetaYCurve t * sZPlusCurve t, sZPlusCurve t]
/-- Explicit quadratic-branch formula for `steffenA2Curve`. -/
theorem steffenA2Curve_def (t : ℝ) :
    let yc := steffenC2Curve t 1; let zc := steffenC2Curve t 2
    let αy := (yc ^ 2 + zc ^ 2 - 465 / 4) / (2 * yc); let βy := (17 - 2 * zc) / (2 * yc)
    let αx := (Real.sqrt 166 * αy - 149 / 2) / 11; let βx := (Real.sqrt 166 * βy - 17) / 11
    let qA := 1 + βx ^ 2 + βy ^ 2; let qB := αx * βx + αy * βy - 17 / 2
    let qC := αx ^ 2 + αy ^ 2 - 111 / 4; let z := (-qB + Real.sqrt (qB ^ 2 - qA * qC)) / qA
    steffenA2Curve t = !₂[αx + βx * z, αy + βy * z, z] := by rfl

private lemma sQuadACurve_pos (t : ℝ) : 0 < sQuadACurve t := by dsimp only [sQuadACurve]; positivity

private lemma sCoeffsCurve_zero :
    steffenC2Curve 0 1 = sYc ∧ steffenC2Curve 0 2 = 0 ∧
    sAlphaYCurve 0 = sAlphaY ∧ sBetaYCurve 0 = sBetaY ∧
    sAlphaXCurve 0 = sAlphaX ∧ sBetaXCurve 0 = sBetaX ∧
    sQuadACurve 0 = sQuadA ∧ sQuadBCurve 0 = sQuadB ∧
    sQuadCCurve 0 = sQuadC ∧ sDiscCurve 0 = sDisc ∧ sZPlusCurve 0 = sZPlus := by
  have hyc : steffenC2Curve 0 1 = sYc := by rw [steffenC2Curve_zero]; rfl
  have hzc : steffenC2Curve 0 2 = 0 := by rw [steffenC2Curve_zero]; rfl
  have hay : sAlphaYCurve 0 = sAlphaY := by dsimp only [sAlphaYCurve, sAlphaY]; rw [hyc, hzc]; ring
  have hby : sBetaYCurve 0 = sBetaY := by dsimp only [sBetaYCurve, sBetaY]; rw [hyc, hzc]; ring
  have hax : sAlphaXCurve 0 = sAlphaX := by dsimp only [sAlphaXCurve, sAlphaX]; rw [hay]
  have hbx : sBetaXCurve 0 = sBetaX := by dsimp only [sBetaXCurve, sBetaX]; rw [hby]
  have hqA : sQuadACurve 0 = sQuadA := by dsimp only [sQuadACurve, sQuadA]; rw [hbx, hby]
  have hqB : sQuadBCurve 0 = sQuadB := by dsimp only [sQuadBCurve, sQuadB]; rw [hax, hbx, hay, hby]
  have hqC : sQuadCCurve 0 = sQuadC := by dsimp only [sQuadCCurve, sQuadC]; rw [hax, hay]
  have hd : sDiscCurve 0 = sDisc := by dsimp only [sDiscCurve, sDisc]; rw [hqA, hqB, hqC]
  exact ⟨hyc, hzc, hay, hby, hax, hbx, hqA, hqB, hqC, hd,
    by dsimp only [sZPlusCurve, sZPlus]; rw [hqA, hqB, hd]⟩

/-- At $t = 0$, `steffenA2Curve` evaluates to `steffenA2`. -/
@[simp, grind =] theorem steffenA2Curve_zero : steffenA2Curve 0 = steffenA2 := by
  obtain ⟨_, _, hay, hby, hax, hbx, _, _, _, _, hz⟩ := sCoeffsCurve_zero
  ext i; fin_cases i <;> simp [steffenA2Curve, steffenA2, hay, hby, hax, hbx, hz]

private lemma dist_steffenA2Curve {t : ℝ} (hyc : 0 < steffenC2Curve t 1)
    (hdisc : 0 ≤ sDiscCurve t) :
    dist (steffenA2Curve t) steffenT1 = 10 ∧ dist (steffenA2Curve t) steffenT2 = 5 ∧
    dist (steffenA2Curve t) (steffenC2Curve t) = 12 := by
  have hA_ne : sQuadACurve t ≠ 0 := (sQuadACurve_pos t).ne'
  have hyc_ne : steffenC2Curve t 1 ≠ 0 := hyc.ne'
  have hlin_sq : (sQuadACurve t * sZPlusCurve t + sQuadBCurve t) ^ 2 = sDiscCurve t := by
    rw [show sQuadACurve t * sZPlusCurve t + sQuadBCurve t = Real.sqrt (sDiscCurve t) by
      dsimp only [sZPlusCurve]; field_simp [hA_ne]; ring, Real.sq_sqrt hdisc]
  have hquad : sQuadACurve t * sZPlusCurve t ^ 2 + 2 * sQuadBCurve t * sZPlusCurve t +
      sQuadCCurve t = 0 := by
    have h1 : sQuadACurve t * (sQuadACurve t * sZPlusCurve t ^ 2 +
        2 * sQuadBCurve t * sZPlusCurve t + sQuadCCurve t) =
        (sQuadACurve t * sZPlusCurve t + sQuadBCurve t) ^ 2 - sDiscCurve t := by
      dsimp only [sDiscCurve]; ring
    exact (mul_eq_zero.mp (by rw [h1, hlin_sq, sub_self])).resolve_left hA_ne
  have hT1 : (steffenA2Curve t 0 - steffenT1 0) ^ 2 + (steffenA2Curve t 1 - steffenT1 1) ^ 2 +
      (steffenA2Curve t 2 - steffenT1 2) ^ 2 = 10 ^ 2 := by
    rw [steffenT1_def]
    simp only [steffenA2Curve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero]
    dsimp only [sQuadACurve, sQuadBCurve, sQuadCCurve] at hquad; linear_combination hquad
  have hsum : steffenA2Curve t 0 ^ 2 + steffenA2Curve t 1 ^ 2 + steffenA2Curve t 2 ^ 2 =
      111 / 4 + 17 * sZPlusCurve t := by
    rw [steffenT1_def] at hT1
    simp only [steffenA2Curve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sub_zero] at hT1 ⊢
    linear_combination hT1
  have hy_rel : 2 * steffenC2Curve t 1 * steffenA2Curve t 1 =
      (steffenC2Curve t 1 ^ 2 + steffenC2Curve t 2 ^ 2 - 465 / 4) +
      (17 - 2 * steffenC2Curve t 2) * sZPlusCurve t := by
    simp only [steffenA2Curve, Matrix.cons_val_one, Matrix.cons_val_zero, sAlphaYCurve, sBetaYCurve]
    field_simp [hyc_ne]
  have hC2 : (steffenA2Curve t 0 - steffenC2Curve t 0) ^ 2 +
      (steffenA2Curve t 1 - steffenC2Curve t 1) ^ 2 +
      (steffenA2Curve t 2 - steffenC2Curve t 2) ^ 2 = 12 ^ 2 := by
    have hc0 : steffenC2Curve t 0 = 0 := by simp [steffenC2Curve_def]
    have hz_def : steffenA2Curve t 2 = sZPlusCurve t := by simp [steffenA2Curve]
    rw [hc0, show (steffenA2Curve t 0 - 0) ^ 2 + (steffenA2Curve t 1 - steffenC2Curve t 1) ^ 2 +
        (steffenA2Curve t 2 - steffenC2Curve t 2) ^ 2 =
      (steffenA2Curve t 0 ^ 2 + steffenA2Curve t 1 ^ 2 + steffenA2Curve t 2 ^ 2) -
        2 * steffenC2Curve t 1 * steffenA2Curve t 1 -
        2 * steffenC2Curve t 2 * steffenA2Curve t 2 +
        steffenC2Curve t 1 ^ 2 + steffenC2Curve t 2 ^ 2 by ring, hsum, hy_rel]
    nth_rw 1 [hz_def]; ring
  have hx_rel : 11 * steffenA2Curve t 0 =
      Real.sqrt 166 * steffenA2Curve t 1 - 17 * sZPlusCurve t - 149 / 2 := by
    simp only [steffenA2Curve, Matrix.cons_val_zero, Matrix.cons_val_one, sAlphaXCurve, sBetaXCurve]
    ring
  have hT2 : (steffenA2Curve t 0 - steffenT2 0) ^ 2 + (steffenA2Curve t 1 - steffenT2 1) ^ 2 +
      (steffenA2Curve t 2 - steffenT2 2) ^ 2 = 5 ^ 2 := by
    rw [steffenT2_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show (steffenA2Curve t 0 - -(11 : ℝ) / 2) ^ 2 +
        (steffenA2Curve t 1 - Real.sqrt 166 / 2) ^ 2 + (steffenA2Curve t 2 - 0) ^ 2 =
      (steffenA2Curve t 0 ^ 2 + steffenA2Curve t 1 ^ 2 + steffenA2Curve t 2 ^ 2) +
        11 * steffenA2Curve t 0 - Real.sqrt 166 * steffenA2Curve t 1 +
        121 / 4 + Real.sqrt 166 ^ 2 / 4 by ring,
      hsum, hx_rel, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 166)]; ring
  exact ⟨dist_eq_of_sq_coords (by norm_num) hT1, dist_eq_of_sq_coords (by norm_num) hT2,
    dist_eq_of_sq_coords (by norm_num) hC2⟩

private lemma continuousAt_sCoeffs {t : ℝ} (hyc : 0 < steffenC2Curve t 1) :
    ContinuousAt sAlphaXCurve t ∧ ContinuousAt sBetaXCurve t ∧
    ContinuousAt sAlphaYCurve t ∧ ContinuousAt sBetaYCurve t ∧
    ContinuousAt sQuadACurve t ∧ ContinuousAt sQuadBCurve t ∧ ContinuousAt sDiscCurve t := by
  have hc1 : ContinuousAt (fun s ↦ steffenC2Curve s 1) t := by
    simp only [steffenC2Curve_def, Matrix.cons_val_one, Matrix.cons_val_zero]; fun_prop
  have hc2 : ContinuousAt (fun s ↦ steffenC2Curve s 2) t := by
    simp only [steffenC2Curve_def, Matrix.cons_val]; fun_prop
  have h2yc : 2 * steffenC2Curve t 1 ≠ 0 := by positivity
  have hay : ContinuousAt sAlphaYCurve t :=
    (((hc1.pow 2).add (hc2.pow 2)).sub continuousAt_const).div (continuousAt_const.mul hc1) h2yc
  have hby : ContinuousAt sBetaYCurve t :=
    (continuousAt_const.sub (continuousAt_const.mul hc2)).div (continuousAt_const.mul hc1) h2yc
  have hax : ContinuousAt sAlphaXCurve t :=
    ((continuousAt_const.mul hay).sub continuousAt_const).div_const 11
  have hbx : ContinuousAt sBetaXCurve t :=
    ((continuousAt_const.mul hby).sub continuousAt_const).div_const 11
  have hqA : ContinuousAt sQuadACurve t :=
    (continuousAt_const.add (hbx.pow 2)).add (hby.pow 2)
  have hqB : ContinuousAt sQuadBCurve t :=
    ((hax.mul hbx).add (hay.mul hby)).sub continuousAt_const
  have hqC : ContinuousAt sQuadCCurve t :=
    ((hax.pow 2).add (hay.pow 2)).sub continuousAt_const
  exact ⟨hax, hbx, hay, hby, hqA, hqB, (hqB.pow 2).sub (hqA.mul hqC)⟩

private lemma continuousAt_steffenA2Curve {t : ℝ} (hyc : 0 < steffenC2Curve t 1) :
    ContinuousAt steffenA2Curve t := by
  obtain ⟨hax, hbx, hay, hby, hqA, hqB, hD⟩ := continuousAt_sCoeffs hyc
  have hz : ContinuousAt sZPlusCurve t :=
    (hqB.neg.add (Real.continuous_sqrt.continuousAt.comp hD)).div hqA (sQuadACurve_pos t).ne'
  exact continuousAt_vec3 (hax.add (hbx.mul hz)) (hay.add (hby.mul hz)) hz

/-- Trajectory $B_1(t)$ of $\mathscr{S}$, constructed as the Bricard $180^{\circ}$ opposite vertex
to $T_2$ across the midpoint line of $(T_3, A_2(t))$ and $(T_1, C_2(t))$. -/
noncomputable def steffenB1Curve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  bricardOppositeVertex steffenT3 (steffenA2Curve t) steffenT1 (steffenC2Curve t) steffenT2
/-- Explicit Bricard opposite-vertex formula for `steffenB1Curve`. -/
theorem steffenB1Curve_def (t : ℝ) : steffenB1Curve t =
    bricardOppositeVertex steffenT3 (steffenA2Curve t) steffenT1 (steffenC2Curve t) steffenT2 := by
  rfl
/-- At $t = 0$, `steffenB1Curve` evaluates to `steffenB1`. -/
@[simp, grind =] theorem steffenB1Curve_zero : steffenB1Curve 0 = steffenB1 := by
  rw [steffenB1Curve_def, steffenA2Curve_zero, steffenC2Curve_zero,
    steffenB1_eq_bricardOppositeVertex]

private lemma dist_steffenB1Curve {t : ℝ} (hyc : 0 < steffenC2Curve t 1)
    (hdisc : 0 ≤ sDiscCurve t)
    (hne : (1 / 2 : ℝ) • (steffenT3 + steffenA2Curve t) ≠
      (1 / 2 : ℝ) • (steffenT1 + steffenC2Curve t)) :
    dist (steffenB1Curve t) steffenT3 = 5 ∧ dist (steffenB1Curve t) (steffenA2Curve t) = 11 ∧
    dist (steffenB1Curve t) steffenT1 = 10 ∧ dist (steffenB1Curve t) (steffenC2Curve t) = 12 := by
  obtain ⟨haT1, haT2, haC2⟩ := dist_steffenA2Curve hyc hdisc
  obtain ⟨hbT3, hbA2, hbT1, hbC2⟩ := dist_bricardOppositeVertex (b₂ := steffenT2)
    (by rw [dist_comm steffenT3 steffenT1, dist_steffenT1_steffenT3, haC2])
    (by rw [dist_comm steffenT3 (steffenC2Curve t), dist_steffenC2Curve_steffenT3, haT1]) hne
  rw [← steffenB1Curve_def] at hbT3 hbA2 hbT1 hbC2
  exact ⟨by rw [hbT3, dist_comm, haT2], by rw [hbA2, dist_steffenT2_steffenT3],
    by rw [hbT1, dist_comm, dist_steffenC2Curve_steffenT2],
    by rw [hbC2, dist_comm, dist_steffenT1_steffenT2]⟩

private lemma continuousAt_steffenB1Curve {t : ℝ} (hyc : 0 < steffenC2Curve t 1)
    (hne : (1 / 2 : ℝ) • (steffenT3 + steffenA2Curve t) ≠
      (1 / 2 : ℝ) • (steffenT1 + steffenC2Curve t)) :
    ContinuousAt steffenB1Curve t := by
  let m : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ (1 / 2 : ℝ) • (steffenT3 + steffenA2Curve s)
  let u : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ (1 / 2 : ℝ) • (steffenT1 + steffenC2Curve s) - m s
  have hcm : ContinuousAt m t :=
    (continuousAt_const.add (continuousAt_steffenA2Curve hyc)).const_smul (1 / 2 : ℝ)
  have hcu : ContinuousAt u t :=
    ((continuousAt_const.add continuous_steffenC2Curve.continuousAt).const_smul (1 / 2 : ℝ)).sub hcm
  have hnsq_ne : ‖u t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))
  have hcoef : ContinuousAt (fun s ↦ 2 * (⟪steffenT2 - m s, u s⟫_ℝ / ‖u s‖ ^ 2)) t :=
    continuousAt_const.mul
      ((((continuousAt_const.sub hcm).inner hcu)).div (hcu.norm.pow 2) hnsq_ne)
  rw [show steffenB1Curve = fun s ↦
      m s + (2 * (⟪steffenT2 - m s, u s⟫_ℝ / ‖u s‖ ^ 2)) • u s - (steffenT2 - m s) by
    funext s; rw [steffenB1Curve_def, bricardOppositeVertex_def, halfTurnPoint_def]]
  exact (hcm.add (hcoef.smul hcu)).sub (continuousAt_const.sub hcm)

/-- Trajectory $\overline{A}_2(t) = L(B_1(-t))$ in the lower Bricard copy of $\mathscr{S}(t)$. -/
noncomputable def steffenA2bCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  steffenRotL (steffenB1Curve (-t))
/-- Explicit symmetry formula for `steffenA2bCurve`. -/
theorem steffenA2bCurve_def (t : ℝ) : steffenA2bCurve t = steffenRotL (steffenB1Curve (-t)) := by
  rfl
/-- Trajectory $\overline{B}_1(t) = L(A_2(-t))$ in the lower Bricard copy of $\mathscr{S}(t)$. -/
noncomputable def steffenB1bCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  steffenRotL (steffenA2Curve (-t))
/-- Explicit symmetry formula for `steffenB1bCurve`. -/
theorem steffenB1bCurve_def (t : ℝ) : steffenB1bCurve t = steffenRotL (steffenA2Curve (-t)) := by
  rfl
/-- At $t = 0$, `steffenA2bCurve` evaluates to `steffenA2b`. -/
@[simp, grind =] theorem steffenA2bCurve_zero : steffenA2bCurve 0 = steffenA2b := by
  rw [steffenA2bCurve_def, neg_zero, steffenB1Curve_zero, steffenA2b_def]
/-- At $t = 0$, `steffenB1bCurve` evaluates to `steffenB1b`. -/
@[simp, grind =] theorem steffenB1bCurve_zero : steffenB1bCurve 0 = steffenB1b := by
  rw [steffenB1bCurve_def, neg_zero, steffenA2Curve_zero, steffenB1b_def]

/-- One-parameter vertex deformation $\mathscr{S}(t)$ of the unmodified Steffen polyhedron
$\mathscr{S}$ along the circle $\gamma$. -/
noncomputable def steffenFlex (t : ℝ) : Fin 9 → EuclideanSpace ℝ (Fin 3)
  | 0 => steffenT1 | 1 => steffenT2 | 2 => steffenT3 | 3 => steffenT4 | 4 => steffenC2Curve t
  | 5 => steffenA2Curve t | 6 => steffenB1Curve t | 7 => steffenA2bCurve t
  | 8 => steffenB1bCurve t
/-- Explicit pattern-matching formula for `steffenFlex`. -/
theorem steffenFlex_def (t : ℝ) (v : Fin 9) :
    steffenFlex t v = match v with
      | 0 => steffenT1 | 1 => steffenT2 | 2 => steffenT3 | 3 => steffenT4 | 4 => steffenC2Curve t
      | 5 => steffenA2Curve t | 6 => steffenB1Curve t | 7 => steffenA2bCurve t
      | 8 => steffenB1bCurve t := by rfl
/-- Evaluation of `steffenFlex` at vertex `0` ($T_1$). -/
@[simp, grind =] theorem steffenFlex_0 (t : ℝ) : steffenFlex t 0 = steffenT1 := by rfl
/-- Evaluation of `steffenFlex` at vertex `1` ($T_2$). -/
@[simp, grind =] theorem steffenFlex_1 (t : ℝ) : steffenFlex t 1 = steffenT2 := by rfl
/-- Evaluation of `steffenFlex` at vertex `2` ($T_3$). -/
@[simp, grind =] theorem steffenFlex_2 (t : ℝ) : steffenFlex t 2 = steffenT3 := by rfl
/-- Evaluation of `steffenFlex` at vertex `3` ($T_4$). -/
@[simp, grind =] theorem steffenFlex_3 (t : ℝ) : steffenFlex t 3 = steffenT4 := by rfl
/-- Evaluation of `steffenFlex` at vertex `4` ($C_2(t)$). -/
@[simp, grind =] theorem steffenFlex_4 (t : ℝ) : steffenFlex t 4 = steffenC2Curve t := by rfl
/-- Evaluation of `steffenFlex` at vertex `5` ($A_2(t)$). -/
@[simp, grind =] theorem steffenFlex_5 (t : ℝ) : steffenFlex t 5 = steffenA2Curve t := by rfl
/-- Evaluation of `steffenFlex` at vertex `6` ($B_1(t)$). -/
@[simp, grind =] theorem steffenFlex_6 (t : ℝ) : steffenFlex t 6 = steffenB1Curve t := by rfl
/-- Evaluation of `steffenFlex` at vertex `7` ($\overline{A}_2(t)$). -/
@[simp, grind =] theorem steffenFlex_7 (t : ℝ) : steffenFlex t 7 = steffenA2bCurve t := by rfl
/-- Evaluation of `steffenFlex` at vertex `8` ($\overline{B}_1(t)$). -/
@[simp, grind =] theorem steffenFlex_8 (t : ℝ) : steffenFlex t 8 = steffenB1bCurve t := by rfl
/-- Initial condition $\mathscr{S}(0) = \mathscr{S}$. -/
@[simp, grind =] theorem steffenFlex_zero : steffenFlex 0 = steffenPos := by
  ext v i; fin_cases v <;> simp

private def IsAdmissibleSteffenParam (t : ℝ) : Prop :=
  |t| < 1 ∧ 0 < steffenC2Curve t 1 ∧ 0 < steffenC2Curve (-t) 1 ∧
  0 < sDiscCurve t ∧ 0 < sDiscCurve (-t) ∧
  (1 / 2 : ℝ) • (steffenT3 + steffenA2Curve t) ≠
    (1 / 2 : ℝ) • (steffenT1 + steffenC2Curve t) ∧
  (1 / 2 : ℝ) • (steffenT3 + steffenA2Curve (-t)) ≠
    (1 / 2 : ℝ) • (steffenT1 + steffenC2Curve (-t)) ∧
  HasNoSelfIntersections modSteffenComplex (steffenFlex t)

private lemma exists_admissible_steffenFlexRadius :
    ∃ r > 0, ∀ t : ℝ, |t| < r → IsAdmissibleSteffenParam t := by
  obtain ⟨hyc0, _, _, _, _, _, _, _, _, hd0, _⟩ := sCoeffsCurve_zero
  have hyc_pos0 : 0 < steffenC2Curve 0 1 := hyc0 ▸ sYc_pos
  have hdisc_pos0 : 0 < sDiscCurve 0 := hd0 ▸ sDisc_pos
  have hmid_ne0 : (1 / 2 : ℝ) • (steffenT3 + steffenA2Curve 0) ≠
      (1 / 2 : ℝ) • (steffenT1 + steffenC2Curve 0) := by
    rw [steffenA2Curve_zero, steffenC2Curve_zero]; exact steffen_midpoint_bricard_ne
  have hc_neg : ContinuousAt (fun t : ℝ ↦ -t) 0 := continuousAt_id.neg
  have hev_abs : ∀ᶠ t : ℝ in nhds 0, |t| < 1 :=
    Filter.mem_of_superset (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
      fun t ht ↦ abs_lt.mpr ht
  have hev_yc : ∀ᶠ t : ℝ in nhds 0, 0 < steffenC2Curve t 1 := by
    have hc1 : ContinuousAt (fun s ↦ steffenC2Curve s 1) 0 := by
      simp only [steffenC2Curve_def, Matrix.cons_val_one, Matrix.cons_val_zero]; fun_prop
    exact continuousAt_const.eventually_lt hc1 hyc_pos0
  have hev_disc : ∀ᶠ t : ℝ in nhds 0, 0 < sDiscCurve t :=
    continuousAt_const.eventually_lt (continuousAt_sCoeffs hyc_pos0).2.2.2.2.2.2 hdisc_pos0
  have hmid_cont : ContinuousAt (fun t : ℝ ↦
      (1 / 2 : ℝ) • (steffenT3 + steffenA2Curve t) -
        (1 / 2 : ℝ) • (steffenT1 + steffenC2Curve t)) 0 :=
    ((continuousAt_const.add (continuousAt_steffenA2Curve hyc_pos0)).const_smul
      (1 / 2 : ℝ)).sub
      ((continuousAt_const.add continuous_steffenC2Curve.continuousAt).const_smul (1 / 2 : ℝ))
  have hev_mid : ∀ᶠ t : ℝ in nhds 0,
      (1 / 2 : ℝ) • (steffenT3 + steffenA2Curve t) ≠
        (1 / 2 : ℝ) • (steffenT1 + steffenC2Curve t) :=
    (hmid_cont.eventually_ne (sub_ne_zero.mpr hmid_ne0)).mono fun _ h ↦ sub_ne_zero.mp h
  have hcont_flex : ContinuousAt steffenFlex 0 := by
    refine continuousAt_pi.mpr fun v ↦ ?_
    fin_cases v <;> first
      | exact continuousAt_const
      | exact continuous_steffenC2Curve.continuousAt
      | exact continuousAt_steffenA2Curve hyc_pos0
      | exact continuousAt_steffenB1Curve hyc_pos0 hmid_ne0
      | exact steffenRotL.continuous.continuousAt.comp
          ((continuousAt_steffenB1Curve (by simpa using hyc_pos0)
            (by simpa using hmid_ne0)).comp hc_neg)
      | exact steffenRotL.continuous.continuousAt.comp
          ((continuousAt_steffenA2Curve (by simpa using hyc_pos0)).comp hc_neg)
  have hev_emb : ∀ᶠ t : ℝ in nhds 0, HasNoSelfIntersections modSteffenComplex (steffenFlex t) :=
    hcont_flex.eventually (steffenFlex_zero.symm ▸ eventually_hasNoSelfIntersections_steffen)
  have hall : ∀ᶠ t : ℝ in nhds 0, IsAdmissibleSteffenParam t :=
    hev_abs.and (hev_yc.and ((hc_neg.eventually (by simpa only [neg_zero] using hev_yc)).and
      (hev_disc.and ((hc_neg.eventually (by simpa only [neg_zero] using hev_disc)).and
        (hev_mid.and ((hc_neg.eventually (by simpa only [neg_zero] using hev_mid)).and hev_emb))))))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp hall
  exact ⟨r, hr_pos, fun t ht ↦ hr_ball (by rwa [Real.dist_0_eq_abs])⟩

/-- Certified positive parameter radius `steffenFlexRadius > 0` on which the $1$-parameter flex
`steffenFlex` of $\mathscr{S}$ remains continuous, preserves all $21$ edge lengths, and has no
self-intersections. -/
noncomputable def steffenFlexRadius : ℝ := exists_admissible_steffenFlexRadius.choose
/-- Strict positivity of `steffenFlexRadius`. -/
theorem steffenFlexRadius_pos : 0 < steffenFlexRadius :=
  exists_admissible_steffenFlexRadius.choose_spec.1
private lemma admissible_steffen_of_abs_lt {t : ℝ} (ht : |t| < steffenFlexRadius) :
    IsAdmissibleSteffenParam t :=
  exists_admissible_steffenFlexRadius.choose_spec.2 t ht

/-- For $|t| < \mathrm{steffenFlexRadius}$, $\mathscr{S}(t)$ has no self-intersections. -/
theorem hasNoSelfIntersections_steffenFlex {t : ℝ} (ht : |t| < steffenFlexRadius) :
    HasNoSelfIntersections modSteffenComplex (steffenFlex t) :=
  (admissible_steffen_of_abs_lt ht).2.2.2.2.2.2.2

private lemma continuousAt_steffenFlex {t : ℝ} (ht : |t| < steffenFlexRadius) (v : Fin 9) :
    ContinuousAt (fun s ↦ steffenFlex s v) t := by
  rcases admissible_steffen_of_abs_lt ht with ⟨_, hyc, hycn, _, _, hmid, hmidn, _⟩
  fin_cases v <;> first
    | exact continuousAt_const | exact continuous_steffenC2Curve.continuousAt
    | exact continuousAt_steffenA2Curve hyc
    | exact continuousAt_steffenB1Curve hyc hmid
    | exact steffenRotL.continuous.continuousAt.comp
        ((continuousAt_steffenB1Curve hycn hmidn).comp continuousAt_id.neg)
    | exact steffenRotL.continuous.continuousAt.comp
        ((continuousAt_steffenA2Curve hycn).comp continuousAt_id.neg)

/-- For $|t| < \mathrm{steffenFlexRadius}$, $\mathscr{S}(t)$ preserves all edge lengths of
`modSteffenComplex`. -/
theorem dist_steffenFlex_eq_of_mem {t : ℝ} (ht : |t| < steffenFlexRadius) {u v : Fin 9}
    (huv : ({u, v} : Finset (Fin 9)) ∈ modSteffenComplex) :
    dist (steffenFlex t u) (steffenFlex t v) = dist (steffenPos u) (steffenPos v) := by
  rcases eq_or_ne u v with rfl | hne
  · simp
  · have hedge : ({u, v} : Finset (Fin 9)) ∈ modSteffenEdges := by
      rw [modSteffenEdges_def, mem_edgesOfTriangles_iff]
      exact ⟨Finset.card_pair hne, (mem_complexOfTriangles_iff.mp huv).2⟩
    obtain ⟨a, b, c, d, habcd, heq⟩ := exists_mem_modSteffenEdgeData_of_mem_modSteffenEdges hedge
    have hu : u ∈ ({a, b} : Finset (Fin 9)) := heq ▸ Finset.mem_insert_self u {v}
    have hv : v ∈ ({a, b} : Finset (Fin 9)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    suffices hd : dist (steffenFlex t a) (steffenFlex t b) = dist (steffenPos a) (steffenPos b) by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl hne
      · exact hd
      · rw [dist_comm (steffenFlex t u), dist_comm (steffenPos u)]; exact hd
      · exact absurd rfl hne
    rcases admissible_steffen_of_abs_lt ht with ⟨_, hyc, hycn, hd, hdn, hmid, hmidn, _⟩
    obtain ⟨haT1, haT2, haC2⟩ := dist_steffenA2Curve hyc hd.le
    obtain ⟨hbT3, hbA2, hbT1, hbC2⟩ := dist_steffenB1Curve hyc hd.le hmid
    obtain ⟨haT1n, haT2n, haC2n⟩ := dist_steffenA2Curve hycn hdn.le
    obtain ⟨hbT3n, hbA2n, hbT1n, hbC2n⟩ := dist_steffenB1Curve hycn hdn.le hmidn
    have hcL : steffenRotL (steffenC2Curve (-t)) = steffenC2Curve t := by
      rw [steffenRotL_steffenC2Curve, neg_neg]
    have hbbT4 : dist (steffenB1bCurve t) steffenT4 = 10 := by
      rw [steffenB1bCurve_def, ← steffenRotL_verts.1, steffenRotL.dist_map]; exact haT1n
    have hbbT3 : dist (steffenB1bCurve t) steffenT3 = 5 := by
      rw [steffenB1bCurve_def, ← steffenRotL_verts.2.2.1, steffenRotL.dist_map]; exact haT2n
    have hbbC2 : dist (steffenB1bCurve t) (steffenC2Curve t) = 12 := by
      rw [steffenB1bCurve_def, ← hcL, steffenRotL.dist_map]; exact haC2n
    have habT2 : dist (steffenA2bCurve t) steffenT2 = 5 := by
      rw [steffenA2bCurve_def, ← steffenRotL_verts.2.2.2.1, steffenRotL.dist_map]; exact hbT3n
    have habbb : dist (steffenA2bCurve t) (steffenB1bCurve t) = 11 := by
      rw [steffenA2bCurve_def, steffenB1bCurve_def, steffenRotL.dist_map]; exact hbA2n
    have habT4 : dist (steffenA2bCurve t) steffenT4 = 10 := by
      rw [steffenA2bCurve_def, ← steffenRotL_verts.1, steffenRotL.dist_map]; exact hbT1n
    have habC2 : dist (steffenA2bCurve t) (steffenC2Curve t) = 12 := by
      rw [steffenA2bCurve_def, ← hcL, steffenRotL.dist_map]; exact hbC2n
    have hmap : modSteffenEdgeData.map (fun p ↦ (p.1, p.2.1)) = steffenCheckEdges := rfl
    have hab := hmap ▸ List.mem_map_of_mem
      (f := fun p : Fin 9 × Fin 9 × Fin 9 × Fin 9 ↦ (p.1, p.2.1)) habcd
    simp only [steffenCheckEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    (· simp); (· simp); (· simp); (· simp [dist_comm steffenT1, haT1, dist_steffenA2_steffenT1])
    (· simp [dist_comm steffenT1, hbT1, dist_steffenB1_steffenT1]); (· simp)
    (· simp [dist_comm steffenT2, dist_steffenC2Curve_steffenT2, dist_steffenC2_steffenT2])
    (· simp [dist_comm steffenT2, haT2, dist_steffenA2_steffenT2])
    (· simp [dist_comm steffenT2, habT2, dist_steffenA2b_steffenT2]); (· simp)
    (· simp [dist_comm steffenT3, dist_steffenC2Curve_steffenT3, dist_steffenC2_steffenT3])
    (· simp [dist_comm steffenT3, hbT3, dist_steffenB1_steffenT3])
    (· simp [dist_comm steffenT3, hbbT3, dist_steffenB1b_steffenT3])
    (· simp [dist_comm steffenT4, habT4, dist_steffenA2b_steffenT4])
    (· simp [dist_comm steffenT4, hbbT4, dist_steffenB1b_steffenT4])
    (· simp [dist_comm (steffenC2Curve t), dist_comm steffenC2, haC2, dist_steffenA2_steffenC2])
    (· simp [dist_comm (steffenC2Curve t), dist_comm steffenC2, hbC2, dist_steffenB1_steffenC2])
    (· simp [dist_comm (steffenC2Curve t), dist_comm steffenC2, habC2, dist_steffenA2b_steffenC2])
    (· simp [dist_comm (steffenC2Curve t), dist_comm steffenC2, hbbC2, dist_steffenB1b_steffenC2])
    (· simp [dist_comm (steffenA2Curve t), hbA2, dist_steffenA2_steffenB1])
    simp [habbb, dist_steffenA2b_steffenB1b]

private def steffenMaxDiffSq (a₀ b₀ a₁ b₁ : ℤ) : ℤ := max ((b₀ - a₁) ^ 2) ((b₁ - a₀) ^ 2)
private def steffenBoxDistSum (a b : Fin 9) : ℤ :=
  ∑ i : Fin 3, steffenMaxDiffSq (steffenBoxLo a i) (steffenBoxHi a i)
    (steffenBoxLo b i) (steffenBoxHi b i)

private lemma steffenPos_dist_le_C2_T4 (u v : Fin 9) :
    dist (steffenPos u) (steffenPos v) ≤ dist steffenC2 steffenT4 := by
  have h04 : dist steffenT1 steffenC2 = dist steffenC2 steffenT4 := by
    rw [← steffenRotL.dist_map steffenT1 steffenC2, steffenRotL_verts.1,
      steffenRotL_verts.2.2.2.2, dist_comm]
  by_cases hp : (u, v) = (0, 4) ∨ (u, v) = (4, 0) ∨ (u, v) = (3, 4) ∨ (u, v) = (4, 3)
  · rcases hp with h | h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · simp [h04]
    · simp [dist_comm steffenC2 steffenT1, h04]
    · simp [dist_comm]
    · simp
  · push Not at hp; rcases hp with ⟨h04p, h40p, h34p, h43p⟩
    have hcheck : ∀ a b : Fin 9, (a, b) ≠ (0, 4) → (a, b) ≠ (4, 0) →
        (a, b) ≠ (3, 4) → (a, b) ≠ (4, 3) → steffenBoxDistSum a b ≤ 289000000 := by decide
    have hcoord (i : Fin 3) : (1000 * steffenPos u i - 1000 * steffenPos v i) ^ 2 ≤
        (steffenMaxDiffSq (steffenBoxLo u i) (steffenBoxHi u i)
          (steffenBoxLo v i) (steffenBoxHi v i) : ℝ) := by
      obtain ⟨hu0, hu1⟩ := steffenPos_mem_box u i; obtain ⟨hv0, hv1⟩ := steffenPos_mem_box v i
      rw [steffenMaxDiffSq, Int.cast_max, Int.cast_pow, Int.cast_pow, Int.cast_sub, Int.cast_sub]
      rcases le_total 0 (1000 * steffenPos u i - 1000 * steffenPos v i) with hnn | hnp
      · refine (sq_le_sq.mpr ?_).trans (le_max_left _ _)
        rw [abs_of_nonneg hnn, abs_of_nonneg (by linarith)]; linarith
      · refine (sq_le_sq.mpr ?_).trans (le_max_right _ _)
        rw [abs_of_nonpos hnp, abs_of_nonneg (by linarith)]; linarith
    have hleR : ((steffenBoxDistSum u v : ℤ) : ℝ) ≤ 289000000 :=
      by exact_mod_cast hcheck u v h04p h40p h34p h43p
    rw [steffenBoxDistSum, Fin.sum_univ_three] at hleR; push_cast at hleR
    have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
    have h17 : dist (steffenPos u) (steffenPos v) ^ 2 ≤ 289 := by
      rw [dist_sq_coords]
      linarith [show 1000000 * ((steffenPos u 0 - steffenPos v 0) ^ 2 +
          (steffenPos u 1 - steffenPos v 1) ^ 2 + (steffenPos u 2 - steffenPos v 2) ^ 2) =
        (1000 * steffenPos u 0 - 1000 * steffenPos v 0) ^ 2 +
          (1000 * steffenPos u 1 - 1000 * steffenPos v 1) ^ 2 +
          (1000 * steffenPos u 2 - 1000 * steffenPos v 2) ^ 2 by ring]
    have hC2T4 : (289 : ℝ) ≤ dist steffenC2 steffenT4 ^ 2 := by
      rw [dist_sq_coords, steffenC2_def, steffenT4_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero]
      have hyc := (steffenPos_mem_box 4 1).1; rw [steffenPos_4, steffenC2_def] at hyc
      change ((14793 : ℤ) : ℝ) ≤ _ at hyc; norm_num only at hyc
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hyc; nlinarith
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp (h17.trans hC2T4)

private lemma dist_steffenC2_lt_steffenC2Curve_T4 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    dist steffenC2 steffenT4 < dist (steffenC2Curve t) steffenT4 := by
  have hR_gt : (8 : ℝ) < steffenCircleRadius := by
    rw [steffenCircleRadius_def]; linarith [sqrt_31_tight_bounds.1]
  set θ := t / steffenCircleRadius
  have hθ_pos : 0 < θ := div_pos ht0 steffenCircleRadius_pos
  have hθ_lt : θ < 1 / 8 := by
    rw [div_lt_iff₀ steffenCircleRadius_pos]; linarith
  have hsin : θ - θ ^ 3 / 6 < Real.sin θ := Real.sin_gt_sub_cube hθ_pos
  have hcos : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hs166 : Real.sqrt 166 < 13 := by linarith [sqrt_166_tight_bounds.2]
  have htrig_pos : 0 < 17 * Real.sin θ - Real.sqrt 166 * (1 - Real.cos θ) := by
    have h1n : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
    have hmul : Real.sqrt 166 * (1 - Real.cos θ) ≤ 13 * (θ ^ 2 / 2) :=
      (mul_le_mul_of_nonneg_right hs166.le h1n).trans (by linarith)
    have hcub : θ ^ 3 ≤ θ / 64 := by nlinarith
    have hsq : θ ^ 2 ≤ θ / 8 := by nlinarith
    nlinarith
  have hdiff : dist (steffenC2Curve t) steffenT4 ^ 2 - dist steffenC2 steffenT4 ^ 2 =
      steffenCircleRadius * (17 * Real.sin θ - Real.sqrt 166 * (1 - Real.cos θ)) := by
    rw [dist_sq_coords, dist_sq_coords, steffenC2Curve_def, steffenC2_def, steffenT4_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero]
    have hsc : (steffenCircleRadius * Real.cos θ) ^ 2 + (steffenCircleRadius * Real.sin θ) ^ 2 =
        steffenCircleRadius ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    have hR : (Real.sqrt 166 + 3 * Real.sqrt 31) / 2 =
        Real.sqrt 166 / 2 + steffenCircleRadius := by rw [steffenCircleRadius_def]; ring
    rw [hR]; linear_combination hsc
  have hsq_lt : dist steffenC2 steffenT4 ^ 2 < dist (steffenC2Curve t) steffenT4 ^ 2 := by
    linarith [mul_pos steffenCircleRadius_pos htrig_pos]
  exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp hsq_lt

private lemma not_areCongruentSurfaces_steffenFlex {t : ℝ} (ht : t ∈ Set.Ioo 0 steffenFlexRadius) :
    ¬ AreCongruentSurfaces (polyhedronSet modSteffenComplex steffenPos)
        (polyhedronSet modSteffenComplex (steffenFlex t)) := by
  have ht1 : t < 1 := (abs_lt.mp (admissible_steffen_of_abs_lt (by
    rw [abs_of_pos ht.1]; exact ht.2)).1).2
  exact not_areCongruentSurfaces_of_strict_diameter_symm (u₀ := 4) (v₀ := 3)
    steffenPos_dist_le_C2_T4 (by
      simpa only [steffenFlex_4, steffenFlex_3] using dist_steffenC2_lt_steffenC2Curve_T4 ht.1 ht1)

/-- `steffenFlex` is a spatial flex of the unmodified Steffen polyhedron $\mathscr{S}$ on
$[0, \mathrm{steffenFlexRadius})$. -/
theorem isSpatialFlex_steffenFlex :
    IsSpatialFlex modSteffenComplex steffenPos 0 steffenFlexRadius steffenFlex :=
  ⟨steffenFlexRadius_pos, steffenFlex_zero,
    fun v _ ht ↦
      (continuousAt_steffenFlex (by rw [abs_of_nonneg ht.1]; exact ht.2) v).continuousWithinAt,
    fun _ ht _ _ huv ↦
      dist_steffenFlex_eq_of_mem (by rw [abs_of_nonneg ht.1]; exact ht.2) huv,
    fun _ ht ↦ not_areCongruentSurfaces_steffenFlex ht⟩

/-- The unmodified Steffen polyhedron $\mathscr{S}$ is a flexible polyhedron in $\mathbb{R}^3$. -/
theorem isFlexiblePolyhedron_steffen :
    IsFlexiblePolyhedron modSteffenComplex steffenPos :=
  ⟨0, steffenFlexRadius, steffenFlex, isSpatialFlex_steffenFlex⟩

/-- Along the flex `steffenFlex` of $\mathscr{S}$, the diagonal $T_2 T_3$ (`1, 2`) has constant
length $11$. -/
theorem dist_steffenFlex_T2_T3 (t : ℝ) :
    dist (steffenFlex t 1) (steffenFlex t 2) = 11 := by simp [dist_steffenT2_steffenT3]

/-! ### 6. Four-Parameter Flex Family of $\mathscr{P}$ -/

/-- Copy index `(polyPSource v).1` of every vertex `v` of $\mathscr{P}$ lies in `{0, 1, 2, 3}`. -/
theorem polyPSource_fst_lt_four (v : Fin 26) : (polyPSource v).1 < 4 := by revert v; decide

/-- Four-parameter vertex deformation family of $\mathscr{P}$ parameterized by
$\tau : \mathrm{Fin}\ 4 \to \mathbb{R}$, where the four copies $\mathscr{M}$, $K(\mathscr{M})$,
$K^2(\mathscr{M})$, and $K^3(\mathscr{M})$ flex independently with parameters
$\tau_0, \tau_1, \tau_2, \tau_3$ along the circles $\gamma, K(\gamma), K^2(\gamma), K^3(\gamma)$. -/
noncomputable def polyPFourParamFlex (τ : Fin 4 → ℝ) (v : Fin 26) : EuclideanSpace ℝ (Fin 3) :=
  (rotK^[(polyPSource v).1])
    (modSteffenFlex (τ ⟨(polyPSource v).1, polyPSource_fst_lt_four v⟩) (polyPSource v).2)
/-- Explicit formula for `polyPFourParamFlex`. -/
theorem polyPFourParamFlex_def (τ : Fin 4 → ℝ) (v : Fin 26) :
    polyPFourParamFlex τ v = (rotK^[(polyPSource v).1])
      (modSteffenFlex (τ ⟨(polyPSource v).1, polyPSource_fst_lt_four v⟩) (polyPSource v).2) := by
  rfl
/-- Restricting `polyPFourParamFlex` to the diagonal $\tau = (t, t, t, t)$ recovers the special
$K$-invariant one-parameter flex `polyPFlex t`. -/
theorem polyPFourParamFlex_diagonal (t : ℝ) :
    polyPFourParamFlex (fun _ ↦ t) = polyPFlex t := by
  ext v i; rw [polyPFourParamFlex_def, polyPFlex_def]
/-- At $\tau = 0$, the four-parameter flex evaluates to the initial polyhedron $\mathscr{P}$. -/
@[simp, grind =] theorem polyPFourParamFlex_zero : polyPFourParamFlex 0 = polyPPos := by
  rw [Pi.zero_def, polyPFourParamFlex_diagonal, polyPFlex_zero]

private def copyToPolyP : Fin 4 → Fin 9 → Fin 26
  | 0 => modSteffenToPolyP | 1 => copy1ToPolyP | 2 => copy2ToPolyP | 3 => copy3ToPolyP
private def polyPSrcFin4 (v : Fin 26) : Fin 4 := ⟨(polyPSource v).1, polyPSource_fst_lt_four v⟩

private lemma polyPFourParamFlex_copyToPolyP (τ : Fin 4 → ℝ) (k : Fin 4) (w : Fin 9) :
    polyPFourParamFlex τ (copyToPolyP k w) = (rotK^[k.1]) (modSteffenFlex (τ k) w) := by
  rw [show polyPFourParamFlex τ (copyToPolyP k w) =
    polyPFlex (τ (polyPSrcFin4 (copyToPolyP k w))) (copyToPolyP k w) by
      rw [polyPFourParamFlex_def, polyPFlex_def]; rfl]
  have hkw : (k, w, copyToPolyP k w, polyPSrcFin4 (copyToPolyP k w)) ∈
      ([(0,0,0,0), (0,1,1,0), (0,2,2,0), (0,3,3,0), (0,4,4,0), (0,5,5,0), (0,6,6,0), (0,7,7,0),
        (0,8,8,0), (1,0,0,0), (1,1,9,1), (1,2,1,0), (1,3,3,0), (1,4,10,1), (1,5,11,1), (1,6,12,1),
        (1,7,13,1), (1,8,14,1), (2,0,0,0), (2,1,15,2), (2,2,9,1), (2,3,3,0), (2,4,16,2),
        (2,5,17,2), (2,6,18,2), (2,7,19,2), (2,8,20,2), (3,0,0,0), (3,1,2,0), (3,2,15,2),
        (3,3,3,0), (3,4,21,3), (3,5,22,3), (3,6,23,3), (3,7,24,3), (3,8,25,3)] :
        List (Fin 4 × Fin 9 × Fin 26 × Fin 4)) := by revert k w; decide
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hkw
  rcases hkw with ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ |
    ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ |
    ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ |
    ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ |
    ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ |
    ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ |
    ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ |
    ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ |
    ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ |
    ⟨rfl, rfl, h1, h2⟩ <;> (rw [h2, h1]; simp)

private def modSteffenNonGluedTris : Finset (Finset (Fin 9)) :=
  { {0, 1, 5}, {0, 2, 6}, {0, 5, 6}, {1, 3, 7}, {1, 4, 5}, {1, 4, 7},
    {2, 3, 8}, {2, 4, 6}, {2, 4, 8}, {3, 7, 8}, {4, 5, 6}, {4, 7, 8} }
private lemma modSteffenNonGluedTris_subset : modSteffenNonGluedTris ⊆ modSteffenTriangles := by
  rw [modSteffenTriangles_def]; decide
private lemma biUnion_copyToPolyP_eq_polyPTriangles :
    ((Finset.univ : Finset (Fin 4)).biUnion fun k ↦
      modSteffenNonGluedTris.image fun m ↦ m.image (copyToPolyP k)) = polyPTriangles := by
  rw [polyPTriangles_def]; decide
private lemma dist_rotK_iterate (k : ℕ) (x y : EuclideanSpace ℝ (Fin 3)) :
    dist ((rotK^[k]) x) ((rotK^[k]) y) = dist x y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rotK.dist_map, ih]

/-- Whenever $|\tau_k| < \mathrm{flexRadius}$ for all $k \in \mathrm{Fin}\ 4$, `polyPFourParamFlex`
preserves all edge lengths of `polyPComplex`. -/
theorem dist_polyPFourParamFlex_eq_of_mem {τ : Fin 4 → ℝ}
    (hτ : ∀ k : Fin 4, |τ k| < flexRadius) {u v : Fin 26}
    (huv : ({u, v} : Finset (Fin 26)) ∈ polyPComplex) :
    dist (polyPFourParamFlex τ u) (polyPFourParamFlex τ v) = dist (polyPPos u) (polyPPos v) := by
  obtain ⟨_, t, ht, hsub⟩ := mem_complexOfTriangles_iff.mp huv
  rw [← biUnion_copyToPolyP_eq_polyPTriangles, Finset.mem_biUnion] at ht
  obtain ⟨k, _, hm_img⟩ := ht; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hm_img
  obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp (hsub (Finset.mem_insert_self u {v}))
  obtain ⟨v', hv', rfl⟩ :=
    Finset.mem_image.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
  have huv_mod : ({u', v'} : Finset (Fin 9)) ∈ modSteffenComplex := by
    refine mem_complexOfTriangles_iff.mpr
      ⟨⟨u', Finset.mem_insert_self u' {v'}⟩, m, modSteffenNonGluedTris_subset hm, fun z hz ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hpos0 (w : Fin 9) : polyPPos (copyToPolyP k w) = (rotK^[k.1]) (modSteffenPos w) := by
    rw [← congrFun polyPFourParamFlex_zero (copyToPolyP k w),
      polyPFourParamFlex_copyToPolyP 0 k w, Pi.zero_apply, modSteffenFlex_zero_apply]
  rw [polyPFourParamFlex_copyToPolyP, polyPFourParamFlex_copyToPolyP, hpos0, hpos0,
    dist_rotK_iterate, dist_rotK_iterate]
  exact dist_modSteffenFlex_eq_of_mem (hτ k) huv_mod

/-- For all parameter tuples $\tau \in \mathbb{R}^4$ sufficiently close to $0$, the four-parameter
deformation `polyPFourParamFlex τ` has no self-intersections. -/
theorem eventually_hasNoSelfIntersections_polyPFourParamFlex :
    ∀ᶠ τ in nhds (0 : Fin 4 → ℝ), HasNoSelfIntersections polyPComplex (polyPFourParamFlex τ) := by
  have hcont : ContinuousAt polyPFourParamFlex (0 : Fin 4 → ℝ) :=
    continuousAt_pi.mpr fun v ↦ (rotK.continuous.iterate (polyPSource v).1).continuousAt.comp <|
      ContinuousAt.comp (g := fun s : ℝ ↦ modSteffenFlex s (polyPSource v).2)
        (f := fun τ : Fin 4 → ℝ ↦ τ (polyPSrcFin4 v))
        (differentiableAt_modSteffenFlex_zero _).continuousAt (continuous_apply _).continuousAt
  exact hcont.eventually (polyPFourParamFlex_zero.symm ▸ eventually_hasNoSelfIntersections_polyP)

end FlexibleDihedralAngles
