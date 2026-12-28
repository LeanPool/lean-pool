/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
/- Copied from https://github.com/google-deepmind/formal-papers-2024,
commit 386f845dce130a8604f86e8df99303918c544a9f:
  `arxiv/2406.14147/Papers/arxiv_2406_14147/Coordinates.lean`.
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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.IntervalCases

/-!
# Exact Radical Coordinates, Symmetry Rotations, and Interval Enclosures

Exact radical vertex coordinates, spatial symmetry rotations $L$ and $K$, edge-length
verifications, root-sign properties, and certified integer interval enclosures at scale $1000$
for the modified Steffen polyhedron $\mathscr{M}$ and the flexible polyhedron $\mathscr{P}$ from
Victor Alexandrov and Evgenii Volokitin (`arXiv:2406.14147v2`), under standard Lean axioms.

## Main declarations

- **Radical parameters**: `rhoVal`, `omega1`, `omega2`, `omega3`, unfolding equations `*_def`,
  and positivity lemmas `rhoVal_pos` and `rhoVal_nonneg`.
- **Symmetry rotations**: `rotLMatrix`, `rotKMatrix`, and bundled linear isometric equivalences
  `rotL` and `rotK` on `EuclideanSpace ℝ (Fin 3)` with `@[simp, grind =]` coordinate formulas,
  involution/period-$4$ and dihedral commutation laws (`rotL_rotL`, `rotK_pow_four`, `rotL_rotK`,
  `rotL_rotK_pow_two`, `rotL_rotK_pow_three`, `rotK_symm_eq_pow_three`), and determinant-$1$
  proofs (`rotL_det_one`, `rotK_det_one`).
- **Exact vertex coordinates**: `ptT1`, `ptT2`, `ptT3`, `ptT4`, `ptC2`, `ptA2`, `ptB1`, `ptA2b`,
  `ptB1b`, unfolding equations `*_def`, indexed vertex maps `modSteffenPos : Fin 9 → ...` and
  `polyPPos : Fin 26 → ...` with `@[simp, grind =]` evaluation lemmas, copy embeddings
  `modSteffenToPolyP`, `copy1ToPolyP`, `copy2ToPolyP`, `copy3ToPolyP`, and coordinate-matching
  theorems `ptA2b_eq_table1`, `ptB1b_eq_table1`, `polyPPos_coords`.
- **Edge-length & orthogonality checks**: exact `dist` proofs for all edges of $\mathscr{M}$,
  `inner_ptT2_ptT3` (the $90^\circ$ dihedral angle of $\mathscr{M}$ along $T_1T_4$), and
  `cos_steffen_dihedral_angle`.
- **Certified integer interval enclosures & root signs**: `sqrt_two_bounds`, `sqrt_31_bounds`,
  `sqrt_167_bounds`, `sqrt_rhoVal_bounds`, `modSteffenBoxLo`, `modSteffenBoxHi`, `rotKBoxLo`,
  `rotKBoxHi`, `polyPBoxLo`, `polyPBoxHi`, enclosure theorems `modSteffenPos_mem_box`,
  `rotK_mem_box`, `polyPPos_mem_box`, and $z$-coordinate sign proofs `ptA2_z_pos`, `ptB1_z_neg`.

## Source correspondence

- Formalized version: `arXiv:2406.14147v2`.
- `alex_volok_eng.tex`: Section 4, eq. (1), Table 1, Lemma 2, Section 6, eq. (5), and Table 2.

## Formalization Notes

None.
-/

@[expose] public section

namespace FlexibleDihedralAngles

open scoped InnerProductSpace

section Constants

/-- Auxiliary radical parameter $\rho = 167(1712315512948039256 +
297671463726717927\sqrt{31})$. -/
noncomputable def rhoVal : ℝ :=
  167 * (1712315512948039256 + 297671463726717927 * Real.sqrt 31)

/-- Auxiliary radical parameter $\omega_1 = 237(670333576 - 497644539\sqrt{31})$. -/
noncomputable def omega1 : ℝ :=
  237 * (670333576 - 497644539 * Real.sqrt 31)

/-- Auxiliary radical parameter $\omega_2 = 3(26431711823 - 892912093\sqrt{31})$. -/
noncomputable def omega2 : ℝ :=
  3 * (26431711823 - 892912093 * Real.sqrt 31)

/-- Auxiliary radical parameter $\omega_3 = 2798420941 - 176443707\sqrt{31}$. -/
noncomputable def omega3 : ℝ :=
  2798420941 - 176443707 * Real.sqrt 31

/-- Explicit radical formula for `rhoVal`. -/
theorem rhoVal_def :
    rhoVal = 167 * (1712315512948039256 + 297671463726717927 * Real.sqrt 31) :=
  rfl

/-- Explicit radical formula for `omega1`. -/
theorem omega1_def : omega1 = 237 * (670333576 - 497644539 * Real.sqrt 31) :=
  rfl

/-- Explicit radical formula for `omega2`. -/
theorem omega2_def : omega2 = 3 * (26431711823 - 892912093 * Real.sqrt 31) :=
  rfl

/-- Explicit radical formula for `omega3`. -/
theorem omega3_def : omega3 = 2798420941 - 176443707 * Real.sqrt 31 :=
  rfl

/-- Strict positivity of the radical parameter `rhoVal`. -/
theorem rhoVal_pos : 0 < rhoVal := by
  rw [rhoVal_def]
  have hsqrt : 0 ≤ Real.sqrt 31 := Real.sqrt_nonneg 31
  nlinarith

/-- Nonnegativity of the radical parameter `rhoVal`. -/
theorem rhoVal_nonneg : 0 ≤ rhoVal :=
  rhoVal_pos.le

end Constants

section Symmetries

/-- The $3 \times 3$ rotation matrix $L$ representing a half-turn around the line $x = y$,
$z = 0$. -/
def rotLMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 0 => 1
    | 2, 2 => -1
    | _, _ => 0

/-- The $3 \times 3$ rotation matrix $K$ representing a $90^\circ$ rotation around the
$z$-axis sending $(1, 0, 0)$ to $(0, 1, 0)$. -/
def rotKMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => -1
    | 1, 0 => 1
    | 2, 2 => 1
    | _, _ => 0

/-- Explicit entry formula for `rotLMatrix`. -/
theorem rotLMatrix_def :
    rotLMatrix = Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => 1
      | 1, 0 => 1
      | 2, 2 => -1
      | _, _ => 0 :=
  rfl

/-- Explicit entry formula for `rotKMatrix`. -/
theorem rotKMatrix_def :
    rotKMatrix = Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => -1
      | 1, 0 => 1
      | 2, 2 => 1
      | _, _ => 0 :=
  rfl

@[simp, grind =]
theorem rotLMatrix_sq : rotLMatrix * rotLMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotLMatrix, Matrix.mul_apply, Fin.sum_univ_three]

@[simp, grind =]
theorem rotLMatrix_det : rotLMatrix.det = 1 := by
  rw [Matrix.det_fin_three]
  norm_num [rotLMatrix]

@[simp, grind =]
theorem rotKMatrix_pow_four : rotKMatrix ^ 4 = 1 := by
  have hsq : rotKMatrix * rotKMatrix = Matrix.diagonal ![-1, -1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotKMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two, hsq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

@[simp, grind =]
theorem rotKMatrix_det : rotKMatrix.det = 1 := by
  rw [Matrix.det_fin_three]
  norm_num [rotKMatrix]

/-- Half-turn symmetry $L$ of $\mathbb{R}^3$ around the line $x = y$, $z = 0$, bundled as a
linear isometric equivalence on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def rotL :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := !₂[x 1, x 0, -x 2]
  invFun x := !₂[x 1, x 0, -x 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [PiLp.add_apply, add_comm]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [PiLp.smul_apply]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    congr 1
    change x 1 ^ 2 + x 0 ^ 2 + (-x 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    ring

/-- Counterclockwise $90^\circ$ rotation $K$ around the $z$-axis, bundled as a linear
isometric equivalence on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def rotK :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := !₂[-x 1, x 0, x 2]
  invFun x := !₂[x 1, -x 0, x 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [PiLp.add_apply, add_comm]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [PiLp.smul_apply]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    congr 1
    change (-x 1) ^ 2 + x 0 ^ 2 + x 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    ring

@[simp, grind =]
theorem rotL_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : rotL p 0 = p 1 :=
  rfl

@[simp, grind =]
theorem rotL_apply_one (p : EuclideanSpace ℝ (Fin 3)) : rotL p 1 = p 0 :=
  rfl

@[simp, grind =]
theorem rotL_apply_two (p : EuclideanSpace ℝ (Fin 3)) : rotL p 2 = -p 2 :=
  rfl

@[simp, grind =]
theorem rotL_symm_eq : rotL.symm = rotL :=
  rfl

@[simp, grind =]
theorem rotL_rotL (p : EuclideanSpace ℝ (Fin 3)) : rotL (rotL p) = p := by
  ext i
  fin_cases i <;> simp

/-- The linear map underlying `rotL` agrees with multiplication by `rotLMatrix`. -/
theorem rotL_eq_toEuclideanLin (p : EuclideanSpace ℝ (Fin 3)) :
    rotL p = rotLMatrix.toEuclideanLin p := by
  ext i
  fin_cases i <;>
    simp [Matrix.toLpLin_apply, rotLMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The linear map underlying `rotL` has determinant $1$. -/
theorem rotL_det_one :
    (rotL.toLinearEquiv.toLinearMap).det = 1 := by
  have hlin : rotL.toLinearEquiv.toLinearMap = rotLMatrix.toEuclideanLin := by
    ext p i
    exact congrArg (fun q ↦ q i) (rotL_eq_toEuclideanLin p)
  rw [hlin, LinearMap.det_toLpLin, rotLMatrix_det]

@[simp, grind =]
theorem rotK_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : rotK p 0 = -p 1 :=
  rfl

@[simp, grind =]
theorem rotK_apply_one (p : EuclideanSpace ℝ (Fin 3)) : rotK p 1 = p 0 :=
  rfl

@[simp, grind =]
theorem rotK_apply_two (p : EuclideanSpace ℝ (Fin 3)) : rotK p 2 = p 2 :=
  rfl

@[simp, grind =]
theorem rotK_symm_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : rotK.symm p 0 = p 1 :=
  rfl

@[simp, grind =]
theorem rotK_symm_apply_one (p : EuclideanSpace ℝ (Fin 3)) : rotK.symm p 1 = -p 0 :=
  rfl

@[simp, grind =]
theorem rotK_symm_apply_two (p : EuclideanSpace ℝ (Fin 3)) : rotK.symm p 2 = p 2 :=
  rfl

@[simp, grind =]
theorem rotK_pow_four (p : EuclideanSpace ℝ (Fin 3)) :
    rotK (rotK (rotK (rotK p))) = p := by
  ext i
  fin_cases i <;> simp

/-- Dihedral commutation relation $L \circ K = K^{-1} \circ L$. -/
theorem rotL_rotK (p : EuclideanSpace ℝ (Fin 3)) :
    rotL (rotK p) = rotK.symm (rotL p) := by
  ext i
  fin_cases i <;> simp

/-- Dihedral commutation relation $L \circ K^2 = K^2 \circ L$. -/
theorem rotL_rotK_pow_two (p : EuclideanSpace ℝ (Fin 3)) :
    rotL (rotK (rotK p)) = rotK (rotK (rotL p)) := by
  ext i
  fin_cases i <;> simp

/-- Dihedral commutation relation $L \circ K^3 = K \circ L$. -/
theorem rotL_rotK_pow_three (p : EuclideanSpace ℝ (Fin 3)) :
    rotL (rotK (rotK (rotK p))) = rotK (rotL p) := by
  ext i
  fin_cases i <;> simp

/-- Inverse of the period-$4$ rotation $K$ equals $K^3$. -/
theorem rotK_symm_eq_pow_three (p : EuclideanSpace ℝ (Fin 3)) :
    rotK.symm p = rotK (rotK (rotK p)) := by
  ext i
  fin_cases i <;> simp

/-- The linear map underlying `rotK` agrees with multiplication by `rotKMatrix`. -/
theorem rotK_eq_toEuclideanLin (p : EuclideanSpace ℝ (Fin 3)) :
    rotK p = rotKMatrix.toEuclideanLin p := by
  ext i
  fin_cases i <;>
    simp [Matrix.toLpLin_apply, rotKMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The linear map underlying `rotK` has determinant $1$. -/
theorem rotK_det_one :
    (rotK.toLinearEquiv.toLinearMap).det = 1 := by
  have hlin : rotK.toLinearEquiv.toLinearMap = rotKMatrix.toEuclideanLin := by
    ext p i
    exact congrArg (fun q ↦ q i) (rotK_eq_toEuclideanLin p)
  rw [hlin, LinearMap.det_toLpLin, rotKMatrix_det]

end Symmetries

section Vertices

/-- Vertex $T_1$ of $\mathscr{M}$ and $\mathscr{P}$. -/
noncomputable def ptT1 : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 0, Real.sqrt 167 / Real.sqrt 2]

/-- Vertex $T_2$ of $\mathscr{M}$ and $\mathscr{P}$. -/
noncomputable def ptT2 : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 11 / Real.sqrt 2, 0]

/-- Vertex $T_3$ of $\mathscr{M}$ and $\mathscr{P}$. -/
noncomputable def ptT3 : EuclideanSpace ℝ (Fin 3) :=
  !₂[11 / Real.sqrt 2, 0, 0]

/-- Vertex $T_4$ of $\mathscr{M}$ and $\mathscr{P}$. -/
noncomputable def ptT4 : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 0, -(Real.sqrt 167 / Real.sqrt 2)]

/-- Vertex $C_2$ of $\mathscr{M}$ and $\mathscr{P}$. -/
noncomputable def ptC2 : EuclideanSpace ℝ (Fin 3) :=
  !₂[(11 + 3 * Real.sqrt 31) / (2 * Real.sqrt 2),
     (11 + 3 * Real.sqrt 31) / (2 * Real.sqrt 2), 0]

/-- Vertex $A_2$ of $\mathscr{M}$ and $\mathscr{P}$. -/
noncomputable def ptA2 : EuclideanSpace ℝ (Fin 3) :=
  !₂[(omega1 * Real.sqrt 2 - 2 * (200 - 33 * Real.sqrt 31) * Real.sqrt rhoVal) / 1230304047998,
     (omega2 * Real.sqrt 2 + 2 * Real.sqrt rhoVal) / 15573468962,
     (167 * omega3 * Real.sqrt 2 + 22 * Real.sqrt rhoVal) / (15573468962 * Real.sqrt 167)]

/-- Vertex $B_1$ of $\mathscr{M}$ and $\mathscr{P}$. -/
noncomputable def ptB1 : EuclideanSpace ℝ (Fin 3) :=
  !₂[(omega2 * Real.sqrt 2 - 2 * Real.sqrt rhoVal) / 15573468962,
     (omega1 * Real.sqrt 2 + 2 * (200 - 33 * Real.sqrt 31) * Real.sqrt rhoVal) / 1230304047998,
     (167 * omega3 * Real.sqrt 2 - 22 * Real.sqrt rhoVal) / (15573468962 * Real.sqrt 167)]

/-- Vertex $\overline{A}_2 = L(B_1)$ of $\mathscr{M}$ and $\mathscr{P}$. -/
noncomputable def ptA2b : EuclideanSpace ℝ (Fin 3) :=
  rotL ptB1

/-- Vertex $\overline{B}_1 = L(A_2)$ of $\mathscr{M}$ and $\mathscr{P}$. -/
noncomputable def ptB1b : EuclideanSpace ℝ (Fin 3) :=
  rotL ptA2

/-- Explicit vector formula for `ptT1`. -/
theorem ptT1_def : ptT1 = !₂[0, 0, Real.sqrt 167 / Real.sqrt 2] := rfl

/-- Explicit vector formula for `ptT2`. -/
theorem ptT2_def : ptT2 = !₂[0, 11 / Real.sqrt 2, 0] := rfl

/-- Explicit vector formula for `ptT3`. -/
theorem ptT3_def : ptT3 = !₂[11 / Real.sqrt 2, 0, 0] := rfl

/-- Explicit vector formula for `ptT4`. -/
theorem ptT4_def : ptT4 = !₂[0, 0, -(Real.sqrt 167 / Real.sqrt 2)] := rfl

/-- Explicit vector formula for `ptC2`. -/
theorem ptC2_def :
    ptC2 = !₂[(11 + 3 * Real.sqrt 31) / (2 * Real.sqrt 2),
      (11 + 3 * Real.sqrt 31) / (2 * Real.sqrt 2), 0] :=
  rfl

/-- Explicit vector formula for `ptA2`. -/
theorem ptA2_def :
    ptA2 = !₂[
      (omega1 * Real.sqrt 2 - 2 * (200 - 33 * Real.sqrt 31) * Real.sqrt rhoVal) / 1230304047998,
      (omega2 * Real.sqrt 2 + 2 * Real.sqrt rhoVal) / 15573468962,
      (167 * omega3 * Real.sqrt 2 + 22 * Real.sqrt rhoVal) / (15573468962 * Real.sqrt 167)] :=
  rfl

/-- Explicit vector formula for `ptB1`. -/
theorem ptB1_def :
    ptB1 = !₂[
      (omega2 * Real.sqrt 2 - 2 * Real.sqrt rhoVal) / 15573468962,
      (omega1 * Real.sqrt 2 + 2 * (200 - 33 * Real.sqrt 31) * Real.sqrt rhoVal) / 1230304047998,
      (167 * omega3 * Real.sqrt 2 - 22 * Real.sqrt rhoVal) / (15573468962 * Real.sqrt 167)] :=
  rfl

/-- Explicit symmetry definition of `ptA2b`. -/
theorem ptA2b_def : ptA2b = rotL ptB1 := rfl

/-- Explicit symmetry definition of `ptB1b`. -/
theorem ptB1b_def : ptB1b = rotL ptA2 := rfl

@[simp]
theorem ptT1_coords :
    ptT1 0 = 0 ∧ ptT1 1 = 0 ∧ ptT1 2 = Real.sqrt 167 / Real.sqrt 2 := by
  simp [ptT1]

@[simp]
theorem ptT2_coords :
    ptT2 0 = 0 ∧ ptT2 1 = 11 / Real.sqrt 2 ∧ ptT2 2 = 0 := by
  simp [ptT2]

@[simp]
theorem ptT3_coords :
    ptT3 0 = 11 / Real.sqrt 2 ∧ ptT3 1 = 0 ∧ ptT3 2 = 0 := by
  simp [ptT3]

@[simp]
theorem ptT4_coords :
    ptT4 0 = 0 ∧ ptT4 1 = 0 ∧ ptT4 2 = -(Real.sqrt 167 / Real.sqrt 2) := by
  simp [ptT4]

@[simp]
theorem ptC2_coords :
    ptC2 0 = (11 + 3 * Real.sqrt 31) / (2 * Real.sqrt 2) ∧
    ptC2 1 = (11 + 3 * Real.sqrt 31) / (2 * Real.sqrt 2) ∧
    ptC2 2 = 0 := by
  simp [ptC2]

/-- Explicit radical coordinate representation of $\overline{A}_2$. -/
theorem ptA2b_eq_table1 :
    ptA2b = !₂[
      (omega1 * Real.sqrt 2 + 2 * (200 - 33 * Real.sqrt 31) * Real.sqrt rhoVal) / 1230304047998,
      (omega2 * Real.sqrt 2 - 2 * Real.sqrt rhoVal) / 15573468962,
      -((167 * omega3 * Real.sqrt 2 - 22 * Real.sqrt rhoVal) / (15573468962 * Real.sqrt 167))] := by
  ext i
  fin_cases i <;> simp [ptA2b, ptB1]

/-- Explicit radical coordinate representation of $\overline{B}_1$. -/
theorem ptB1b_eq_table1 :
    ptB1b = !₂[
      (omega2 * Real.sqrt 2 + 2 * Real.sqrt rhoVal) / 15573468962,
      (omega1 * Real.sqrt 2 - 2 * (200 - 33 * Real.sqrt 31) * Real.sqrt rhoVal) / 1230304047998,
      -((167 * omega3 * Real.sqrt 2 + 22 * Real.sqrt rhoVal) / (15573468962 * Real.sqrt 167))] := by
  ext i
  fin_cases i <;> simp [ptB1b, ptA2]

@[simp, grind =] theorem rotL_ptT1 : rotL ptT1 = ptT4 := by ext i; fin_cases i <;> simp [ptT1, ptT4]
@[simp, grind =] theorem rotL_ptT4 : rotL ptT4 = ptT1 := by ext i; fin_cases i <;> simp [ptT1, ptT4]
@[simp, grind =] theorem rotL_ptT2 : rotL ptT2 = ptT3 := by ext i; fin_cases i <;> simp [ptT2, ptT3]
@[simp, grind =] theorem rotL_ptT3 : rotL ptT3 = ptT2 := by ext i; fin_cases i <;> simp [ptT2, ptT3]
@[simp, grind =] theorem rotL_ptC2 : rotL ptC2 = ptC2 := by ext i; fin_cases i <;> simp [ptC2]
@[simp, grind =] theorem rotL_ptA2 : rotL ptA2 = ptB1b := rfl
@[simp, grind =] theorem rotL_ptB1 : rotL ptB1 = ptA2b := rfl
@[simp, grind =] theorem rotL_ptA2b : rotL ptA2b = ptB1 := rotL_rotL ptB1
@[simp, grind =] theorem rotL_ptB1b : rotL ptB1b = ptA2 := rotL_rotL ptA2

@[simp, grind =] theorem rotK_ptT1 : rotK ptT1 = ptT1 := by ext i; fin_cases i <;> simp [ptT1]
@[simp, grind =] theorem rotK_ptT4 : rotK ptT4 = ptT4 := by ext i; fin_cases i <;> simp [ptT4]
@[simp, grind =] theorem rotK_ptT3 : rotK ptT3 = ptT2 := by ext i; fin_cases i <;> simp [ptT2, ptT3]

/-- Applying $K^3$ sends $T_2$ to $T_3$. -/
@[simp, grind =]
theorem rotK_pow_three_ptT2 : rotK (rotK (rotK ptT2)) = ptT3 := by
  ext i
  fin_cases i <;> simp

/-- Canonical $9$-vertex coordinate map of the modified Steffen polyhedron $\mathscr{M}$:
`0 = T₁`, `1 = T₂`, `2 = T₃`, `3 = T₄`, `4 = C₂`, `5 = A₂`, `6 = B₁`, `7 = Ā₂`, `8 = B̄₁`. -/
noncomputable def modSteffenPos : Fin 9 → EuclideanSpace ℝ (Fin 3)
  | 0 => ptT1
  | 1 => ptT2
  | 2 => ptT3
  | 3 => ptT4
  | 4 => ptC2
  | 5 => ptA2
  | 6 => ptB1
  | 7 => ptA2b
  | 8 => ptB1b

@[simp, grind =] theorem modSteffenPos_0 : modSteffenPos 0 = ptT1 := rfl
@[simp, grind =] theorem modSteffenPos_1 : modSteffenPos 1 = ptT2 := rfl
@[simp, grind =] theorem modSteffenPos_2 : modSteffenPos 2 = ptT3 := rfl
@[simp, grind =] theorem modSteffenPos_3 : modSteffenPos 3 = ptT4 := rfl
@[simp, grind =] theorem modSteffenPos_4 : modSteffenPos 4 = ptC2 := rfl
@[simp, grind =] theorem modSteffenPos_5 : modSteffenPos 5 = ptA2 := rfl
@[simp, grind =] theorem modSteffenPos_6 : modSteffenPos 6 = ptB1 := rfl
@[simp, grind =] theorem modSteffenPos_7 : modSteffenPos 7 = ptA2b := rfl
@[simp, grind =] theorem modSteffenPos_8 : modSteffenPos 8 = ptB1b := rfl

/-- Canonical $26$-vertex coordinate map of $\mathscr{P}$: `0..8` are the vertices of
$\mathscr{M}$; `9..14` are the remaining vertices of $K(\mathscr{M})$; `15..20` are those of
$K^2(\mathscr{M})$; and `21..25` are those of $K^3(\mathscr{M})$. -/
noncomputable def polyPPos (v : Fin 26) : EuclideanSpace ℝ (Fin 3) :=
  match v.val with
  | 0 => ptT1
  | 1 => ptT2
  | 2 => ptT3
  | 3 => ptT4
  | 4 => ptC2
  | 5 => ptA2
  | 6 => ptB1
  | 7 => ptA2b
  | 8 => ptB1b
  | 9 => rotK ptT2
  | 10 => rotK ptC2
  | 11 => rotK ptA2
  | 12 => rotK ptB1
  | 13 => rotK ptA2b
  | 14 => rotK ptB1b
  | 15 => rotK (rotK ptT2)
  | 16 => rotK (rotK ptC2)
  | 17 => rotK (rotK ptA2)
  | 18 => rotK (rotK ptB1)
  | 19 => rotK (rotK ptA2b)
  | 20 => rotK (rotK ptB1b)
  | 21 => rotK (rotK (rotK ptC2))
  | 22 => rotK (rotK (rotK ptA2))
  | 23 => rotK (rotK (rotK ptB1))
  | 24 => rotK (rotK (rotK ptA2b))
  | _ => rotK (rotK (rotK ptB1b))

@[simp, grind =] theorem polyPPos_0 : polyPPos 0 = ptT1 := rfl
@[simp, grind =] theorem polyPPos_1 : polyPPos 1 = ptT2 := rfl
@[simp, grind =] theorem polyPPos_2 : polyPPos 2 = ptT3 := rfl
@[simp, grind =] theorem polyPPos_3 : polyPPos 3 = ptT4 := rfl
@[simp, grind =] theorem polyPPos_4 : polyPPos 4 = ptC2 := rfl
@[simp, grind =] theorem polyPPos_5 : polyPPos 5 = ptA2 := rfl
@[simp, grind =] theorem polyPPos_6 : polyPPos 6 = ptB1 := rfl
@[simp, grind =] theorem polyPPos_7 : polyPPos 7 = ptA2b := rfl
@[simp, grind =] theorem polyPPos_8 : polyPPos 8 = ptB1b := rfl
@[simp, grind =] theorem polyPPos_9 : polyPPos 9 = rotK ptT2 := rfl
@[simp, grind =] theorem polyPPos_10 : polyPPos 10 = rotK ptC2 := rfl
@[simp, grind =] theorem polyPPos_11 : polyPPos 11 = rotK ptA2 := rfl
@[simp, grind =] theorem polyPPos_12 : polyPPos 12 = rotK ptB1 := rfl
@[simp, grind =] theorem polyPPos_13 : polyPPos 13 = rotK ptA2b := rfl
@[simp, grind =] theorem polyPPos_14 : polyPPos 14 = rotK ptB1b := rfl
@[simp, grind =] theorem polyPPos_15 : polyPPos 15 = rotK (rotK ptT2) := rfl
@[simp, grind =] theorem polyPPos_16 : polyPPos 16 = rotK (rotK ptC2) := rfl
@[simp, grind =] theorem polyPPos_17 : polyPPos 17 = rotK (rotK ptA2) := rfl
@[simp, grind =] theorem polyPPos_18 : polyPPos 18 = rotK (rotK ptB1) := rfl
@[simp, grind =] theorem polyPPos_19 : polyPPos 19 = rotK (rotK ptA2b) := rfl
@[simp, grind =] theorem polyPPos_20 : polyPPos 20 = rotK (rotK ptB1b) := rfl
@[simp, grind =] theorem polyPPos_21 : polyPPos 21 = rotK (rotK (rotK ptC2)) := rfl
@[simp, grind =] theorem polyPPos_22 : polyPPos 22 = rotK (rotK (rotK ptA2)) := rfl
@[simp, grind =] theorem polyPPos_23 : polyPPos 23 = rotK (rotK (rotK ptB1)) := rfl
@[simp, grind =] theorem polyPPos_24 : polyPPos 24 = rotK (rotK (rotK ptA2b)) := rfl
@[simp, grind =] theorem polyPPos_25 : polyPPos 25 = rotK (rotK (rotK ptB1b)) := rfl

/-- Embedding of the $9$ vertices of $\mathscr{M}$ into the $26$ vertices of $\mathscr{P}$. -/
def modSteffenToPolyP : Fin 9 → Fin 26
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | 8 => 8

/-- Embedding of the $9$ vertices of $K(\mathscr{M})$ into `Fin 26`, respecting the gluing
identifications $T'_1 = T_1$, $T'_3 = T_2$, $T'_4 = T_4$. -/
def copy1ToPolyP : Fin 9 → Fin 26
  | 0 => 0 | 1 => 9 | 2 => 1 | 3 => 3 | 4 => 10 | 5 => 11 | 6 => 12 | 7 => 13 | 8 => 14

/-- Embedding of the $9$ vertices of $K^2(\mathscr{M})$ into `Fin 26`, respecting the gluing
identifications $T''_1 = T_1$, $T''_3 = T'_2$, $T''_4 = T_4$. -/
def copy2ToPolyP : Fin 9 → Fin 26
  | 0 => 0 | 1 => 15 | 2 => 9 | 3 => 3 | 4 => 16 | 5 => 17 | 6 => 18 | 7 => 19 | 8 => 20

/-- Embedding of the $9$ vertices of $K^3(\mathscr{M})$ into `Fin 26`, respecting the gluing
identifications $T'''_1 = T_1$, $T'''_2 = T_3$, $T'''_3 = T''_2$, $T'''_4 = T_4$. -/
def copy3ToPolyP : Fin 9 → Fin 26
  | 0 => 0 | 1 => 2 | 2 => 15 | 3 => 3 | 4 => 21 | 5 => 22 | 6 => 23 | 7 => 24 | 8 => 25

/-- Vertex coordinates of the base copy $\mathscr{M}$ inside $\mathscr{P}$. -/
theorem polyPPos_modSteffen (v : Fin 9) :
    polyPPos (modSteffenToPolyP v) = modSteffenPos v := by
  fin_cases v <;> rfl

/-- Vertex coordinates of the first rotated copy $K(\mathscr{M})$ inside $\mathscr{P}$. -/
theorem polyPPos_copy1 (v : Fin 9) :
    polyPPos (copy1ToPolyP v) = rotK (modSteffenPos v) := by
  fin_cases v <;> simp [copy1ToPolyP]

/-- Vertex coordinates of the second rotated copy $K^2(\mathscr{M})$ inside $\mathscr{P}$. -/
theorem polyPPos_copy2 (v : Fin 9) :
    polyPPos (copy2ToPolyP v) = rotK (rotK (modSteffenPos v)) := by
  fin_cases v <;> simp [copy2ToPolyP]

/-- Vertex coordinates of the third rotated copy $K^3(\mathscr{M})$ inside $\mathscr{P}$. -/
theorem polyPPos_copy3 (v : Fin 9) :
    polyPPos (copy3ToPolyP v) = rotK (rotK (rotK (modSteffenPos v))) := by
  fin_cases v <;> simp [copy3ToPolyP]

private lemma rotK_eq_vec (p : EuclideanSpace ℝ (Fin 3)) :
    rotK p = !₂[-p 1, p 0, p 2] :=
  rfl

private lemma rotK_sq_eq_vec (p : EuclideanSpace ℝ (Fin 3)) :
    rotK (rotK p) = !₂[-p 0, -p 1, p 2] := by
  ext i
  fin_cases i <;> simp

private lemma rotK_cube_eq_vec (p : EuclideanSpace ℝ (Fin 3)) :
    rotK (rotK (rotK p)) = !₂[p 1, -p 0, p 2] := by
  ext i
  fin_cases i <;> simp

/-- Explicit coordinate formulas for all $26$ vertices of $\mathscr{P}$, expressed via
`modSteffenPos` and cyclic sign/coordinate swaps under $K$, $K^2$, and $K^3$. -/
theorem polyPPos_coords (v : Fin 26) :
    (∀ hv : v.val < 9, polyPPos v = modSteffenPos ⟨v.val, hv⟩) ∧
    (v = 9 → polyPPos v = !₂[-ptT2 1, ptT2 0, ptT2 2]) ∧
    (v = 10 → polyPPos v = !₂[-ptC2 1, ptC2 0, ptC2 2]) ∧
    (v = 11 → polyPPos v = !₂[-ptA2 1, ptA2 0, ptA2 2]) ∧
    (v = 12 → polyPPos v = !₂[-ptB1 1, ptB1 0, ptB1 2]) ∧
    (v = 13 → polyPPos v = !₂[-ptA2b 1, ptA2b 0, ptA2b 2]) ∧
    (v = 14 → polyPPos v = !₂[-ptB1b 1, ptB1b 0, ptB1b 2]) ∧
    (v = 15 → polyPPos v = !₂[-ptT2 0, -ptT2 1, ptT2 2]) ∧
    (v = 16 → polyPPos v = !₂[-ptC2 0, -ptC2 1, ptC2 2]) ∧
    (v = 17 → polyPPos v = !₂[-ptA2 0, -ptA2 1, ptA2 2]) ∧
    (v = 18 → polyPPos v = !₂[-ptB1 0, -ptB1 1, ptB1 2]) ∧
    (v = 19 → polyPPos v = !₂[-ptA2b 0, -ptA2b 1, ptA2b 2]) ∧
    (v = 20 → polyPPos v = !₂[-ptB1b 0, -ptB1b 1, ptB1b 2]) ∧
    (v = 21 → polyPPos v = !₂[ptC2 1, -ptC2 0, ptC2 2]) ∧
    (v = 22 → polyPPos v = !₂[ptA2 1, -ptA2 0, ptA2 2]) ∧
    (v = 23 → polyPPos v = !₂[ptB1 1, -ptB1 0, ptB1 2]) ∧
    (v = 24 → polyPPos v = !₂[ptA2b 1, -ptA2b 0, ptA2b 2]) ∧
    (v = 25 → polyPPos v = !₂[ptB1b 1, -ptB1b 0, ptB1b 2]) :=
  ⟨by rcases v with ⟨n, _⟩; intro hv; interval_cases n <;> rfl,
   fun h ↦ h ▸ rotK_eq_vec ptT2,
   fun h ↦ h ▸ rotK_eq_vec ptC2,
   fun h ↦ h ▸ rotK_eq_vec ptA2,
   fun h ↦ h ▸ rotK_eq_vec ptB1,
   fun h ↦ h ▸ rotK_eq_vec ptA2b,
   fun h ↦ h ▸ rotK_eq_vec ptB1b,
   fun h ↦ h ▸ rotK_sq_eq_vec ptT2,
   fun h ↦ h ▸ rotK_sq_eq_vec ptC2,
   fun h ↦ h ▸ rotK_sq_eq_vec ptA2,
   fun h ↦ h ▸ rotK_sq_eq_vec ptB1,
   fun h ↦ h ▸ rotK_sq_eq_vec ptA2b,
   fun h ↦ h ▸ rotK_sq_eq_vec ptB1b,
   fun h ↦ h ▸ rotK_cube_eq_vec ptC2,
   fun h ↦ h ▸ rotK_cube_eq_vec ptA2,
   fun h ↦ h ▸ rotK_cube_eq_vec ptB1,
   fun h ↦ h ▸ rotK_cube_eq_vec ptA2b,
   fun h ↦ h ▸ rotK_cube_eq_vec ptB1b⟩

end Vertices

section EdgeLengths

private theorem dist_sq_eq_three (p q : EuclideanSpace ℝ (Fin 3)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs, add_assoc]

private theorem dist_eq_of_sq_eq {p q : EuclideanSpace ℝ (Fin 3)} {d : ℝ} (hd : 0 ≤ d)
    (hsq : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 = d ^ 2) :
    dist p q = d := by
  have h1 : dist p q ^ 2 = d ^ 2 := by
    rw [dist_sq_eq_three, hsq]
  exact (sq_eq_sq₀ dist_nonneg hd).mp h1

private lemma sqrt_rhoVal_sq : Real.sqrt rhoVal ^ 2 = rhoVal :=
  Real.sq_sqrt rhoVal_nonneg

private lemma sqrt_2_sq : Real.sqrt 2 ^ 2 = 2 := by norm_num
private lemma sqrt_31_sq : Real.sqrt 31 ^ 2 = 31 := by norm_num
private lemma sqrt_167_sq : Real.sqrt 167 ^ 2 = 167 := by norm_num

/-- Exact edge length $|T_1T_2| = 12$. -/
theorem dist_ptT1_ptT2 : dist ptT1 ptT2 = 12 := by
  apply dist_eq_of_sq_eq (by norm_num)
  simp only [ptT1, ptT2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  linear_combination sqrt_167_sq + (-12 ^ 2) * sqrt_2_sq

/-- Exact edge length $|T_1T_3| = 12$. -/
theorem dist_ptT1_ptT3 : dist ptT1 ptT3 = 12 := by
  rw [← rotK.dist_map ptT1 ptT3, rotK_ptT1, rotK_ptT3]
  exact dist_ptT1_ptT2

/-- Exact edge length $|T_2T_4| = 12$. -/
theorem dist_ptT2_ptT4 : dist ptT2 ptT4 = 12 := by
  rw [← rotL.dist_map ptT2 ptT4, rotL_ptT2, rotL_ptT4, dist_comm]
  exact dist_ptT1_ptT3

/-- Exact edge length $|T_3T_4| = 12$. -/
theorem dist_ptT3_ptT4 : dist ptT3 ptT4 = 12 := by
  rw [← rotL.dist_map ptT3 ptT4, rotL_ptT3, rotL_ptT4, dist_comm]
  exact dist_ptT1_ptT2

/-- Exact modified edge length $|T_1T_4| = \sqrt{334}$. -/
theorem dist_ptT1_ptT4 : dist ptT1 ptT4 = Real.sqrt 334 := by
  apply dist_eq_of_sq_eq (Real.sqrt_nonneg 334)
  simp only [ptT1, ptT4, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [sqrt_167_sq, sqrt_2_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 334)]
  ring

/-- Exact edge length $|T_2T_3| = 11$. -/
theorem dist_ptT2_ptT3 : dist ptT2 ptT3 = 11 := by
  apply dist_eq_of_sq_eq (by norm_num)
  simp only [ptT2, ptT3, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [sqrt_2_sq]
  ring

/-- Exact edge length $|C_2T_2| = 10$. -/
theorem dist_ptC2_ptT2 : dist ptC2 ptT2 = 10 := by
  apply dist_eq_of_sq_eq (by norm_num)
  simp only [ptC2, ptT2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  linear_combination 18 * sqrt_31_sq + (-400) * sqrt_2_sq

/-- Exact edge length $|C_2T_3| = 10$. -/
theorem dist_ptC2_ptT3 : dist ptC2 ptT3 = 10 := by
  rw [← rotL.dist_map ptC2 ptT3, rotL_ptC2, rotL_ptT3]
  exact dist_ptC2_ptT2

/-- Orthogonality of $T_2$ and $T_3$, witnessing the $90^\circ$ dihedral angle of $\mathscr{M}$
along the edge $T_1T_4$. -/
theorem inner_ptT2_ptT3 : ⟪ptT2, ptT3⟫_ℝ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, ptT2, ptT3]

/-- Exact cosine $45/287$ of the internal dihedral angle at the edge $T_1T_4$ of length $17$
in the unmodified Steffen polyhedron $\mathscr{S}$. -/
theorem cos_steffen_dihedral_angle :
    ((12 ^ 2 - (17 / 2 : ℝ) ^ 2) + (12 ^ 2 - (17 / 2 : ℝ) ^ 2) - 11 ^ 2) /
      (2 * Real.sqrt (12 ^ 2 - (17 / 2 : ℝ) ^ 2) *
        Real.sqrt (12 ^ 2 - (17 / 2 : ℝ) ^ 2)) = 45 / 287 := by
  have hpos : (0 : ℝ) ≤ 12 ^ 2 - (17 / 2 : ℝ) ^ 2 := by norm_num
  rw [mul_assoc, Real.mul_self_sqrt hpos]
  norm_num

private lemma dist_eq_of_q31_scaled {p q : EuclideanSpace ℝ (Fin 3)} {d : ℝ} (hd : 0 ≤ d)
    (ux0 ux1 vx0 vx1 uy0 uy1 vy0 vy1 uz0 uz1 vz0 vz1 : ℝ)
    (hx : (2 * 1230304047998 : ℝ) * (p 0 - q 0) =
      (ux0 + ux1 * Real.sqrt 31) * Real.sqrt 2 + (vx0 + vx1 * Real.sqrt 31) * Real.sqrt rhoVal)
    (hy : (2 * 1230304047998 : ℝ) * (p 1 - q 1) =
      (uy0 + uy1 * Real.sqrt 31) * Real.sqrt 2 + (vy0 + vy1 * Real.sqrt 31) * Real.sqrt rhoVal)
    (hz : (2 * 1230304047998 : ℝ) * Real.sqrt 167 * (p 2 - q 2) =
      (uz0 + uz1 * Real.sqrt 31) * Real.sqrt 2 + (vz0 + vz1 * Real.sqrt 31) * Real.sqrt rhoVal)
    (hc0 : 167 * (2 * (ux0 ^ 2 + 31 * ux1 ^ 2) +
        (167 * 1712315512948039256 * (vx0 ^ 2 + 31 * vx1 ^ 2) +
          31 * (167 * 297671463726717927) * (2 * vx0 * vx1)) +
        2 * (uy0 ^ 2 + 31 * uy1 ^ 2) +
        (167 * 1712315512948039256 * (vy0 ^ 2 + 31 * vy1 ^ 2) +
          31 * (167 * 297671463726717927) * (2 * vy0 * vy1))) +
        (2 * (uz0 ^ 2 + 31 * uz1 ^ 2) +
          (167 * 1712315512948039256 * (vz0 ^ 2 + 31 * vz1 ^ 2) +
            31 * (167 * 297671463726717927) * (2 * vz0 * vz1))) =
      167 * d ^ 2 * (2 * 1230304047998) ^ 2)
    (hc1 : 167 * (2 * (2 * ux0 * ux1) +
        (167 * 1712315512948039256 * (2 * vx0 * vx1) +
          167 * 297671463726717927 * (vx0 ^ 2 + 31 * vx1 ^ 2)) +
        2 * (2 * uy0 * uy1) +
        (167 * 1712315512948039256 * (2 * vy0 * vy1) +
          167 * 297671463726717927 * (vy0 ^ 2 + 31 * vy1 ^ 2))) +
        (2 * (2 * uz0 * uz1) +
          (167 * 1712315512948039256 * (2 * vz0 * vz1) +
            167 * 297671463726717927 * (vz0 ^ 2 + 31 * vz1 ^ 2))) = 0)
    (he0 : 167 * ((ux0 * vx0 + 31 * ux1 * vx1) + (uy0 * vy0 + 31 * uy1 * vy1)) +
        (uz0 * vz0 + 31 * uz1 * vz1) = 0)
    (he1 : 167 * ((ux0 * vx1 + ux1 * vx0) + (uy0 * vy1 + uy1 * vy0)) +
        (uz0 * vz1 + uz1 * vz0) = 0) :
    dist p q = d := by
  apply dist_eq_of_sq_eq hd
  set s2 : ℝ := Real.sqrt 2
  set s31 : ℝ := Real.sqrt 31
  set s167 : ℝ := Real.sqrt 167
  set r : ℝ := Real.sqrt rhoVal
  set S : ℝ := 2 * 1230304047998
  have hS : S ≠ 0 := by norm_num [S]
  have hmul : (167 : ℝ) * S ^ 2 * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2) =
      167 * d ^ 2 * S ^ 2 := by
    have hpow : 167 * (S * (p 0 - q 0)) ^ 2 + 167 * (S * (p 1 - q 1)) ^ 2 +
        (S * s167 * (p 2 - q 2)) ^ 2 =
        167 * S ^ 2 * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2) := by
      have h167sq : s167 ^ 2 = 167 := sqrt_167_sq
      calc
        167 * (S * (p 0 - q 0)) ^ 2 + 167 * (S * (p 1 - q 1)) ^ 2 +
            (S * s167 * (p 2 - q 2)) ^ 2
            = 167 * S ^ 2 * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) +
              S ^ 2 * s167 ^ 2 * (p 2 - q 2) ^ 2 := by ring
        _ = 167 * S ^ 2 * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2) := by
            rw [h167sq]; ring
    rw [← hpow, hx, hy, hz]
    have hsq (u0 u1 v0 v1 : ℝ) :
        ((u0 + u1 * s31) * s2 + (v0 + v1 * s31) * r) ^ 2 =
          (2 * (u0 ^ 2 + 31 * u1 ^ 2) +
            (167 * 1712315512948039256 * (v0 ^ 2 + 31 * v1 ^ 2) +
              31 * (167 * 297671463726717927) * (2 * v0 * v1))) +
          (2 * (2 * u0 * u1) +
            (167 * 1712315512948039256 * (2 * v0 * v1) +
              167 * 297671463726717927 * (v0 ^ 2 + 31 * v1 ^ 2))) * s31 +
          2 * ((u0 * v0 + 31 * u1 * v1) + (u0 * v1 + u1 * v0) * s31) * s2 * r := by
      have hs2 : s2 ^ 2 = 2 := sqrt_2_sq
      have hs31 : s31 ^ 2 = 31 := sqrt_31_sq
      have hrho : r ^ 2 = 167 * (1712315512948039256 + 297671463726717927 * s31) :=
        sqrt_rhoVal_sq
      have hlin31 (a0 a1 b0 b1 : ℝ) :
          (a0 + a1 * s31) * (b0 + b1 * s31) =
            (a0 * b0 + 31 * a1 * b1) + (a0 * b1 + a1 * b0) * s31 := by
        calc
          (a0 + a1 * s31) * (b0 + b1 * s31)
              = a0 * b0 + a1 * b1 * s31 ^ 2 + (a0 * b1 + a1 * b0) * s31 := by ring
          _ = (a0 * b0 + 31 * a1 * b1) + (a0 * b1 + a1 * b0) * s31 := by rw [hs31]; ring
      calc
        ((u0 + u1 * s31) * s2 + (v0 + v1 * s31) * r) ^ 2
            = (u0 + u1 * s31) ^ 2 * s2 ^ 2 + (v0 + v1 * s31) ^ 2 * r ^ 2 +
              2 * ((u0 + u1 * s31) * (v0 + v1 * s31)) * s2 * r := by ring
        _ = ((u0 + u1 * s31) * (u0 + u1 * s31)) * 2 +
              ((v0 + v1 * s31) * (v0 + v1 * s31)) *
                (167 * 1712315512948039256 + 167 * 297671463726717927 * s31) +
              2 * ((u0 + u1 * s31) * (v0 + v1 * s31)) * s2 * r := by
            rw [hs2, hrho, pow_two, pow_two]; ring
        _ = ((u0 * u0 + 31 * u1 * u1) + (u0 * u1 + u1 * u0) * s31) * 2 +
              ((v0 * v0 + 31 * v1 * v1) + (v0 * v1 + v1 * v0) * s31) *
                (167 * 1712315512948039256 + 167 * 297671463726717927 * s31) +
              2 * ((u0 * v0 + 31 * u1 * v1) + (u0 * v1 + u1 * v0) * s31) * s2 * r := by
            rw [hlin31 u0 u1 u0 u1, hlin31 v0 v1 v0 v1, hlin31 u0 u1 v0 v1]
        _ = (2 * (u0 ^ 2 + 31 * u1 ^ 2) +
              167 * 1712315512948039256 * (v0 ^ 2 + 31 * v1 ^ 2)) +
              (2 * (2 * u0 * u1) + 167 * 1712315512948039256 * (2 * v0 * v1) +
                167 * 297671463726717927 * (v0 ^ 2 + 31 * v1 ^ 2)) * s31 +
              167 * 297671463726717927 * (2 * v0 * v1) * s31 ^ 2 +
              2 * ((u0 * v0 + 31 * u1 * v1) + (u0 * v1 + u1 * v0) * s31) * s2 * r := by ring
        _ = _ := by rw [hs31]; ring
    rw [hsq ux0 ux1 vx0 vx1, hsq uy0 uy1 vy0 vy1, hsq uz0 uz1 vz0 vz1]
    linear_combination hc0 + hc1 * s31 + 2 * (he0 + he1 * s31) * s2 * r
  have h167S : (167 : ℝ) * S ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hS)
  exact mul_left_cancel₀ h167S (by linear_combination hmul)

private lemma ptA2_scaled_0 :
    (2 * 1230304047998 : ℝ) * ptA2 0 =
      (317738115024 + (-235883511486) * Real.sqrt 31) * Real.sqrt 2 +
        (-800 + 132 * Real.sqrt 31) * Real.sqrt rhoVal := by
  simp only [ptA2, PiLp.toLp_apply, Matrix.cons_val_zero, omega1]
  ring

private lemma ptA2_scaled_1 :
    (2 * 1230304047998 : ℝ) * ptA2 1 =
      (12528631404102 + (-423240332082) * Real.sqrt 31) * Real.sqrt 2 +
        (316 + 0 * Real.sqrt 31) * Real.sqrt rhoVal := by
  simp only [ptA2, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, omega2]
  rw [show (1230304047998 : ℝ) = 79 * 15573468962 by norm_num]
  ring

private lemma ptA2_scaled_2 :
    (2 * 1230304047998 : ℝ) * Real.sqrt 167 * ptA2 2 =
      (73839134949226 + (-4655643652902) * Real.sqrt 31) * Real.sqrt 2 +
        (3476 + 0 * Real.sqrt 31) * Real.sqrt rhoVal := by
  simp only [ptA2, PiLp.toLp_apply, Matrix.cons_val, omega3]
  have hs167 : Real.sqrt 167 ≠ 0 := by positivity
  rw [show (1230304047998 : ℝ) = 79 * 15573468962 by norm_num]
  field_simp
  ring

private lemma ptB1_scaled_0 :
    (2 * 1230304047998 : ℝ) * ptB1 0 =
      (12528631404102 + (-423240332082) * Real.sqrt 31) * Real.sqrt 2 +
        (-316 + 0 * Real.sqrt 31) * Real.sqrt rhoVal := by
  simp only [ptB1, PiLp.toLp_apply, Matrix.cons_val_zero, omega2]
  rw [show (1230304047998 : ℝ) = 79 * 15573468962 by norm_num]
  ring

private lemma ptB1_scaled_1 :
    (2 * 1230304047998 : ℝ) * ptB1 1 =
      (317738115024 + (-235883511486) * Real.sqrt 31) * Real.sqrt 2 +
        (800 + (-132) * Real.sqrt 31) * Real.sqrt rhoVal := by
  simp only [ptB1, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, omega1]
  ring

private lemma ptB1_scaled_2 :
    (2 * 1230304047998 : ℝ) * Real.sqrt 167 * ptB1 2 =
      (73839134949226 + (-4655643652902) * Real.sqrt 31) * Real.sqrt 2 +
        (-3476 + 0 * Real.sqrt 31) * Real.sqrt rhoVal := by
  simp only [ptB1, PiLp.toLp_apply, Matrix.cons_val, omega3]
  have hs167 : Real.sqrt 167 ≠ 0 := by positivity
  rw [show (1230304047998 : ℝ) = 79 * 15573468962 by norm_num]
  field_simp
  ring

private lemma ptT1_scaled_2 :
    (2 * 1230304047998 : ℝ) * Real.sqrt 167 * ptT1 2 =
      205460776015666 * Real.sqrt 2 := by
  simp only [ptT1, PiLp.toLp_apply, Matrix.cons_val]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [sqrt_167_sq, sqrt_2_sq]
  ring

private lemma ptT2_scaled_1 :
    (2 * 1230304047998 : ℝ) * ptT2 1 = 13533344527978 * Real.sqrt 2 := by
  simp only [ptT2, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [sqrt_2_sq]
  ring

private lemma ptT3_scaled_0 :
    (2 * 1230304047998 : ℝ) * ptT3 0 = 13533344527978 * Real.sqrt 2 := by
  simp only [ptT3, PiLp.toLp_apply, Matrix.cons_val_zero]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [sqrt_2_sq]
  ring

private lemma ptC2_scaled_0 :
    (2 * 1230304047998 : ℝ) * ptC2 0 =
      (6766672263989 + 1845456071997 * Real.sqrt 31) * Real.sqrt 2 := by
  simp only [ptC2, PiLp.toLp_apply, Matrix.cons_val_zero]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [sqrt_2_sq]
  ring

private lemma ptC2_scaled_1 :
    (2 * 1230304047998 : ℝ) * ptC2 1 =
      (6766672263989 + 1845456071997 * Real.sqrt 31) * Real.sqrt 2 := by
  simp only [ptC2, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [sqrt_2_sq]
  ring

/-- Exact edge length $|A_2T_1| = 10$. -/
theorem dist_ptA2_ptT1 : dist ptA2 ptT1 = 10 := by
  refine dist_eq_of_q31_scaled (by norm_num)
    317738115024 (-235883511486) (-800) 132
    12528631404102 (-423240332082) 316 0
    (-131621641066440) (-4655643652902) 3476 0
    ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [mul_sub, ptA2_scaled_0]; simp [ptT1]
  · rw [mul_sub, ptA2_scaled_1]; simp [ptT1]
  · rw [mul_sub, ptA2_scaled_2, ptT1_scaled_2]; ring

/-- Exact edge length $|A_2T_2| = 5$. -/
theorem dist_ptA2_ptT2 : dist ptA2 ptT2 = 5 := by
  refine dist_eq_of_q31_scaled (by norm_num)
    317738115024 (-235883511486) (-800) 132
    (-1004713123876) (-423240332082) 316 0
    73839134949226 (-4655643652902) 3476 0
    ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [mul_sub, ptA2_scaled_0]; simp [ptT2]
  · rw [mul_sub, ptA2_scaled_1, ptT2_scaled_1]; ring
  · rw [mul_sub, ptA2_scaled_2]; simp [ptT2]

/-- Exact edge length $|A_2C_2| = 12$. -/
theorem dist_ptA2_ptC2 : dist ptA2 ptC2 = 12 := by
  refine dist_eq_of_q31_scaled (by norm_num)
    (-6448934148965) (-2081339583483) (-800) 132
    5761959140113 (-2268696404079) 316 0
    73839134949226 (-4655643652902) 3476 0
    ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [mul_sub, ptA2_scaled_0, ptC2_scaled_0]; ring
  · rw [mul_sub, ptA2_scaled_1, ptC2_scaled_1]; ring
  · rw [mul_sub, ptA2_scaled_2]; simp [ptC2]

/-- Exact edge length $|B_1T_1| = 10$. -/
theorem dist_ptB1_ptT1 : dist ptB1 ptT1 = 10 := by
  refine dist_eq_of_q31_scaled (by norm_num)
    12528631404102 (-423240332082) (-316) 0
    317738115024 (-235883511486) 800 (-132)
    (-131621641066440) (-4655643652902) (-3476) 0
    ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [mul_sub, ptB1_scaled_0]; simp [ptT1]
  · rw [mul_sub, ptB1_scaled_1]; simp [ptT1]
  · rw [mul_sub, ptB1_scaled_2, ptT1_scaled_2]; ring

/-- Exact edge length $|B_1T_3| = 5$. -/
theorem dist_ptB1_ptT3 : dist ptB1 ptT3 = 5 := by
  refine dist_eq_of_q31_scaled (by norm_num)
    (-1004713123876) (-423240332082) (-316) 0
    317738115024 (-235883511486) 800 (-132)
    73839134949226 (-4655643652902) (-3476) 0
    ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [mul_sub, ptB1_scaled_0, ptT3_scaled_0]; ring
  · rw [mul_sub, ptB1_scaled_1]; simp [ptT3]
  · rw [mul_sub, ptB1_scaled_2]; simp [ptT3]

/-- Exact edge length $|B_1C_2| = 12$. -/
theorem dist_ptB1_ptC2 : dist ptB1 ptC2 = 12 := by
  refine dist_eq_of_q31_scaled (by norm_num)
    5761959140113 (-2268696404079) (-316) 0
    (-6448934148965) (-2081339583483) 800 (-132)
    73839134949226 (-4655643652902) (-3476) 0
    ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [mul_sub, ptB1_scaled_0, ptC2_scaled_0]; ring
  · rw [mul_sub, ptB1_scaled_1, ptC2_scaled_1]; ring
  · rw [mul_sub, ptB1_scaled_2]; simp [ptC2]

/-- Exact edge length $|A_2B_1| = 11$, confirming consistency of the opposite-side root choices
for $A_2$ and $B_1$. -/
theorem dist_ptA2_ptB1 : dist ptA2 ptB1 = 11 := by
  refine dist_eq_of_q31_scaled (by norm_num)
    (-12210893289078) 187356820596 (-484) 132
    12210893289078 (-187356820596) (-484) 132
    0 0 6952 0
    ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [mul_sub, ptA2_scaled_0, ptB1_scaled_0]; ring
  · rw [mul_sub, ptA2_scaled_1, ptB1_scaled_1]; ring
  · rw [mul_sub, ptA2_scaled_2, ptB1_scaled_2]; ring

/-- Exact edge length $|\overline{A}_2T_4| = 10$. -/
theorem dist_ptA2b_ptT4 : dist ptA2b ptT4 = 10 := by
  rw [← rotL.dist_map ptA2b ptT4, rotL_ptA2b, rotL_ptT4]
  exact dist_ptB1_ptT1

/-- Exact edge length $|\overline{A}_2T_2| = 5$. -/
theorem dist_ptA2b_ptT2 : dist ptA2b ptT2 = 5 := by
  rw [← rotL.dist_map ptA2b ptT2, rotL_ptA2b, rotL_ptT2]
  exact dist_ptB1_ptT3

/-- Exact edge length $|\overline{A}_2C_2| = 12$. -/
theorem dist_ptA2b_ptC2 : dist ptA2b ptC2 = 12 := by
  rw [← rotL.dist_map ptA2b ptC2, rotL_ptA2b, rotL_ptC2]
  exact dist_ptB1_ptC2

/-- Exact edge length $|\overline{B}_1T_4| = 10$. -/
theorem dist_ptB1b_ptT4 : dist ptB1b ptT4 = 10 := by
  rw [← rotL.dist_map ptB1b ptT4, rotL_ptB1b, rotL_ptT4]
  exact dist_ptA2_ptT1

/-- Exact edge length $|\overline{B}_1T_3| = 5$. -/
theorem dist_ptB1b_ptT3 : dist ptB1b ptT3 = 5 := by
  rw [← rotL.dist_map ptB1b ptT3, rotL_ptB1b, rotL_ptT3]
  exact dist_ptA2_ptT2

/-- Exact edge length $|\overline{B}_1C_2| = 12$. -/
theorem dist_ptB1b_ptC2 : dist ptB1b ptC2 = 12 := by
  rw [← rotL.dist_map ptB1b ptC2, rotL_ptB1b, rotL_ptC2]
  exact dist_ptA2_ptC2

/-- Exact edge length $|\overline{A}_2\overline{B}_1| = 11$. -/
theorem dist_ptA2b_ptB1b : dist ptA2b ptB1b = 11 := by
  rw [← rotL.dist_map ptA2b ptB1b, rotL_ptA2b, rotL_ptB1b, dist_comm]
  exact dist_ptA2_ptB1

end EdgeLengths

section IntervalBounds

/-- Certified rational enclosure for $\sqrt{2}$. -/
theorem sqrt_two_bounds :
    (1414213 : ℝ) / 1000000 < Real.sqrt 2 ∧ Real.sqrt 2 < (1414214 : ℝ) / 1000000 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Certified rational enclosure for $\sqrt{31}$. -/
theorem sqrt_31_bounds :
    (5567764 : ℝ) / 1000000 < Real.sqrt 31 ∧ Real.sqrt 31 < (5567765 : ℝ) / 1000000 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Certified rational enclosure for $\sqrt{167}$. -/
theorem sqrt_167_bounds :
    (12922847 : ℝ) / 1000000 < Real.sqrt 167 ∧ Real.sqrt 167 < (12922848 : ℝ) / 1000000 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Certified integer enclosure for $\sqrt{\rho}$. -/
theorem sqrt_rhoVal_bounds :
    (23722068952 : ℝ) < Real.sqrt rhoVal ∧ Real.sqrt rhoVal < (23722070001 : ℝ) := by
  obtain ⟨hlo31, hhi31⟩ := sqrt_31_bounds
  exact ⟨Real.lt_sqrt_of_sq_lt (by rw [rhoVal_def]; linarith),
    (Real.sqrt_lt' (by norm_num)).mpr (by rw [rhoVal_def]; linarith)⟩

/-- Lower integer endpoints of scale-$1000$ interval enclosures for the $9$ vertices of
$\mathscr{M}$. -/
def modSteffenBoxLo (v : Fin 9) (i : Fin 3) : ℤ :=
  match v.val, i.val with
  | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 4, 2 => 0
  | 0, _ => 9137
  | 1, _ | 2, _ => 7778
  | 3, _ => -9138
  | 4, _ => 9794
  | 5, 0 | 8, 1 => -1200
  | 5, 1 | 8, 0 => 8892
  | 5, _ => 4724
  | 6, 0 | 7, 1 => 2799
  | 6, 1 | 7, 0 => 54
  | 6, _ => -463
  | 7, _ => 462
  | _, _ => -4725

/-- Upper integer endpoints of scale-$1000$ interval enclosures for the $9$ vertices of
$\mathscr{M}$. -/
def modSteffenBoxHi (v : Fin 9) (i : Fin 3) : ℤ :=
  match v.val, i.val with
  | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 4, 2 => 0
  | 0, _ => 9138
  | 1, _ | 2, _ => 7779
  | 3, _ => -9137
  | 4, _ => 9795
  | 5, 0 | 8, 1 => -1199
  | 5, 1 | 8, 0 => 8893
  | 5, _ => 4725
  | 6, 0 | 7, 1 => 2800
  | 6, 1 | 7, 0 => 55
  | 6, _ => -462
  | 7, _ => 463
  | _, _ => -4724

private lemma mem_box_div {a b num den : ℝ} (hden : 0 < den)
    (h : a * den ≤ 1000 * num ∧ 1000 * num ≤ b * den) :
    a ≤ 1000 * (num / den) ∧ 1000 * (num / den) ≤ b := by
  rw [mul_div_assoc', le_div_iff₀ hden, div_le_iff₀ hden]
  exact h

private lemma ptT1_mem_box : (9137 : ℝ) ≤ 1000 * ptT1 2 ∧ 1000 * ptT1 2 ≤ 9138 := by
  obtain ⟨hs2lo, hs2hi⟩ := sqrt_two_bounds
  obtain ⟨hs167lo, hs167hi⟩ := sqrt_167_bounds
  exact mem_box_div (by positivity) ⟨by linarith, by linarith⟩

private lemma ptT2_mem_box : (7778 : ℝ) ≤ 1000 * ptT2 1 ∧ 1000 * ptT2 1 ≤ 7779 := by
  obtain ⟨hs2lo, hs2hi⟩ := sqrt_two_bounds
  exact mem_box_div (by positivity) ⟨by linarith, by linarith⟩

private lemma ptC2_mem_box : (9794 : ℝ) ≤ 1000 * ptC2 0 ∧ 1000 * ptC2 0 ≤ 9795 := by
  obtain ⟨hs2lo, hs2hi⟩ := sqrt_two_bounds
  obtain ⟨hs31lo, hs31hi⟩ := sqrt_31_bounds
  exact mem_box_div (by positivity) ⟨by linarith, by linarith⟩

private lemma ptA2_0_mem_box : (-1200 : ℝ) ≤ 1000 * ptA2 0 ∧ 1000 * ptA2 0 ≤ -1199 := by
  obtain ⟨hs2lo, hs2hi⟩ := sqrt_two_bounds
  obtain ⟨hs31lo, hs31hi⟩ := sqrt_31_bounds
  obtain ⟨hrlo, hrhi⟩ := sqrt_rhoVal_bounds
  refine mem_box_div (by norm_num) ?_
  rw [omega1_def]; exact ⟨by nlinarith, by nlinarith⟩

private lemma ptA2_1_mem_box : (8892 : ℝ) ≤ 1000 * ptA2 1 ∧ 1000 * ptA2 1 ≤ 8893 := by
  obtain ⟨hs2lo, hs2hi⟩ := sqrt_two_bounds
  obtain ⟨hs31lo, hs31hi⟩ := sqrt_31_bounds
  obtain ⟨hrlo, hrhi⟩ := sqrt_rhoVal_bounds
  refine mem_box_div (by norm_num) ?_
  rw [omega2_def]; exact ⟨by nlinarith, by nlinarith⟩

private lemma ptA2_2_mem_box : (4724 : ℝ) ≤ 1000 * ptA2 2 ∧ 1000 * ptA2 2 ≤ 4725 := by
  obtain ⟨hs2lo, hs2hi⟩ := sqrt_two_bounds
  obtain ⟨hs31lo, hs31hi⟩ := sqrt_31_bounds
  obtain ⟨hs167lo, hs167hi⟩ := sqrt_167_bounds
  obtain ⟨hrlo, hrhi⟩ := sqrt_rhoVal_bounds
  refine mem_box_div (by positivity) ?_
  rw [omega3_def]; exact ⟨by nlinarith, by nlinarith⟩

private lemma ptB1_0_mem_box : (2799 : ℝ) ≤ 1000 * ptB1 0 ∧ 1000 * ptB1 0 ≤ 2800 := by
  obtain ⟨hs2lo, hs2hi⟩ := sqrt_two_bounds
  obtain ⟨hs31lo, hs31hi⟩ := sqrt_31_bounds
  obtain ⟨hrlo, hrhi⟩ := sqrt_rhoVal_bounds
  refine mem_box_div (by norm_num) ?_
  rw [omega2_def]; exact ⟨by nlinarith, by nlinarith⟩

private lemma ptB1_1_mem_box : (54 : ℝ) ≤ 1000 * ptB1 1 ∧ 1000 * ptB1 1 ≤ 55 := by
  obtain ⟨hs2lo, hs2hi⟩ := sqrt_two_bounds
  obtain ⟨hs31lo, hs31hi⟩ := sqrt_31_bounds
  obtain ⟨hrlo, hrhi⟩ := sqrt_rhoVal_bounds
  refine mem_box_div (by norm_num) ?_
  rw [omega1_def]; exact ⟨by nlinarith, by nlinarith⟩

private lemma ptB1_2_mem_box : (-463 : ℝ) ≤ 1000 * ptB1 2 ∧ 1000 * ptB1 2 ≤ -462 := by
  obtain ⟨hs2lo, hs2hi⟩ := sqrt_two_bounds
  obtain ⟨hs31lo, hs31hi⟩ := sqrt_31_bounds
  obtain ⟨hs167lo, hs167hi⟩ := sqrt_167_bounds
  obtain ⟨hrlo, hrhi⟩ := sqrt_rhoVal_bounds
  refine mem_box_div (by positivity) ?_
  rw [omega3_def]; exact ⟨by nlinarith, by nlinarith⟩

/-- Certified integer interval enclosure for all $9$ vertices of $\mathscr{M}$ at scale $1000$. -/
theorem modSteffenPos_mem_box (v : Fin 9) (i : Fin 3) :
    (modSteffenBoxLo v i : ℝ) ≤ 1000 * modSteffenPos v i ∧
      1000 * modSteffenPos v i ≤ (modSteffenBoxHi v i : ℝ) := by
  fin_cases v <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      modSteffenBoxLo, modSteffenBoxHi, modSteffenPos_0, modSteffenPos_1, modSteffenPos_2,
      modSteffenPos_3, modSteffenPos_4, modSteffenPos_5, modSteffenPos_6, modSteffenPos_7,
      modSteffenPos_8, ptA2b_def, ptB1b_def, rotL_apply_zero, rotL_apply_one, rotL_apply_two,
      Int.reduceNeg, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
  · simp [ptT1]
  · simp [ptT1]
  · exact ptT1_mem_box
  · simp [ptT2]
  · exact ptT2_mem_box
  · simp [ptT2]
  · exact ptT2_mem_box
  · simp [ptT3]
  · simp [ptT3]
  · simp [ptT4]
  · simp [ptT4]
  · have h := ptT1_mem_box
    simp only [ptT1, ptT4, PiLp.toLp_apply, Matrix.cons_val] at h ⊢
    exact ⟨by linarith, by linarith⟩
  · exact ptC2_mem_box
  · exact ptC2_mem_box
  · simp [ptC2]
  · exact ptA2_0_mem_box
  · exact ptA2_1_mem_box
  · exact ptA2_2_mem_box
  · exact ptB1_0_mem_box
  · exact ptB1_1_mem_box
  · exact ptB1_2_mem_box
  · exact ptB1_1_mem_box
  · exact ptB1_0_mem_box
  · have h := ptB1_2_mem_box; exact ⟨by linarith, by linarith⟩
  · exact ptA2_1_mem_box
  · exact ptA2_0_mem_box
  · have h := ptA2_2_mem_box; exact ⟨by linarith, by linarith⟩

/-- Strict positivity of the $z$-coordinate of $A_2$, corresponding to the root above the
plane $T_1T_2C_2$. -/
theorem ptA2_z_pos : 0 < ptA2 2 := by
  have h := (modSteffenPos_mem_box 5 2).1
  norm_num [modSteffenBoxLo] at h
  linarith

/-- Strict negativity of the $z$-coordinate of $B_1$, corresponding to the root below the
plane $T_1T_3C_2$. -/
theorem ptB1_z_neg : ptB1 2 < 0 := by
  have h := (modSteffenPos_mem_box 6 2).2
  norm_num [modSteffenBoxHi] at h
  linarith

/-- Lower integer endpoints of a scale-$1000$ coordinate box rotated once by $K$. -/
def rotKBoxLo (lo hi : Fin 3 → ℤ) (i : Fin 3) : ℤ :=
  match i.val with
  | 0 => -(hi 1)
  | 1 => lo 0
  | _ => lo 2

/-- Upper integer endpoints of a scale-$1000$ coordinate box rotated once by $K$. -/
def rotKBoxHi (lo hi : Fin 3 → ℤ) (i : Fin 3) : ℤ :=
  match i.val with
  | 0 => -(lo 1)
  | 1 => hi 0
  | _ => hi 2

/-- Lower integer endpoints of a scale-$1000$ coordinate box rotated $k$ times by $K$. -/
def rotKBoxIterLo : ℕ → (Fin 3 → ℤ) → (Fin 3 → ℤ) → Fin 3 → ℤ
  | 0, lo, _ => lo
  | k + 1, lo, hi => rotKBoxIterLo k (rotKBoxLo lo hi) (rotKBoxHi lo hi)

/-- Upper integer endpoints of a scale-$1000$ coordinate box rotated $k$ times by $K$. -/
def rotKBoxIterHi : ℕ → (Fin 3 → ℤ) → (Fin 3 → ℤ) → Fin 3 → ℤ
  | 0, _, hi => hi
  | k + 1, lo, hi => rotKBoxIterHi k (rotKBoxLo lo hi) (rotKBoxHi lo hi)

/-- Propagation of a scale-$1000$ integer interval enclosure under the $90^\circ$ rotation
`rotK`. -/
theorem rotK_mem_box {p : EuclideanSpace ℝ (Fin 3)} {lo hi : Fin 3 → ℤ}
    (hp : ∀ i : Fin 3, (lo i : ℝ) ≤ 1000 * p i ∧ 1000 * p i ≤ (hi i : ℝ)) :
    ∀ i : Fin 3, (rotKBoxLo lo hi i : ℝ) ≤ 1000 * rotK p i ∧
      1000 * rotK p i ≤ (rotKBoxHi lo hi i : ℝ) := by
  intro i
  fin_cases i
  · obtain ⟨hlo, hhi⟩ := hp 1
    simp only [Fin.zero_eta, rotKBoxLo, rotKBoxHi, rotK_apply_zero, Int.cast_neg]
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨hlo, hhi⟩ := hp 0
    simp only [Fin.mk_one, rotKBoxLo, rotKBoxHi, rotK_apply_one]
    exact ⟨hlo, hhi⟩
  · obtain ⟨hlo, hhi⟩ := hp 2
    simp only [Fin.reduceFinMk, rotKBoxLo, rotKBoxHi, rotK_apply_two]
    exact ⟨hlo, hhi⟩

/-- Copy index (`0..3`) and source vertex in `Fin 9` for each vertex of $\mathscr{P}$. -/
def polyPSource (v : Fin 26) : ℕ × Fin 9 :=
  match v.val with
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2) | 3 => (0, 3) | 4 => (0, 4)
  | 5 => (0, 5) | 6 => (0, 6) | 7 => (0, 7) | 8 => (0, 8)
  | 9 => (1, 1) | 10 => (1, 4) | 11 => (1, 5) | 12 => (1, 6) | 13 => (1, 7) | 14 => (1, 8)
  | 15 => (2, 1) | 16 => (2, 4) | 17 => (2, 5) | 18 => (2, 6) | 19 => (2, 7) | 20 => (2, 8)
  | 21 => (3, 4) | 22 => (3, 5) | 23 => (3, 6) | 24 => (3, 7) | _ => (3, 8)

/-- Lower integer endpoints of scale-$1000$ interval enclosures for the $26$ vertices of
$\mathscr{P}$, propagated from `modSteffenBoxLo` and `modSteffenBoxHi` under $K$. -/
def polyPBoxLo (v : Fin 26) (i : Fin 3) : ℤ :=
  rotKBoxIterLo (polyPSource v).1 (modSteffenBoxLo (polyPSource v).2)
    (modSteffenBoxHi (polyPSource v).2) i

/-- Upper integer endpoints of scale-$1000$ interval enclosures for the $26$ vertices of
$\mathscr{P}$, propagated from `modSteffenBoxLo` and `modSteffenBoxHi` under $K$. -/
def polyPBoxHi (v : Fin 26) (i : Fin 3) : ℤ :=
  rotKBoxIterHi (polyPSource v).1 (modSteffenBoxLo (polyPSource v).2)
    (modSteffenBoxHi (polyPSource v).2) i

/-- Certified integer interval enclosure for all $26$ vertices of $\mathscr{P}$ at scale
$1000$. -/
theorem polyPPos_mem_box (v : Fin 26) (i : Fin 3) :
    (polyPBoxLo v i : ℝ) ≤ 1000 * polyPPos v i ∧
      1000 * polyPPos v i ≤ (polyPBoxHi v i : ℝ) := by
  fin_cases v
  · exact modSteffenPos_mem_box 0 i
  · exact modSteffenPos_mem_box 1 i
  · exact modSteffenPos_mem_box 2 i
  · exact modSteffenPos_mem_box 3 i
  · exact modSteffenPos_mem_box 4 i
  · exact modSteffenPos_mem_box 5 i
  · exact modSteffenPos_mem_box 6 i
  · exact modSteffenPos_mem_box 7 i
  · exact modSteffenPos_mem_box 8 i
  · exact rotK_mem_box (modSteffenPos_mem_box 1) i
  · exact rotK_mem_box (modSteffenPos_mem_box 4) i
  · exact rotK_mem_box (modSteffenPos_mem_box 5) i
  · exact rotK_mem_box (modSteffenPos_mem_box 6) i
  · exact rotK_mem_box (modSteffenPos_mem_box 7) i
  · exact rotK_mem_box (modSteffenPos_mem_box 8) i
  · exact rotK_mem_box (rotK_mem_box (modSteffenPos_mem_box 1)) i
  · exact rotK_mem_box (rotK_mem_box (modSteffenPos_mem_box 4)) i
  · exact rotK_mem_box (rotK_mem_box (modSteffenPos_mem_box 5)) i
  · exact rotK_mem_box (rotK_mem_box (modSteffenPos_mem_box 6)) i
  · exact rotK_mem_box (rotK_mem_box (modSteffenPos_mem_box 7)) i
  · exact rotK_mem_box (rotK_mem_box (modSteffenPos_mem_box 8)) i
  · exact rotK_mem_box (rotK_mem_box (rotK_mem_box (modSteffenPos_mem_box 4))) i
  · exact rotK_mem_box (rotK_mem_box (rotK_mem_box (modSteffenPos_mem_box 5))) i
  · exact rotK_mem_box (rotK_mem_box (rotK_mem_box (modSteffenPos_mem_box 6))) i
  · exact rotK_mem_box (rotK_mem_box (rotK_mem_box (modSteffenPos_mem_box 7))) i
  · exact rotK_mem_box (rotK_mem_box (rotK_mem_box (modSteffenPos_mem_box 8))) i

end IntervalBounds

end FlexibleDihedralAngles
