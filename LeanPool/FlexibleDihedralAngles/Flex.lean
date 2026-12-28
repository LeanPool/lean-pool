/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
/- Copied from https://github.com/google-deepmind/formal-papers-2024,
commit 386f845dce130a8604f86e8df99303918c544a9f:
  `arxiv/2406.14147/Papers/arxiv_2406_14147/Flex.lean`.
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

public import LeanPool.FlexibleDihedralAngles.Bricard
public import LeanPool.FlexibleDihedralAngles.SelfIntersectionCert
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Special One-Parameter Flexes of $\mathscr{M}$ and $\mathscr{P}$

Dihedral angles at $T_1 T_4$ for the Steffen tetrahedron $\mathscr{T}$ and its modification
$\mathscr{M}$, smooth vertex trajectories $C_2(t)$, $A_2(t)$, $B_1(t)$, $\overline{A}_2(t)$,
$\overline{B}_1(t)$, equivariance and velocity formulas for $\mathscr{M}(t)$ and $\mathscr{P}(t)$,
spatial flexibility without self-intersections on an open radius `flexRadius` (Lemmas 3 and 4), and
small-diagonal properties from `arXiv:2406.14147v2`, proved under standard Lean axioms.

## Main declarations

- **Steffen dihedral angles**: `dihedralAngle_modSteffen_T1_T4`, `steffenT1`..`steffenT4`,
  `dihedralAngle_steffen_T1_T4`.
- **Smooth vertex trajectories & families**: `steffenCircleRadius`, `ptC2Curve`,
  `hasDerivAt_ptC2Curve_zero`, `differentiable_ptC2Curve`, `not_const_dist_ptC2Curve_ptT1`,
  `ptA2Curve`, `ptB1Curve`, `ptA2bCurve`, `ptB1bCurve`, `modSteffenFlex`, `polyPFlex`,
  `rotL_modSteffenFlex`, `rotL_image_modSteffenFlex`, `rotK_polyPFlex`, `rotK_iter_polyPFlex`,
  `rotL_polyPFlex`, `rotK_polyPFlex_invariant`, `hasDerivAt_polyPFlex_C2_zero`,
  `differentiableAt_modSteffenFlex_zero`, `differentiableAt_polyPFlex_zero`,
  `hasDerivAt_polyPFlex_fixed_zero`, `hasDerivAt_polyPFlex_rotLIdx_zero`,
  `hasDerivAt_polyPFlex_rotKIdx_zero`.
- **Spatial flexes & diagonals**: `flexRadius`, `flexRadius_pos`, `dist_modSteffenFlex_eq_of_mem`,
  `dist_polyPFlex_eq_of_mem`, `eventually_dist_polyPFlex_eq`,
  `hasNoSelfIntersections_modSteffenFlex`, `hasNoSelfIntersections_polyPFlex`,
  `isSpatialFlex_modSteffenFlex`, `isSpatialFlex_polyPFlex`, `isFlexiblePolyhedron_modSteffen`,
  `lemma3_modSteffen`, `isFlexiblePolyhedron_polyP`, `lemma4_polyP`,
  `isDiagonal_modSteffen_T2_T3`, `dist_modSteffenFlex_T2_T3`, `isDiagonal_polyP_T1_T4`,
  `isDiagonal_polyP_T2_T3`, `dist_polyPFlex_T1_T4`, `dist_polyPFlex_T2_T3`,
  `smallDiagonal_const_iff_dihedralAngle_const`.

## Source correspondence

- Formalized version: `arXiv:2406.14147v2` (`alex_volok_eng.tex`,
  Sections 3--8, Lemmas 3--4, `\label{sec3}`--`\label{sec8}`).

## Formalization Notes

None.
-/

public section

open Set Metric Filter
open scoped InnerProductSpace Topology

namespace FlexibleDihedralAngles

/-! ### 1. Section 4 Dihedral Angles at $T_1 T_4$ -/

section SteffenDihedral

private lemma dist_sq_eq_three_coords (p q : EuclideanSpace ℝ (Fin 3)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs, add_assoc]

private lemma dist_eq_of_sq_eq_coords {p q : EuclideanSpace ℝ (Fin 3)} {d : ℝ} (hd : 0 ≤ d)
    (hsq : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 = d ^ 2) :
    dist p q = d :=
  (sq_eq_sq₀ dist_nonneg hd).mp (by rw [dist_sq_eq_three_coords, hsq])

private lemma vec3_eq_basis_sum (a b c : ℝ) :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) =
      a • !₂[1, 0, 0] + b • !₂[0, 1, 0] + c • !₂[0, 0, 1] := by
  ext i; fin_cases i <;> simp

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t₀ : ℝ}
    (h0 : HasDerivAt f₀ d₀ t₀) (h1 : HasDerivAt f₁ d₁ t₀) (h2 : HasDerivAt f₂ d₂ t₀) :
    HasDerivAt (fun t ↦ (!₂[f₀ t, f₁ t, f₂ t] : EuclideanSpace ℝ (Fin 3))) !₂[d₀, d₁, d₂] t₀ := by
  rw [show (fun t ↦ (!₂[f₀ t, f₁ t, f₂ t] : EuclideanSpace ℝ (Fin 3))) =
    fun t ↦ f₀ t • !₂[1, 0, 0] + f₁ t • !₂[0, 1, 0] + f₂ t • !₂[0, 0, 1] from
      funext fun t ↦ vec3_eq_basis_sum (f₀ t) (f₁ t) (f₂ t), vec3_eq_basis_sum d₀ d₁ d₂]
  exact ((h0.smul_const _).add (h1.smul_const _)).add (h2.smul_const _)

private lemma differentiableAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {t₀ : ℝ}
    (h0 : DifferentiableAt ℝ f₀ t₀) (h1 : DifferentiableAt ℝ f₁ t₀)
    (h2 : DifferentiableAt ℝ f₂ t₀) :
    DifferentiableAt ℝ (fun t ↦ (!₂[f₀ t, f₁ t, f₂ t] : EuclideanSpace ℝ (Fin 3))) t₀ :=
  (hasDerivAt_vec3 h0.hasDerivAt h1.hasDerivAt h2.hasDerivAt).differentiableAt

private lemma normalComp_z_axis {a : ℝ} (ha : a ≠ 0) {p : EuclideanSpace ℝ (Fin 3)}
    (hp2 : p 2 = 0) : normalComp !₂[0, 0, a] !₂[0, 0, -a] p = p := by
  have hsub : (!₂[0, 0, -a] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, a] = !₂[0, 0, -2 * a] := by
    ext i; fin_cases i; (· simp); (· simp); (simp; ring)
  have hin : ⟪p - !₂[0, 0, a], (!₂[0, 0, -a] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, a]⟫_ℝ =
      2 * a ^ 2 := by rw [hsub, PiLp.inner_apply, Fin.sum_univ_three]; simp [hp2]; ring
  have hnsq : ‖(!₂[0, 0, -a] : EuclideanSpace ℝ (Fin 3)) - !₂[0, 0, a]‖ ^ 2 = 4 * a ^ 2 := by
    rw [← dist_eq_norm, dist_sq_eq_three_coords]; simp; ring
  rw [normalComp_def, hin, hnsq, show 2 * a ^ 2 / (4 * a ^ 2) = (1 / 2 : ℝ) by
    field_simp [pow_ne_zero 2 ha]; ring, hsub]
  ext i; fin_cases i; (· simp); (· simp); simp [hp2]

/-- The dihedral angle of the modified Steffen polyhedron $\mathscr{M}$ at the edge $T_1 T_4$
equals $\pi / 2$ ($90^{\circ}$). -/
theorem dihedralAngle_modSteffen_T1_T4 :
    dihedralAngle ptT1 ptT4 ptT2 ptT3 = Real.pi / 2 := by
  have ha : Real.sqrt 167 / Real.sqrt 2 ≠ 0 := by positivity
  rw [dihedralAngle_def,
    show normalComp ptT1 ptT4 ptT2 = ptT2 by
      rw [ptT1_def, ptT4_def]; exact normalComp_z_axis ha ptT2_coords.2.2,
    show normalComp ptT1 ptT4 ptT3 = ptT3 by
      rw [ptT1_def, ptT4_def]; exact normalComp_z_axis ha ptT3_coords.2.2,
    ← Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _),
    InnerProductGeometry.cos_angle, inner_ptT2_ptT3, zero_div, Real.arccos_zero]

/-- Vertex $T_1 = (0, 0, 17/2)$ of the unmodified Steffen tetrahedron $\mathscr{T}$. -/
noncomputable def steffenT1 : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, (17 : ℝ) / 2]
/-- Vertex $T_2 = (-11/2, \sqrt{166}/2, 0)$ of the unmodified Steffen tetrahedron $\mathscr{T}$. -/
noncomputable def steffenT2 : EuclideanSpace ℝ (Fin 3) := !₂[-(11 : ℝ) / 2, Real.sqrt 166 / 2, 0]
/-- Vertex $T_3 = (11/2, \sqrt{166}/2, 0)$ of the unmodified Steffen tetrahedron $\mathscr{T}$. -/
noncomputable def steffenT3 : EuclideanSpace ℝ (Fin 3) := !₂[(11 : ℝ) / 2, Real.sqrt 166 / 2, 0]
/-- Vertex $T_4 = (0, 0, -17/2)$ of the unmodified Steffen tetrahedron $\mathscr{T}$. -/
noncomputable def steffenT4 : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, -((17 : ℝ) / 2)]

theorem steffenT1_def : steffenT1 = !₂[0, 0, (17 : ℝ) / 2] := by rfl
theorem steffenT2_def : steffenT2 = !₂[-(11 : ℝ) / 2, Real.sqrt 166 / 2, 0] := by rfl
theorem steffenT3_def : steffenT3 = !₂[(11 : ℝ) / 2, Real.sqrt 166 / 2, 0] := by rfl
theorem steffenT4_def : steffenT4 = !₂[0, 0, -((17 : ℝ) / 2)] := by rfl

private lemma dist_steffen_twelve (sx sz : ℝ) (hsx : sx ^ 2 = 1) (hsz : sz ^ 2 = 1) :
    dist (!₂[sx * (11 / 2), Real.sqrt 166 / 2, 0] : EuclideanSpace ℝ (Fin 3))
      !₂[0, 0, sz * (17 / 2)] = 12 := by
  apply dist_eq_of_sq_eq_coords (by norm_num)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (121 / 4 : ℝ) * hsx +
    (1 / 4 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 166) + (289 / 4 : ℝ) * hsz

/-- Edge length $|T_1 T_4| = 17$ of the unmodified Steffen tetrahedron $\mathscr{T}$. -/
theorem dist_steffenT1_steffenT4 : dist steffenT1 steffenT4 = 17 := by
  apply dist_eq_of_sq_eq_coords (by norm_num); simp [steffenT1_def, steffenT4_def]
/-- Edge length $|T_1 T_2| = 12$ of the unmodified Steffen tetrahedron $\mathscr{T}$. -/
theorem dist_steffenT1_steffenT2 : dist steffenT1 steffenT2 = 12 := by
  rw [dist_comm, steffenT1_def, steffenT2_def, show (-(11 : ℝ) / 2) = (-1) * (11 / 2) by ring,
    show ((17 : ℝ) / 2) = 1 * (17 / 2) by ring]
  exact dist_steffen_twelve (-1) 1 (by norm_num) (by norm_num)
/-- Edge length $|T_1 T_3| = 12$ of the unmodified Steffen tetrahedron $\mathscr{T}$. -/
theorem dist_steffenT1_steffenT3 : dist steffenT1 steffenT3 = 12 := by
  rw [dist_comm, steffenT1_def, steffenT3_def, show ((11 : ℝ) / 2) = 1 * (11 / 2) by ring,
    show ((17 : ℝ) / 2) = 1 * (17 / 2) by ring]
  exact dist_steffen_twelve 1 1 (by norm_num) (by norm_num)
/-- Edge length $|T_2 T_4| = 12$ of the unmodified Steffen tetrahedron $\mathscr{T}$. -/
theorem dist_steffenT2_steffenT4 : dist steffenT2 steffenT4 = 12 := by
  rw [steffenT2_def, steffenT4_def, show (-(11 : ℝ) / 2) = (-1) * (11 / 2) by ring,
    show -((17 : ℝ) / 2) = (-1) * (17 / 2) by ring]
  exact dist_steffen_twelve (-1) (-1) (by norm_num) (by norm_num)
/-- Edge length $|T_3 T_4| = 12$ of the unmodified Steffen tetrahedron $\mathscr{T}$. -/
theorem dist_steffenT3_steffenT4 : dist steffenT3 steffenT4 = 12 := by
  rw [steffenT3_def, steffenT4_def, show ((11 : ℝ) / 2) = 1 * (11 / 2) by ring,
    show -((17 : ℝ) / 2) = (-1) * (17 / 2) by ring]
  exact dist_steffen_twelve 1 (-1) (by norm_num) (by norm_num)
/-- Edge length $|T_2 T_3| = 11$ of the unmodified Steffen tetrahedron $\mathscr{T}$. -/
theorem dist_steffenT2_steffenT3 : dist steffenT2 steffenT3 = 11 := by
  apply dist_eq_of_sq_eq_coords (by norm_num); simp [steffenT2_def, steffenT3_def]; norm_num

/-- The internal dihedral angle of the unmodified Steffen tetrahedron $\mathscr{T}$ at the edge
$T_1 T_4$ equals $\arccos(45 / 287)$. -/
theorem dihedralAngle_steffen_T1_T4 :
    dihedralAngle steffenT1 steffenT4 steffenT2 steffenT3 = Real.arccos (45 / 287) := by
  have hs166 : Real.sqrt 166 ^ 2 = 166 := Real.sq_sqrt (by norm_num)
  have hnorm : ∀ s : ℝ, s ^ 2 = 1 →
      ‖(!₂[s * (11 / 2), Real.sqrt 166 / 2, 0] : EuclideanSpace ℝ (Fin 3))‖ =
        Real.sqrt (287 / 4) := fun s hs ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
      ← dist_zero_right, dist_sq_eq_three_coords]
    simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (121 / 4 : ℝ) * hs + (1 / 4 : ℝ) * hs166
  have hn2 : ‖steffenT2‖ = Real.sqrt (287 / 4) := by
    rw [steffenT2_def, show (-(11 : ℝ) / 2) = (-1) * (11 / 2) by ring]
    exact hnorm (-1) (by norm_num)
  have hn3 : ‖steffenT3‖ = Real.sqrt (287 / 4) := by
    rw [steffenT3_def, show ((11 : ℝ) / 2) = 1 * (11 / 2) by ring]; exact hnorm 1 (by norm_num)
  have hin : ⟪steffenT2, steffenT3⟫_ℝ = 45 / 4 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [steffenT2_def, steffenT3_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, RCLike.inner_apply, conj_trivial]
    linear_combination (1 / 4 : ℝ) * hs166
  have hnc2 : normalComp steffenT1 steffenT4 steffenT2 = steffenT2 := by
    rw [steffenT1_def, steffenT4_def]
    exact normalComp_z_axis (by norm_num) (by simp [steffenT2_def])
  have hnc3 : normalComp steffenT1 steffenT4 steffenT3 = steffenT3 := by
    rw [steffenT1_def, steffenT4_def]
    exact normalComp_z_axis (by norm_num) (by simp [steffenT3_def])
  rw [dihedralAngle_def, hnc2, hnc3, ← Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _), InnerProductGeometry.cos_angle, hin, hn2, hn3,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 287 / 4)]; congr 1; norm_num
end SteffenDihedral

section CircleC2
/-- Radius $R = \frac{3\sqrt{31}}{2}$ of the circle $\gamma$ along which $C_2(t)$ moves during the
flex of $\mathscr{M}$ and $\mathscr{P}$. -/
noncomputable def steffenCircleRadius : ℝ := 3 * Real.sqrt 31 / 2
theorem steffenCircleRadius_def : steffenCircleRadius = 3 * Real.sqrt 31 / 2 := by rfl
/-- Strict positivity of `steffenCircleRadius`. -/
theorem steffenCircleRadius_pos : 0 < steffenCircleRadius := by
  rw [steffenCircleRadius_def]; positivity
/-- Exact square of `steffenCircleRadius`: $R^2 = 279 / 4 = 10^2 - 11^2 / 4$. -/
theorem steffenCircleRadius_sq : steffenCircleRadius ^ 2 = 279 / 4 := by
  rw [steffenCircleRadius_def]
  linear_combination (9 / 4 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 31)

/-- Unit-speed trajectory $C_2(t)$ along the circle $\gamma$ centered at $\frac{1}{2}(T_2 + T_3)$
in the plane $x = y$, starting at $C_2(0) = C_2$ with initial velocity $(0, 0, 1)$. -/
noncomputable def ptC2Curve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(11 + 3 * Real.sqrt 31 * Real.cos (t / steffenCircleRadius)) / (2 * Real.sqrt 2),
     (11 + 3 * Real.sqrt 31 * Real.cos (t / steffenCircleRadius)) / (2 * Real.sqrt 2),
     steffenCircleRadius * Real.sin (t / steffenCircleRadius)]
theorem ptC2Curve_def (t : ℝ) : ptC2Curve t =
    !₂[(11 + 3 * Real.sqrt 31 * Real.cos (t / steffenCircleRadius)) / (2 * Real.sqrt 2),
       (11 + 3 * Real.sqrt 31 * Real.cos (t / steffenCircleRadius)) / (2 * Real.sqrt 2),
       steffenCircleRadius * Real.sin (t / steffenCircleRadius)] := by rfl
@[simp, grind =] theorem ptC2Curve_zero : ptC2Curve 0 = ptC2 := by
  rw [ptC2Curve_def, ptC2_def]; ext i; fin_cases i <;> simp
/-- Smoothness (`Differentiable ℝ`) of the trajectory `ptC2Curve`. -/
theorem differentiable_ptC2Curve : Differentiable ℝ ptC2Curve := fun _ ↦
  differentiableAt_vec3 (by fun_prop) (by fun_prop) (by fun_prop)
/-- Continuity of `ptC2Curve`. -/
theorem continuous_ptC2Curve : Continuous ptC2Curve := differentiable_ptC2Curve.continuous

/-- At $t = 0$, the velocity of $C_2(t)$ equals $(0, 0, 1)$. -/
theorem hasDerivAt_ptC2Curve_zero : HasDerivAt ptC2Curve !₂[0, 0, 1] 0 := by
  have harg : HasDerivAt (fun t : ℝ ↦ t / steffenCircleRadius) (1 / steffenCircleRadius) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).div_const steffenCircleRadius
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t / steffenCircleRadius)) 0 0 := by
    convert harg.cos using 1; simp
  have hsin : HasDerivAt (fun t : ℝ ↦ steffenCircleRadius * Real.sin (t / steffenCircleRadius))
      1 0 := by
    convert harg.sin.const_mul steffenCircleRadius using 1
    simp only [zero_div, Real.cos_zero, one_div, one_mul]
    exact (mul_inv_cancel₀ steffenCircleRadius_pos.ne').symm
  have hxy : HasDerivAt (fun t : ℝ ↦
      (11 + 3 * Real.sqrt 31 * Real.cos (t / steffenCircleRadius)) / (2 * Real.sqrt 2)) 0 0 := by
    convert ((hcos.const_mul (3 * Real.sqrt 31)).const_add 11).div_const (2 * Real.sqrt 2) using 1
    simp
  exact hasDerivAt_vec3 hxy hxy hsin

/-- Along the circle $\gamma$, $|C_2(t) T_2| = 10$ for all $t \in \mathbb{R}$. -/
theorem dist_ptC2Curve_ptT2 (t : ℝ) : dist (ptC2Curve t) ptT2 = 10 := by
  apply dist_eq_of_sq_eq_coords (by norm_num); rw [ptC2Curve_def, ptT2_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero]
  set θ := t / steffenCircleRadius; have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [mul_pow steffenCircleRadius (Real.sin θ), steffenCircleRadius_sq]
  field_simp [hs2]; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linear_combination (72 : ℝ) * Real.cos θ ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 31) +
    (2232 : ℝ) * Real.sin_sq_add_cos_sq θ

/-- Reversing the flex parameter swaps $C_2(t)$ via the half-turn $L$: $L(C_2(t)) = C_2(-t)$. -/
@[simp, grind =] theorem rotL_ptC2Curve (t : ℝ) : rotL (ptC2Curve t) = ptC2Curve (-t) := by
  ext i; fin_cases i <;> simp [ptC2Curve_def, neg_div]
/-- Odd symmetry of `ptC2Curve` with respect to the half-turn $L$: $C_2(-t) = L(C_2(t))$. -/
theorem ptC2Curve_neg (t : ℝ) : ptC2Curve (-t) = rotL (ptC2Curve t) := (rotL_ptC2Curve t).symm
/-- Along the circle $\gamma$, $|C_2(t) T_3| = 10$ for all $t \in \mathbb{R}$. -/
theorem dist_ptC2Curve_ptT3 (t : ℝ) : dist (ptC2Curve t) ptT3 = 10 := by
  rw [← rotL.dist_map (ptC2Curve t) ptT3, rotL_ptC2Curve, rotL_ptT3]
  exact dist_ptC2Curve_ptT2 (-t)

/-- On any interval $[0, \beta)$ with $\beta > 0$, the Bricard diagonal length $|C_2(t) T_1|$ is
not constant. -/
theorem not_const_dist_ptC2Curve_ptT1 {β : ℝ} (hβ : 0 < β) :
    ¬ ∃ d : ℝ, ∀ t ∈ Set.Ico 0 β, dist (ptC2Curve t) ptT1 = d := by
  rintro ⟨d, hd⟩
  have hderiv : HasDerivWithinAt (fun t ↦ ‖ptC2Curve t - ptT1‖ ^ 2)
      (2 * ⟪ptC2Curve 0 - ptT1, (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) - 0⟫_ℝ) (Set.Ici 0) 0 :=
    ((hasDerivAt_ptC2Curve_zero.sub (hasDerivAt_const 0 ptT1)).norm_sq).hasDerivWithinAt
  have hev : Set.EqOn (fun t ↦ ‖ptC2Curve t - ptT1‖ ^ 2) (fun _ ↦ d ^ 2) (Set.Ico 0 β) :=
    fun t ht ↦ by simp only [← dist_eq_norm, hd t ht]
  have hd0 := hd 0 (Set.left_mem_Ico.mpr hβ); rw [ptC2Curve_zero] at hd0
  have hconst : HasDerivWithinAt (fun t ↦ ‖ptC2Curve t - ptT1‖ ^ 2) 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Set.Ici 0) (d ^ 2)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ico_mem_nhdsGE hβ) hev) (by simp [← dist_eq_norm, hd0])
  have heq0 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Set.Ici 0) hderiv hconst
  rw [ptC2Curve_zero, sub_zero, PiLp.inner_apply, Fin.sum_univ_three] at heq0
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial, one_mul, ptC2_coords.2.2, zero_sub, mul_neg] at heq0
  have hz1 : 0 < ptT1 2 := by rw [ptT1_coords.2.2]; positivity
  linarith
end CircleC2

section VertexCurves
private noncomputable def a2AlphaY : ℝ := 26 / ptT2 1
private noncomputable def a2BetaY : ℝ := ptT1 2 / ptT2 1
private noncomputable def a2AlphaX (t : ℝ) : ℝ :=
  (33 / 2 - 144 + 2 * ptC2Curve t 0 ^ 2 + ptC2Curve t 2 ^ 2 - 2 * ptC2Curve t 0 * a2AlphaY) /
    (2 * ptC2Curve t 0)
private noncomputable def a2BetaX (t : ℝ) : ℝ :=
  (ptT1 2 - ptC2Curve t 0 * a2BetaY - ptC2Curve t 2) / ptC2Curve t 0
private noncomputable def a2QuadA (t : ℝ) : ℝ := a2BetaX t ^ 2 + a2BetaY ^ 2 + 1
private noncomputable def a2QuadB (t : ℝ) : ℝ :=
  a2AlphaX t * a2BetaX t + a2AlphaY * a2BetaY - ptT1 2
private noncomputable def a2QuadC (t : ℝ) : ℝ :=
  a2AlphaX t ^ 2 + a2AlphaY ^ 2 + ptT1 2 ^ 2 - 100
private noncomputable def a2Disc (t : ℝ) : ℝ := a2QuadB t ^ 2 - a2QuadA t * a2QuadC t
private noncomputable def a2CoordZ (t : ℝ) : ℝ :=
  (-a2QuadB t + Real.sqrt (a2Disc t)) / a2QuadA t

/-- Trajectory $A_2(t)$ solving $|A_2(t) T_1| = 10$, $|A_2(t) T_2| = 5$, $|A_2(t) C_2(t)| = 12$
via the larger-$z$ quadratic branch. -/
noncomputable def ptA2Curve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a2AlphaX t + a2BetaX t * a2CoordZ t, a2AlphaY + a2BetaY * a2CoordZ t, a2CoordZ t]

private lemma ptT1_z_sq : ptT1 2 ^ 2 = 167 / 2 := by
  rw [ptT1_coords.2.2, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
private lemma ptT2_y_pos : 0 < ptT2 1 := by rw [ptT2_coords.2.1]; positivity
private lemma ptT2_y_sq : ptT2 1 ^ 2 = 121 / 2 := by
  rw [ptT2_coords.2.1, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
private lemma ptC2Curve_eq_01 (t : ℝ) : ptC2Curve t 1 = ptC2Curve t 0 := by simp [ptC2Curve_def]
private lemma a2QuadA_pos (t : ℝ) : 0 < a2QuadA t := by dsimp only [a2QuadA]; positivity

private lemma ptC2Curve_zero_0_pos : 0 < ptC2Curve 0 0 := by
  rw [ptC2Curve_zero]
  have hb := (modSteffenPos_mem_box 4 0).1
  rw [modSteffenPos_4, show modSteffenBoxLo 4 0 = 9794 from rfl] at hb
  simp only [Int.cast_ofNat] at hb; linarith

private lemma ptA2_satisfies_linear_zero :
    ptA2 1 = a2AlphaY + a2BetaY * ptA2 2 ∧
    ptA2 0 = a2AlphaX 0 + a2BetaX 0 * ptA2 2 ∧
    (a2QuadA 0 * ptA2 2 + a2QuadB 0) ^ 2 = a2Disc 0 := by
  have h1 : (ptA2 0 - 0) ^ 2 + (ptA2 1 - 0) ^ 2 + (ptA2 2 - ptT1 2) ^ 2 = 100 := by
    have hd := congrArg (· ^ 2) dist_ptA2_ptT1
    rw [dist_sq_eq_three_coords, ptT1_coords.1, ptT1_coords.2.1] at hd; linarith
  have h2 : (ptA2 0 - 0) ^ 2 + (ptA2 1 - ptT2 1) ^ 2 + (ptA2 2 - 0) ^ 2 = 25 := by
    have hd := congrArg (· ^ 2) dist_ptA2_ptT2
    rw [dist_sq_eq_three_coords, ptT2_coords.1, ptT2_coords.2.2] at hd; linarith
  have h3 : (ptA2 0 - ptC2Curve 0 0) ^ 2 + (ptA2 1 - ptC2Curve 0 0) ^ 2 +
      (ptA2 2 - ptC2Curve 0 2) ^ 2 = 144 := by
    have hd := congrArg (· ^ 2) dist_ptA2_ptC2
    rw [dist_sq_eq_three_coords, ← ptC2Curve_zero, ptC2Curve_eq_01 0] at hd; linarith
  have hsum : ptA2 0 ^ 2 + ptA2 1 ^ 2 + ptA2 2 ^ 2 = 33 / 2 + 2 * ptT1 2 * ptA2 2 := by
    linear_combination h1 - ptT1_z_sq
  have hy_mul : ptT2 1 * ptA2 1 = 26 + ptT1 2 * ptA2 2 := by
    linear_combination (1 / 2 : ℝ) * (hsum - h2 + ptT2_y_sq)
  have hy_eq : ptA2 1 = a2AlphaY + a2BetaY * ptA2 2 := by
    dsimp only [a2AlphaY, a2BetaY]; field_simp [ptT2_y_pos.ne']; linear_combination hy_mul
  have hx_mul : 2 * ptC2Curve 0 0 * ptA2 0 =
      (33 / 2 - 144 + 2 * ptC2Curve 0 0 ^ 2 + ptC2Curve 0 2 ^ 2 -
        2 * ptC2Curve 0 0 * a2AlphaY) +
      2 * (ptT1 2 - ptC2Curve 0 0 * a2BetaY - ptC2Curve 0 2) * ptA2 2 := by
    rw [show (ptA2 0 - ptC2Curve 0 0) ^ 2 + (ptA2 1 - ptC2Curve 0 0) ^ 2 +
        (ptA2 2 - ptC2Curve 0 2) ^ 2 =
      (ptA2 0 ^ 2 + ptA2 1 ^ 2 + ptA2 2 ^ 2) - 2 * ptC2Curve 0 0 * ptA2 0 -
        2 * ptC2Curve 0 0 * ptA2 1 - 2 * ptC2Curve 0 2 * ptA2 2 +
        2 * ptC2Curve 0 0 ^ 2 + ptC2Curve 0 2 ^ 2 by ring, hsum, hy_eq] at h3
    linarith
  have hx_eq : ptA2 0 = a2AlphaX 0 + a2BetaX 0 * ptA2 2 := by
    have hcx_ne : ptC2Curve 0 0 ≠ 0 := ptC2Curve_zero_0_pos.ne'
    dsimp only [a2AlphaX, a2BetaX]; field_simp [hcx_ne]; linear_combination (2 : ℝ) * hx_mul
  have hquad : a2QuadA 0 * ptA2 2 ^ 2 + 2 * a2QuadB 0 * ptA2 2 + a2QuadC 0 = 0 := by
    dsimp only [a2QuadA, a2QuadB, a2QuadC]
    linear_combination (by rw [← hx_eq, ← hy_eq]; linear_combination h1 :
      (a2AlphaX 0 + a2BetaX 0 * ptA2 2) ^ 2 + (a2AlphaY + a2BetaY * ptA2 2) ^ 2 +
        (ptA2 2 - ptT1 2) ^ 2 - 100 = 0)
  exact ⟨hy_eq, hx_eq, by dsimp only [a2Disc]; linear_combination a2QuadA 0 * hquad⟩

private lemma a2_root_sign_zero : 0 < a2QuadA 0 * ptA2 2 + a2QuadB 0 := by
  obtain ⟨hy_eq, hx_eq, -⟩ := ptA2_satisfies_linear_zero
  rw [show a2QuadA 0 * ptA2 2 + a2QuadB 0 =
    a2BetaX 0 * ptA2 0 + a2BetaY * ptA2 1 + (ptA2 2 - ptT1 2) by
      rw [hx_eq, hy_eq]; dsimp only [a2QuadA, a2QuadB]; ring]
  have hz1 := modSteffenPos_mem_box 0 2; have hy2 := modSteffenPos_mem_box 1 1
  have hcx := modSteffenPos_mem_box 4 0; have hxA := modSteffenPos_mem_box 5 0
  have hyA := modSteffenPos_mem_box 5 1; have hzA := modSteffenPos_mem_box 5 2
  rw [modSteffenPos_0] at hz1; rw [modSteffenPos_1] at hy2; rw [modSteffenPos_4] at hcx
  rw [modSteffenPos_5] at hxA hyA hzA
  change ((9137 : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((9138 : ℤ) : ℝ) at hz1
  change ((7778 : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((7779 : ℤ) : ℝ) at hy2
  change ((9794 : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((9795 : ℤ) : ℝ) at hcx
  change ((-1200 : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((-1199 : ℤ) : ℝ) at hxA
  change ((8892 : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((8893 : ℤ) : ℝ) at hyA
  change ((4724 : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((4725 : ℤ) : ℝ) at hzA
  norm_num only at hz1 hy2 hcx hxA hyA hzA
  have hy2_pos : 0 < ptT2 1 := by linarith
  have hcx_pos : 0 < ptC2 0 := by linarith
  have hz1_pos : 0 < ptT1 2 := by linarith
  have hmul_eq : ptT2 1 * ptC2 0 * (a2BetaX 0 * ptA2 0 + a2BetaY * ptA2 1 + (ptA2 2 - ptT1 2)) =
      ptT1 2 * (ptC2 0 - ptT2 1) * (-ptA2 0) + ptC2 0 * ptT1 2 * ptA2 1 -
        ptT2 1 * ptC2 0 * (ptT1 2 - ptA2 2) := by
    dsimp only [a2BetaX, a2BetaY]
    rw [show ptC2Curve 0 0 = ptC2 0 by rw [ptC2Curve_zero],
      show ptC2Curve 0 2 = 0 by rw [ptC2Curve_zero, ptC2_coords.2.2]]
    field_simp [hy2_pos.ne', hcx_pos.ne']; ring
  have h1pos : 0 < ptT1 2 * (ptC2 0 - ptT2 1) * (-ptA2 0) :=
    mul_pos (mul_pos hz1_pos (by linarith)) (by linarith)
  have h2lo : (9794 / 1000 : ℝ) * (9137 / 1000) * (8892 / 1000) ≤ ptC2 0 * ptT1 2 * ptA2 1 :=
    mul_le_mul (mul_le_mul (by linarith) (by linarith) (by norm_num) hcx_pos.le)
      (by linarith) (by norm_num) (mul_nonneg hcx_pos.le hz1_pos.le)
  have h3hi : ptT2 1 * ptC2 0 * (ptT1 2 - ptA2 2) ≤
      (7779 / 1000 : ℝ) * (9795 / 1000) * (4414 / 1000) :=
    mul_le_mul (mul_le_mul (by linarith) (by linarith) hcx_pos.le (by norm_num))
      (by linarith) (by linarith) (by norm_num)
  exact (mul_pos_iff_of_pos_left (mul_pos hy2_pos hcx_pos)).mp (by rw [hmul_eq]; linarith)

private lemma a2Disc_zero_pos : 0 < a2Disc 0 :=
  ptA2_satisfies_linear_zero.2.2 ▸ sq_pos_of_pos a2_root_sign_zero

/-- At $t = 0$, the smooth curve `ptA2Curve` evaluates to `ptA2`. -/
@[simp, grind =]
theorem ptA2Curve_zero : ptA2Curve 0 = ptA2 := by
  obtain ⟨hy_eq, hx_eq, hsq⟩ := ptA2_satisfies_linear_zero
  have hz_eq : a2CoordZ 0 = ptA2 2 := by
    dsimp only [a2CoordZ]; rw [← hsq, Real.sqrt_sq a2_root_sign_zero.le]
    field_simp [(a2QuadA_pos 0).ne']; ring
  ext i; fin_cases i; (· simp [ptA2Curve, hz_eq, hx_eq]); (· simp [ptA2Curve, hz_eq, hy_eq])
  simp [ptA2Curve, hz_eq]

private lemma dist_ptA2Curve {t : ℝ} (hcx : 0 < ptC2Curve t 0) (hdisc : 0 ≤ a2Disc t) :
    dist (ptA2Curve t) ptT1 = 10 ∧ dist (ptA2Curve t) ptT2 = 5 ∧
    dist (ptA2Curve t) (ptC2Curve t) = 12 := by
  have hA_ne : a2QuadA t ≠ 0 := (a2QuadA_pos t).ne'
  have hlin_sq : (a2QuadA t * a2CoordZ t + a2QuadB t) ^ 2 = a2Disc t := by
    rw [show a2QuadA t * a2CoordZ t + a2QuadB t = Real.sqrt (a2Disc t) by
      dsimp only [a2CoordZ]; field_simp [hA_ne]; ring, Real.sq_sqrt hdisc]
  have hquad : a2QuadA t * a2CoordZ t ^ 2 + 2 * a2QuadB t * a2CoordZ t + a2QuadC t = 0 := by
    have h1 : a2QuadA t * (a2QuadA t * a2CoordZ t ^ 2 + 2 * a2QuadB t * a2CoordZ t + a2QuadC t) =
        (a2QuadA t * a2CoordZ t + a2QuadB t) ^ 2 - a2Disc t := by dsimp only [a2Disc]; ring
    exact (mul_eq_zero.mp (by rw [h1, hlin_sq, sub_self])).resolve_left hA_ne
  have hT1_sq : (ptA2Curve t 0 - ptT1 0) ^ 2 + (ptA2Curve t 1 - ptT1 1) ^ 2 +
      (ptA2Curve t 2 - ptT1 2) ^ 2 = 10 ^ 2 := by
    rw [ptT1_coords.1, ptT1_coords.2.1]
    simp only [ptA2Curve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero]
    dsimp only [a2QuadA, a2QuadB, a2QuadC] at hquad; linear_combination hquad
  have hsum : ptA2Curve t 0 ^ 2 + ptA2Curve t 1 ^ 2 + ptA2Curve t 2 ^ 2 =
      33 / 2 + 2 * ptT1 2 * a2CoordZ t := by
    rw [ptT1_coords.1, ptT1_coords.2.1] at hT1_sq
    simp only [ptA2Curve, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hT1_sq ⊢
    linear_combination hT1_sq - ptT1_z_sq
  have hT2_sq : (ptA2Curve t 0 - ptT2 0) ^ 2 + (ptA2Curve t 1 - ptT2 1) ^ 2 +
      (ptA2Curve t 2 - ptT2 2) ^ 2 = 5 ^ 2 := by
    rw [ptT2_coords.1, ptT2_coords.2.2]
    have hy_rel : 2 * ptT2 1 * ptA2Curve t 1 = 52 + 2 * ptT1 2 * a2CoordZ t := by
      simp only [ptA2Curve, Matrix.cons_val_one, Matrix.cons_val_zero, a2AlphaY, a2BetaY]
      field_simp [ptT2_y_pos.ne']; ring
    rw [show (ptA2Curve t 0 - 0) ^ 2 + (ptA2Curve t 1 - ptT2 1) ^ 2 + (ptA2Curve t 2 - 0) ^ 2 =
      (ptA2Curve t 0 ^ 2 + ptA2Curve t 1 ^ 2 + ptA2Curve t 2 ^ 2) -
        2 * ptT2 1 * ptA2Curve t 1 + ptT2 1 ^ 2 by ring, hsum, hy_rel, ptT2_y_sq]; ring
  have hC2_sq : (ptA2Curve t 0 - ptC2Curve t 0) ^ 2 + (ptA2Curve t 1 - ptC2Curve t 1) ^ 2 +
      (ptA2Curve t 2 - ptC2Curve t 2) ^ 2 = 12 ^ 2 := by
    rw [ptC2Curve_eq_01 t]
    have hx_rel : 2 * ptC2Curve t 0 * ptA2Curve t 0 =
        (33 / 2 - 144 + 2 * ptC2Curve t 0 ^ 2 + ptC2Curve t 2 ^ 2 -
          2 * ptC2Curve t 0 * a2AlphaY) +
        2 * (ptT1 2 - ptC2Curve t 0 * a2BetaY - ptC2Curve t 2) * a2CoordZ t := by
      simp only [ptA2Curve, Matrix.cons_val_zero, a2AlphaX, a2BetaX]; field_simp [hcx.ne']
    have hy_def : ptA2Curve t 1 = a2AlphaY + a2BetaY * a2CoordZ t := by simp [ptA2Curve]
    have hz_def : ptA2Curve t 2 = a2CoordZ t := by simp [ptA2Curve]
    rw [show (ptA2Curve t 0 - ptC2Curve t 0) ^ 2 + (ptA2Curve t 1 - ptC2Curve t 0) ^ 2 +
        (ptA2Curve t 2 - ptC2Curve t 2) ^ 2 =
      (ptA2Curve t 0 ^ 2 + ptA2Curve t 1 ^ 2 + ptA2Curve t 2 ^ 2) -
        2 * ptC2Curve t 0 * ptA2Curve t 0 - 2 * ptC2Curve t 0 * ptA2Curve t 1 -
        2 * ptC2Curve t 2 * ptA2Curve t 2 + 2 * ptC2Curve t 0 ^ 2 + ptC2Curve t 2 ^ 2 by ring,
      hsum, hx_rel]
    nth_rw 1 [hy_def]; nth_rw 1 [hz_def]; ring
  exact ⟨dist_eq_of_sq_eq_coords (by norm_num) hT1_sq,
    dist_eq_of_sq_eq_coords (by norm_num) hT2_sq,
    dist_eq_of_sq_eq_coords (by norm_num) hC2_sq⟩

private lemma differentiable_a2Disc_aux :
    Differentiable ℝ (fun t ↦ ptC2Curve t 0) ∧ Differentiable ℝ (fun t ↦ ptC2Curve t 2) :=
  ⟨by simp only [ptC2Curve_def, Matrix.cons_val_zero]; fun_prop,
   by simp only [ptC2Curve_def, Matrix.cons_val]; fun_prop⟩

private lemma differentiableAt_a2Coeffs {t : ℝ} (hcx : 0 < ptC2Curve t 0) :
    DifferentiableAt ℝ a2AlphaX t ∧ DifferentiableAt ℝ a2BetaX t ∧
    DifferentiableAt ℝ a2QuadA t ∧ DifferentiableAt ℝ a2QuadB t ∧
    DifferentiableAt ℝ a2Disc t := by
  have hd0 := differentiable_a2Disc_aux.1 t; have hd2 := differentiable_a2Disc_aux.2 t
  have h2cx : 2 * ptC2Curve t 0 ≠ 0 := by positivity
  have hax : DifferentiableAt ℝ a2AlphaX t :=
    (((((differentiableAt_const _).add ((hd0.pow 2).const_mul 2)).add (hd2.pow 2)).sub
      ((hd0.const_mul 2).mul_const _))).div (hd0.const_mul 2) h2cx
  have hbx : DifferentiableAt ℝ a2BetaX t :=
    (((differentiableAt_const _).sub (hd0.mul_const _)).sub hd2).div hd0 hcx.ne'
  have hA : DifferentiableAt ℝ a2QuadA t := ((hbx.pow 2).add_const _).add_const _
  have hB : DifferentiableAt ℝ a2QuadB t := ((hax.mul hbx).add_const _).sub_const _
  exact ⟨hax, hbx, hA, hB, (hB.pow 2).sub
    (hA.mul ((((hax.pow 2).add_const _).add_const _).sub_const _))⟩

private lemma differentiableAt_ptA2Curve {t : ℝ} (hcx : 0 < ptC2Curve t 0)
    (hdisc : 0 < a2Disc t) : DifferentiableAt ℝ ptA2Curve t := by
  obtain ⟨hax, hbx, hA, hB, hD⟩ := differentiableAt_a2Coeffs hcx
  have hZ := (hB.neg.add (hD.sqrt hdisc.ne')).div hA (a2QuadA_pos t).ne'
  exact differentiableAt_vec3 (hax.add (hbx.mul hZ))
    ((differentiableAt_const _).add (hZ.const_mul _)) hZ
/-- Differentiability of `ptA2Curve` at $t = 0$. -/
theorem differentiableAt_ptA2Curve_zero : DifferentiableAt ℝ ptA2Curve 0 :=
  differentiableAt_ptA2Curve ptC2Curve_zero_0_pos a2Disc_zero_pos
/-- Trajectory $B_1(t)$ defined constructively as the $180^{\circ}$ Bricard opposite vertex to
$B_2 = T_2$ across the midpoint line of $(T_3, A_2(t))$ and $(T_1, C_2(t))$. -/
noncomputable def ptB1Curve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  bricardOppositeVertex ptT3 (ptA2Curve t) ptT1 (ptC2Curve t) ptT2
theorem ptB1Curve_def (t : ℝ) :
    ptB1Curve t = bricardOppositeVertex ptT3 (ptA2Curve t) ptT1 (ptC2Curve t) ptT2 := by rfl

private lemma midpoint_bricard_zero_ne :
    (1 / 2 : ℝ) • (ptT3 + ptA2) ≠ (1 / 2 : ℝ) • (ptT1 + ptC2) := by
  intro heq; have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) heq
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ptT3_coords.2.1, ptT1_coords.2.1,
    zero_add] at h1
  have hyA := (modSteffenPos_mem_box 5 1).2; have hyC := (modSteffenPos_mem_box 4 1).1
  rw [modSteffenPos_5] at hyA; rw [modSteffenPos_4] at hyC
  change _ ≤ ((8893 : ℤ) : ℝ) at hyA; change ((9794 : ℤ) : ℝ) ≤ _ at hyC
  norm_num only at hyA hyC; linarith

private lemma dist_ptB1Curve {t : ℝ} (hcx : 0 < ptC2Curve t 0) (hdisc : 0 ≤ a2Disc t)
    (hne : (1 / 2 : ℝ) • (ptT3 + ptA2Curve t) ≠ (1 / 2 : ℝ) • (ptT1 + ptC2Curve t)) :
    dist (ptB1Curve t) ptT3 = 5 ∧ dist (ptB1Curve t) (ptA2Curve t) = 11 ∧
    dist (ptB1Curve t) ptT1 = 10 ∧ dist (ptB1Curve t) (ptC2Curve t) = 12 := by
  obtain ⟨haT1, haT2, haC2⟩ := dist_ptA2Curve hcx hdisc
  obtain ⟨hbT3, hbA2, hbT1, hbC2⟩ := dist_bricardOppositeVertex (b₂ := ptT2)
    (by rw [dist_comm ptT3 ptT1, dist_ptT1_ptT3, haC2])
    (by rw [dist_comm ptT3 (ptC2Curve t), dist_ptC2Curve_ptT3, haT1]) hne
  rw [← ptB1Curve_def] at hbT3 hbA2 hbT1 hbC2
  exact ⟨by rw [hbT3, dist_comm, haT2], by rw [hbA2, dist_ptT2_ptT3],
    by rw [hbT1, dist_comm, dist_ptC2Curve_ptT2], by rw [hbC2, dist_comm, dist_ptT1_ptT2]⟩

/-- At $t = 0$, the Bricard curve `ptB1Curve` evaluates to `ptB1`. -/
@[simp, grind =] theorem ptB1Curve_zero : ptB1Curve 0 = ptB1 := by
  have hne0 : (1 / 2 : ℝ) • (ptT3 + ptA2Curve 0) ≠ (1 / 2 : ℝ) • (ptT1 + ptC2Curve 0) := by
    rw [ptA2Curve_zero, ptC2Curve_zero]; exact midpoint_bricard_zero_ne
  obtain ⟨hd0, hd1, hd2, hd3⟩ := dist_ptB1Curve ptC2Curve_zero_0_pos a2Disc_zero_pos.le hne0
  rw [ptA2Curve_zero] at hd1; rw [ptC2Curve_zero] at hd3
  have hposR : (0 : ℝ) < ((sixVolBox modSteffenBoxLo modSteffenBoxHi 2 5 0 4).1 : ℝ) :=
    Int.cast_pos.mpr (by decide)
  have hvol_mem := (sixVol_mem_box modSteffenPos_mem_box 2 5 0 4).1
  have hvol_ne : sixVol ptT3 ptA2 ptT1 ptC2 ≠ 0 := by
    rw [← modSteffenPos_2, ← modSteffenPos_5, ← modSteffenPos_0, ← modSteffenPos_4]
    intro h0; rw [h0, mul_zero] at hvol_mem; linarith
  exact eq_of_dist_eq_four_affineIndependent
    ((sixVol_ne_zero_iff_affineIndependent ptT3 ptA2 ptT1 ptC2).mp hvol_ne)
    (hd0.trans dist_ptB1_ptT3.symm) (hd1.trans (by rw [dist_comm ptB1 ptA2, dist_ptA2_ptB1]))
    (hd2.trans dist_ptB1_ptT1.symm) (hd3.trans dist_ptB1_ptC2.symm)

private lemma differentiableAt_ptB1Curve {t : ℝ} (hcx : 0 < ptC2Curve t 0)
    (hdisc : 0 < a2Disc t)
    (hne : (1 / 2 : ℝ) • (ptT3 + ptA2Curve t) ≠ (1 / 2 : ℝ) • (ptT1 + ptC2Curve t)) :
    DifferentiableAt ℝ ptB1Curve t := by
  let m : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ (1 / 2 : ℝ) • (ptT3 + ptA2Curve s)
  let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ (1 / 2 : ℝ) • (ptT1 + ptC2Curve s) - m s
  have hdm : DifferentiableAt ℝ m t :=
    ((differentiableAt_const _).add (differentiableAt_ptA2Curve hcx hdisc)).const_smul (1 / 2 : ℝ)
  have hdu : DifferentiableAt ℝ u t :=
    (((differentiableAt_const _).add (differentiable_ptC2Curve t)).const_smul (1 / 2 : ℝ)).sub hdm
  have hnsq_ne : ‖u t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))
  have hcoef : DifferentiableAt ℝ (fun s ↦ 2 * (⟪ptT2 - m s, u s⟫_ℝ / ‖u s‖ ^ 2)) t :=
    ((((differentiableAt_const ptT2).sub hdm).inner ℝ hdu).div (hdu.norm_sq ℝ) hnsq_ne).const_mul 2
  rw [show ptB1Curve = fun s ↦
      m s + (2 * (⟪ptT2 - m s, u s⟫_ℝ / ‖u s‖ ^ 2)) • u s - (ptT2 - m s) by
    funext s; rw [ptB1Curve_def, bricardOppositeVertex_def, halfTurnPoint_def]]
  exact (hdm.add (hcoef.smul hdu)).sub ((differentiableAt_const ptT2).sub hdm)
/-- Differentiability of `ptB1Curve` at $t = 0$. -/
theorem differentiableAt_ptB1Curve_zero : DifferentiableAt ℝ ptB1Curve 0 := by
  refine differentiableAt_ptB1Curve ptC2Curve_zero_0_pos a2Disc_zero_pos ?_
  rw [ptA2Curve_zero, ptC2Curve_zero]; exact midpoint_bricard_zero_ne
/-- Trajectory $\overline{A}_2(t) = L(B_1(-t))$ in the lower Bricard copy of $\mathscr{M}(t)$. -/
noncomputable def ptA2bCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) := rotL (ptB1Curve (-t))
/-- Trajectory $\overline{B}_1(t) = L(A_2(-t))$ in the lower Bricard copy of $\mathscr{M}(t)$. -/
noncomputable def ptB1bCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) := rotL (ptA2Curve (-t))
theorem ptA2bCurve_def (t : ℝ) : ptA2bCurve t = rotL (ptB1Curve (-t)) := by rfl
theorem ptB1bCurve_def (t : ℝ) : ptB1bCurve t = rotL (ptA2Curve (-t)) := by rfl
@[simp, grind =] theorem ptA2bCurve_zero : ptA2bCurve 0 = ptA2b := by
  rw [ptA2bCurve_def, neg_zero, ptB1Curve_zero, ptA2b_def]
@[simp, grind =] theorem ptB1bCurve_zero : ptB1bCurve 0 = ptB1b := by
  rw [ptB1bCurve_def, neg_zero, ptA2Curve_zero, ptB1b_def]

private lemma hasDerivAt_rotL_comp_neg {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} (hf : HasDerivAt f v 0) :
    HasDerivAt (fun t ↦ rotL (f (-t))) (-rotL v) 0 := by
  have hf0 : HasDerivAt f v (-(0 : ℝ)) := by rwa [neg_zero]
  have hcomp : HasDerivAt (fun t ↦ f (-t)) (-v) 0 := by
    have hs := hf0.scomp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg; rwa [neg_smul, one_smul] at hs
  have hlin := rotL.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hcomp
  rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    map_neg] at hlin; exact hlin

/-- Differentiability of `ptA2bCurve` at $t = 0$. -/
theorem differentiableAt_ptA2bCurve_zero : DifferentiableAt ℝ ptA2bCurve 0 :=
  (hasDerivAt_rotL_comp_neg differentiableAt_ptB1Curve_zero.hasDerivAt).differentiableAt
/-- Differentiability of `ptB1bCurve` at $t = 0$. -/
theorem differentiableAt_ptB1bCurve_zero : DifferentiableAt ℝ ptB1bCurve 0 :=
  (hasDerivAt_rotL_comp_neg differentiableAt_ptA2Curve_zero.hasDerivAt).differentiableAt

private lemma dist_ptA2bCurve_ptB1bCurve {t : ℝ} (hcx : 0 < ptC2Curve (-t) 0)
    (hdisc : 0 ≤ a2Disc (-t))
    (hne : (1 / 2 : ℝ) • (ptT3 + ptA2Curve (-t)) ≠ (1 / 2 : ℝ) • (ptT1 + ptC2Curve (-t))) :
    dist (ptB1bCurve t) ptT4 = 10 ∧ dist (ptB1bCurve t) ptT3 = 5 ∧
    dist (ptB1bCurve t) (ptC2Curve t) = 12 ∧ dist (ptA2bCurve t) ptT2 = 5 ∧
    dist (ptA2bCurve t) (ptB1bCurve t) = 11 ∧ dist (ptA2bCurve t) ptT4 = 10 ∧
    dist (ptA2bCurve t) (ptC2Curve t) = 12 := by
  obtain ⟨haT1, haT2, haC2⟩ := dist_ptA2Curve hcx hdisc
  obtain ⟨hbT3, hbA2, hbT1, hbC2⟩ := dist_ptB1Curve hcx hdisc hne
  have hcL : rotL (ptC2Curve (-t)) = ptC2Curve t := by rw [rotL_ptC2Curve, neg_neg]
  exact ⟨by rw [ptB1bCurve_def, ← rotL_ptT1, rotL.dist_map]; exact haT1,
    by rw [ptB1bCurve_def, ← rotL_ptT2, rotL.dist_map]; exact haT2,
    by rw [ptB1bCurve_def, ← hcL, rotL.dist_map]; exact haC2,
    by rw [ptA2bCurve_def, ← rotL_ptT3, rotL.dist_map]; exact hbT3,
    by rw [ptA2bCurve_def, ptB1bCurve_def, rotL.dist_map]; exact hbA2,
    by rw [ptA2bCurve_def, ← rotL_ptT1, rotL.dist_map]; exact hbT1,
    by rw [ptA2bCurve_def, ← hcL, rotL.dist_map]; exact hbC2⟩

end VertexCurves

/-! ### 4. Deformation Families $\mathscr{M}(t)$ and $\mathscr{P}(t)$, Equivariances,
and Velocities -/

section DeformationFamilies

/-- One-parameter vertex deformation $\mathscr{M}(t)$ of the modified Steffen polyhedron
$\mathscr{M}$. -/
noncomputable def modSteffenFlex (t : ℝ) : Fin 9 → EuclideanSpace ℝ (Fin 3)
  | 0 => ptT1 | 1 => ptT2 | 2 => ptT3 | 3 => ptT4 | 4 => ptC2Curve t
  | 5 => ptA2Curve t | 6 => ptB1Curve t | 7 => ptA2bCurve t | 8 => ptB1bCurve t

theorem modSteffenFlex_def (t : ℝ) (v : Fin 9) :
    modSteffenFlex t v = match v with
      | 0 => ptT1 | 1 => ptT2 | 2 => ptT3 | 3 => ptT4 | 4 => ptC2Curve t
      | 5 => ptA2Curve t | 6 => ptB1Curve t | 7 => ptA2bCurve t | 8 => ptB1bCurve t := by rfl

@[simp, grind =] theorem modSteffenFlex_0 (t : ℝ) : modSteffenFlex t 0 = ptT1 := by rfl
@[simp, grind =] theorem modSteffenFlex_1 (t : ℝ) : modSteffenFlex t 1 = ptT2 := by rfl
@[simp, grind =] theorem modSteffenFlex_2 (t : ℝ) : modSteffenFlex t 2 = ptT3 := by rfl
@[simp, grind =] theorem modSteffenFlex_3 (t : ℝ) : modSteffenFlex t 3 = ptT4 := by rfl
@[simp, grind =] theorem modSteffenFlex_4 (t : ℝ) : modSteffenFlex t 4 = ptC2Curve t := by rfl
@[simp, grind =] theorem modSteffenFlex_5 (t : ℝ) : modSteffenFlex t 5 = ptA2Curve t := by rfl
@[simp, grind =] theorem modSteffenFlex_6 (t : ℝ) : modSteffenFlex t 6 = ptB1Curve t := by rfl
@[simp, grind =] theorem modSteffenFlex_7 (t : ℝ) : modSteffenFlex t 7 = ptA2bCurve t := by rfl
@[simp, grind =] theorem modSteffenFlex_8 (t : ℝ) : modSteffenFlex t 8 = ptB1bCurve t := by rfl

/-- Initial condition $\mathscr{M}(0) = \mathscr{M}$. -/
theorem modSteffenFlex_zero : modSteffenFlex 0 = modSteffenPos := by ext v i; fin_cases v <;> simp

/-- Pointwise initial condition $\mathscr{M}(0)(v) = \mathscr{M}(v)$. -/
theorem modSteffenFlex_zero_apply (v : Fin 9) : modSteffenFlex 0 v = modSteffenPos v :=
  congrFun modSteffenFlex_zero v

/-- Special $K$-invariant one-parameter vertex deformation $\mathscr{P}(t)$ of polyhedron
$\mathscr{P}$. -/
noncomputable def polyPFlex (t : ℝ) (v : Fin 26) : EuclideanSpace ℝ (Fin 3) :=
  (rotK^[(polyPSource v).1]) (modSteffenFlex t (polyPSource v).2)

theorem polyPFlex_def (t : ℝ) (v : Fin 26) :
    polyPFlex t v = (rotK^[(polyPSource v).1]) (modSteffenFlex t (polyPSource v).2) := by rfl

@[simp, grind =] theorem polyPFlex_0 (t : ℝ) : polyPFlex t 0 = ptT1 := by rfl
@[simp, grind =] theorem polyPFlex_1 (t : ℝ) : polyPFlex t 1 = ptT2 := by rfl
@[simp, grind =] theorem polyPFlex_2 (t : ℝ) : polyPFlex t 2 = ptT3 := by rfl
@[simp, grind =] theorem polyPFlex_3 (t : ℝ) : polyPFlex t 3 = ptT4 := by rfl
@[simp, grind =] theorem polyPFlex_4 (t : ℝ) : polyPFlex t 4 = ptC2Curve t := by rfl
@[simp, grind =] theorem polyPFlex_5 (t : ℝ) : polyPFlex t 5 = ptA2Curve t := by rfl
@[simp, grind =] theorem polyPFlex_6 (t : ℝ) : polyPFlex t 6 = ptB1Curve t := by rfl
@[simp, grind =] theorem polyPFlex_7 (t : ℝ) : polyPFlex t 7 = ptA2bCurve t := by rfl
@[simp, grind =] theorem polyPFlex_8 (t : ℝ) : polyPFlex t 8 = ptB1bCurve t := by rfl
@[simp, grind =] theorem polyPFlex_9 (t : ℝ) : polyPFlex t 9 = rotK ptT2 := by rfl
@[simp, grind =] theorem polyPFlex_10 (t : ℝ) : polyPFlex t 10 = rotK (ptC2Curve t) := by rfl
@[simp, grind =] theorem polyPFlex_11 (t : ℝ) : polyPFlex t 11 = rotK (ptA2Curve t) := by rfl
@[simp, grind =] theorem polyPFlex_12 (t : ℝ) : polyPFlex t 12 = rotK (ptB1Curve t) := by rfl
@[simp, grind =] theorem polyPFlex_13 (t : ℝ) : polyPFlex t 13 = rotK (ptA2bCurve t) := by rfl
@[simp, grind =] theorem polyPFlex_14 (t : ℝ) : polyPFlex t 14 = rotK (ptB1bCurve t) := by rfl
@[simp, grind =] theorem polyPFlex_15 (t : ℝ) : polyPFlex t 15 = rotK (rotK ptT2) := by rfl
@[simp, grind =] theorem polyPFlex_16 (t : ℝ) : polyPFlex t 16 = rotK (rotK (ptC2Curve t)) := by rfl
@[simp, grind =] theorem polyPFlex_17 (t : ℝ) : polyPFlex t 17 = rotK (rotK (ptA2Curve t)) := by rfl
@[simp, grind =] theorem polyPFlex_18 (t : ℝ) : polyPFlex t 18 = rotK (rotK (ptB1Curve t)) := by rfl
@[simp, grind =] theorem polyPFlex_19 (t : ℝ) :
    polyPFlex t 19 = rotK (rotK (ptA2bCurve t)) := by rfl
@[simp, grind =] theorem polyPFlex_20 (t : ℝ) :
    polyPFlex t 20 = rotK (rotK (ptB1bCurve t)) := by rfl
@[simp, grind =] theorem polyPFlex_21 (t : ℝ) :
    polyPFlex t 21 = rotK (rotK (rotK (ptC2Curve t))) := by rfl
@[simp, grind =] theorem polyPFlex_22 (t : ℝ) :
    polyPFlex t 22 = rotK (rotK (rotK (ptA2Curve t))) := by rfl
@[simp, grind =] theorem polyPFlex_23 (t : ℝ) :
    polyPFlex t 23 = rotK (rotK (rotK (ptB1Curve t))) := by rfl
@[simp, grind =] theorem polyPFlex_24 (t : ℝ) :
    polyPFlex t 24 = rotK (rotK (rotK (ptA2bCurve t))) := by rfl
@[simp, grind =] theorem polyPFlex_25 (t : ℝ) :
    polyPFlex t 25 = rotK (rotK (rotK (ptB1bCurve t))) := by rfl

/-- Initial condition of the special flex: $\mathscr{P}(0) = \mathscr{P}$. -/
theorem polyPFlex_zero : polyPFlex 0 = polyPPos := by ext v i; fin_cases v <;> simp
/-- Pointwise initial condition $\mathscr{P}(0)(v) = \mathscr{P}(v)$. -/
theorem polyPFlex_zero_apply (v : Fin 26) : polyPFlex 0 v = polyPPos v :=
  congrFun polyPFlex_zero v
/-- Restriction of $\mathscr{P}(t)$ to the base copy $\mathscr{M}$ recovers $\mathscr{M}(t)$. -/
theorem polyPFlex_modSteffen (t : ℝ) (v : Fin 9) :
    polyPFlex t (modSteffenToPolyP v) = modSteffenFlex t v := by fin_cases v <;> rfl

/-- Half-turn equivariance of $\mathscr{M}(t)$:
$L(\mathscr{M}(t)(v)) = \mathscr{M}(-t)(L_{\mathrm{idx}}(v))$. -/
@[simp, grind =] theorem rotL_modSteffenFlex (t : ℝ) (v : Fin 9) :
    rotL (modSteffenFlex t v) = modSteffenFlex (-t) (modSteffenLIdx v) := by
  have hv : (v, modSteffenLIdx v) ∈ ([(0, 3), (1, 2), (2, 1), (3, 0), (4, 4), (5, 8),
      (6, 7), (7, 6), (8, 5)] : List (Fin 9 × Fin 9)) := by revert v; decide
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv
  rcases hv with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> (rw [h]; simp [ptA2bCurve_def, ptB1bCurve_def])

/-- $90^{\circ}$-rotation equivariance of $\mathscr{P}(t)$:
$K(\mathscr{P}(t)(v)) = \mathscr{P}(t)(K_{\mathrm{idx}}(v))$. -/
@[simp, grind =] theorem rotK_polyPFlex (t : ℝ) (v : Fin 26) :
    rotK (polyPFlex t v) = polyPFlex t (rotKIdx v) := by
  have hv : (v, rotKIdx v) ∈ ([(0, 0), (1, 9), (2, 1), (3, 3), (4, 10), (5, 11), (6, 12),
      (7, 13), (8, 14), (9, 15), (10, 16), (11, 17), (12, 18), (13, 19), (14, 20), (15, 2),
      (16, 21), (17, 22), (18, 23), (19, 24), (20, 25), (21, 4), (22, 5), (23, 6), (24, 7),
      (25, 8)] : List (Fin 26 × Fin 26)) := by revert v; decide
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv
  rcases hv with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> (rw [h]; simp)

/-- Iterated $K$-equivariance of $\mathscr{P}(t)$. -/
theorem rotK_iter_polyPFlex (k : ℕ) (t : ℝ) (v : Fin 26) :
    (rotK^[k]) (polyPFlex t v) = polyPFlex t ((rotKIdx^[k]) v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, rotK_polyPFlex]

/-- Half-turn equivariance of $\mathscr{P}(t)$:
$L(\mathscr{P}(t)(v)) = \mathscr{P}(-t)(L_{\mathrm{idx}}(v))$. -/
@[simp, grind =] theorem rotL_polyPFlex (t : ℝ) (v : Fin 26) :
    rotL (polyPFlex t v) = polyPFlex (-t) (rotLIdx v) := by
  have hv : (v, rotLIdx v) ∈ ([(0, 3), (1, 2), (2, 1), (3, 0), (4, 4), (5, 8), (6, 7),
      (7, 6), (8, 5), (9, 15), (10, 21), (11, 25), (12, 24), (13, 23), (14, 22), (15, 9),
      (16, 16), (17, 20), (18, 19), (19, 18), (20, 17), (21, 10), (22, 14), (23, 13), (24, 12),
      (25, 11)] : List (Fin 26 × Fin 26)) := by revert v; decide
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv
  rcases hv with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    (rw [h]; simp [rotL_rotK, rotK_symm_eq_pow_three, ptA2bCurve_def, ptB1bCurve_def])

private lemma polyhedronSet_comp_equiv {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) (p : V → EuclideanSpace ℝ (Fin 3)) (e : V ≃ V)
    (hK : K.toPreAbstractSimplicialComplex.map e = K.toPreAbstractSimplicialComplex) :
    polyhedronSet K (p ∘ e) = polyhedronSet K p := by
  let fSimp := PreAbstractSimplicialComplex.SimplicialMap.ofMapLE e hK.le
  have hmap_inv : K.toPreAbstractSimplicialComplex.map e.symm ≤
      K.toPreAbstractSimplicialComplex := by
    have heq : K.toPreAbstractSimplicialComplex.map e.symm = K.toPreAbstractSimplicialComplex := by
      rw [← hK, PreAbstractSimplicialComplex.map_map]; nth_rw 1 [hK]
      rw [show (e.symm : V → V) ∘ e = id from funext e.symm_apply_apply,
        PreAbstractSimplicialComplex.map_id]
    exact heq.le
  let gSimp := PreAbstractSimplicialComplex.SimplicialMap.ofMapLE e.symm hmap_inv
  have hreal_f (x : K.Realization) : realizeMap K p (fSimp.realizationMap x) =
      realizeMap K (p ∘ e) x := by
    rw [realizeMap_def, realizeMap_def,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      Finsupp.sum_mapDomain_index (fun v ↦ zero_smul ℝ (p v)) (fun v c₁ c₂ ↦ add_smul c₁ c₂ (p v))]
    congr 1; ext v c; simp [fSimp]
  have hreal_g (x : K.Realization) : fSimp.realizationMap (gSimp.realizationMap x) = x := by
    apply Subtype.ext
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE,
      PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE, ← Finsupp.mapDomain_comp,
      show (e : V → V) ∘ e.symm = id from funext e.apply_symm_apply, Finsupp.mapDomain_id]
  ext y; simp only [mem_polyhedronSet_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨fSimp.realizationMap x, (hreal_f x).trans hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨gSimp.realizationMap x, by rw [← hx, ← hreal_f, hreal_g]⟩⟩

/-- Surface-level $L$-equivariance of $\mathscr{M}(t)$: $L(\mathscr{M}(t)) = \mathscr{M}(-t)$. -/
theorem rotL_image_modSteffenFlex (t : ℝ) :
    rotL '' polyhedronSet modSteffenComplex (modSteffenFlex t) =
      polyhedronSet modSteffenComplex (modSteffenFlex (-t)) := by
  have hcomp : (rotL : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ∘ modSteffenFlex t =
      modSteffenFlex (-t) ∘ modSteffenLIdx := funext (rotL_modSteffenFlex t)
  have himg := image_polyhedronSet_affineIsometryEquiv modSteffenComplex (modSteffenFlex t)
    rotL.toAffineIsometryEquiv
  change rotL '' polyhedronSet modSteffenComplex (modSteffenFlex t) =
    polyhedronSet modSteffenComplex ((rotL : _ → _) ∘ modSteffenFlex t) at himg
  rw [himg, hcomp]
  exact polyhedronSet_comp_equiv modSteffenComplex (modSteffenFlex (-t)) modSteffenLIdx
    map_modSteffenComplex_modSteffenLIdx

/-- Rotational symmetry of the special flex: for every $t \in \mathbb{R}$, the realized polyhedron
$\mathscr{P}(t)$ is invariant under the $90^{\circ}$ rotation $K$. -/
theorem rotK_polyPFlex_invariant (t : ℝ) :
    rotK '' polyhedronSet polyPComplex (polyPFlex t) =
      polyhedronSet polyPComplex (polyPFlex t) :=
  image_polyhedronSet_of_equiv polyPComplex (polyPFlex t) rotKIdx map_polyPComplex_rotKIdx rotK
    (rotK_polyPFlex t)

/-- At $t = 0$, the velocity of $C_2(t) = \mathscr{P}(t)(4)$ equals $(0, 0, 1)$. -/
theorem hasDerivAt_polyPFlex_C2_zero :
    HasDerivAt (fun t ↦ polyPFlex t 4) !₂[0, 0, 1] 0 := by
  simpa only [polyPFlex_4] using hasDerivAt_ptC2Curve_zero
/-- At $t = 0$, the velocity of $C_2(t) = \mathscr{M}(t)(4)$ equals $(0, 0, 1)$. -/
theorem hasDerivAt_modSteffenFlex_C2_zero :
    HasDerivAt (fun t ↦ modSteffenFlex t 4) !₂[0, 0, 1] 0 := by
  simpa only [modSteffenFlex_4] using hasDerivAt_ptC2Curve_zero

/-- Differentiability at $t = 0$ of every vertex trajectory of $\mathscr{M}(t)$. -/
theorem differentiableAt_modSteffenFlex_zero (v : Fin 9) :
    DifferentiableAt ℝ (fun t ↦ modSteffenFlex t v) 0 := by
  fin_cases v <;> first
    | exact differentiableAt_const _ | exact differentiable_ptC2Curve 0
    | exact differentiableAt_ptA2Curve_zero | exact differentiableAt_ptB1Curve_zero
    | exact differentiableAt_ptA2bCurve_zero | exact differentiableAt_ptB1bCurve_zero

private lemma differentiableAt_rotK_iter (k : ℕ) {f : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}
    (hf : DifferentiableAt ℝ f t₀) : DifferentiableAt ℝ (fun t ↦ (rotK^[k]) (f t)) t₀ := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [show (fun t ↦ (rotK^[k + 1]) (f t)) = fun t ↦ rotK ((rotK^[k]) (f t)) from
      funext fun t ↦ Function.iterate_succ_apply' _ k (f t)]
    exact rotK.toContinuousLinearEquiv.differentiableAt.comp t₀ ih

/-- Differentiability at $t = 0$ of every vertex trajectory of $\mathscr{P}(t)$. -/
theorem differentiableAt_polyPFlex_zero (v : Fin 26) :
    DifferentiableAt ℝ (fun t ↦ polyPFlex t v) 0 :=
  differentiableAt_rotK_iter _ (differentiableAt_modSteffenFlex_zero _)

/-- Each of the $6$ stationary vertices $T_1, T_2, T_3, T_4, T'_2, T''_2$ (`0, 1, 2, 3, 9, 15`) of
$\mathscr{P}(t)$ has velocity $0$ at $t = 0$. -/
theorem hasDerivAt_polyPFlex_fixed_zero {v : Fin 26}
    (hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 9 ∨ v = 15) :
    HasDerivAt (fun t ↦ polyPFlex t v) 0 0 := by
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simpa only [polyPFlex_0, polyPFlex_1, polyPFlex_2, polyPFlex_3, polyPFlex_9, polyPFlex_15]
      using hasDerivAt_const (0 : ℝ) _

/-- Velocity transformation under $K$ at $t = 0$: if $\mathscr{P}(t)(v)$ has velocity $w$ at
$t = 0$, then $\mathscr{P}(t)(K_{\mathrm{idx}}(v))$ has velocity $K(w)$ at $t = 0$. -/
theorem hasDerivAt_polyPFlex_rotKIdx_zero {v : Fin 26} {w : EuclideanSpace ℝ (Fin 3)}
    (hw : HasDerivAt (fun t ↦ polyPFlex t v) w 0) :
    HasDerivAt (fun t ↦ polyPFlex t (rotKIdx v)) (rotK w) 0 := by
  rw [show (fun t ↦ polyPFlex t (rotKIdx v)) = fun t ↦ rotK (polyPFlex t v) from
    funext fun t ↦ (rotK_polyPFlex t v).symm]
  have hlin := rotK.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hw
  rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hlin
  exact hlin

/-- Velocity anti-equivariance under $L$ at $t = 0$: if $\mathscr{P}(t)(v)$ has velocity $w$ at
$t = 0$, then $\mathscr{P}(t)(L_{\mathrm{idx}}(v))$ has velocity $-L(w)$ at $t = 0$. -/
theorem hasDerivAt_polyPFlex_rotLIdx_zero {v : Fin 26} {w : EuclideanSpace ℝ (Fin 3)}
    (hw : HasDerivAt (fun t ↦ polyPFlex t v) w 0) :
    HasDerivAt (fun t ↦ polyPFlex t (rotLIdx v)) (-rotL w) 0 := by
  rw [show (fun t ↦ polyPFlex t (rotLIdx v)) = fun t ↦ rotL (polyPFlex (-t) v) from
    funext fun t ↦ by rw [rotL_polyPFlex, neg_neg]]
  exact hasDerivAt_rotL_comp_neg hw
end DeformationFamilies

/-! ### 5. Open Flex Radius `flexRadius`, Spatial Flexibility, and Lemmas 3 & 4 -/

section OpenFlexRadius

private def maxDiffSq (a₀ b₀ a₁ b₁ : ℤ) : ℤ := max ((b₀ - a₁) ^ 2) ((b₁ - a₀) ^ 2)

private lemma dist_sq_le_box_sum {p q : EuclideanSpace ℝ (Fin 3)} {lo₀ hi₀ lo₁ hi₁ : Fin 3 → ℤ}
    (hp : ∀ i, (lo₀ i : ℝ) ≤ 1000 * p i ∧ 1000 * p i ≤ (hi₀ i : ℝ))
    (hq : ∀ i, (lo₁ i : ℝ) ≤ 1000 * q i ∧ 1000 * q i ≤ (hi₁ i : ℝ)) :
    1000000 * dist p q ^ 2 ≤ ((maxDiffSq (lo₀ 0) (hi₀ 0) (lo₁ 0) (hi₁ 0) +
      maxDiffSq (lo₀ 1) (hi₀ 1) (lo₁ 1) (hi₁ 1) +
      maxDiffSq (lo₀ 2) (hi₀ 2) (lo₁ 2) (hi₁ 2) : ℤ) : ℝ) := by
  have hcoord : ∀ i : Fin 3,
      (1000 * p i - 1000 * q i) ^ 2 ≤ (maxDiffSq (lo₀ i) (hi₀ i) (lo₁ i) (hi₁ i) : ℝ) := fun i ↦ by
    obtain ⟨hp0, hp1⟩ := hp i; obtain ⟨hq0, hq1⟩ := hq i
    rw [maxDiffSq, Int.cast_max, Int.cast_pow, Int.cast_pow, Int.cast_sub, Int.cast_sub]
    rcases le_total 0 (1000 * p i - 1000 * q i) with hnn | hnp
    · exact (sq_le_sq.mpr (by rw [abs_of_nonneg hnn, abs_of_nonneg (by linarith)]; linarith)).trans
        (le_max_left _ _)
    · exact (sq_le_sq.mpr (by rw [abs_of_nonpos hnp, abs_of_nonneg (by linarith)]; linarith)).trans
        (le_max_right _ _)
  have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
  push_cast; rw [dist_sq_eq_three_coords]
  linarith [show 1000000 * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2) =
    (1000 * p 0 - 1000 * q 0) ^ 2 + (1000 * p 1 - 1000 * q 1) ^ 2 +
      (1000 * p 2 - 1000 * q 2) ^ 2 by ring]

private def boxDistSum (a b : Fin 9) : ℤ :=
  ∑ i : Fin 3, maxDiffSq (modSteffenBoxLo a i) (modSteffenBoxHi a i)
    (modSteffenBoxLo b i) (modSteffenBoxHi b i)

private lemma modSteffenPos_dist_lt_18 (u v : Fin 9)
    (h03 : (u, v) ≠ (0, 3)) (h30 : (u, v) ≠ (3, 0)) :
    dist (modSteffenPos u) (modSteffenPos v) < 18 := by
  have hcheck : ∀ a b : Fin 9, (a, b) ≠ (0, 3) → (a, b) ≠ (3, 0) →
      boxDistSum a b < 324000000 := by decide
  have hle := dist_sq_le_box_sum (modSteffenPos_mem_box u) (modSteffenPos_mem_box v)
  have hltR : ((boxDistSum u v : ℤ) : ℝ) < 324000000 := by exact_mod_cast hcheck u v h03 h30
  rw [boxDistSum, Fin.sum_univ_three] at hltR
  nlinarith [dist_nonneg (x := modSteffenPos u) (y := modSteffenPos v)]

private def boxNormSum (a : Fin 9) : ℤ :=
  ∑ i : Fin 3, maxDiffSq (modSteffenBoxLo a i) (modSteffenBoxHi a i) 0 0

private lemma modSteffenPos_norm_lt_11 (v : Fin 9) (hv : v ≠ 4) : ‖modSteffenPos v‖ < 11 := by
  have hcheck : ∀ a : Fin 9, a ≠ 4 → boxNormSum a < 121000000 := by decide
  have hle := dist_sq_le_box_sum (q := 0) (lo₁ := fun _ ↦ 0) (hi₁ := fun _ ↦ 0)
    (modSteffenPos_mem_box v) (fun _ ↦ by simp)
  rw [dist_zero_right] at hle
  have hltR : ((boxNormSum v : ℤ) : ℝ) < 121000000 := by exact_mod_cast hcheck v hv
  rw [boxNormSum, Fin.sum_univ_three] at hltR; nlinarith [norm_nonneg (modSteffenPos v)]

private def IsAdmissibleFlexParam (t : ℝ) : Prop :=
  |t| < 1 ∧ 0 < ptC2Curve t 0 ∧ 0 < ptC2Curve (-t) 0 ∧ 0 < a2Disc t ∧ 0 < a2Disc (-t) ∧
  (1 / 2 : ℝ) • (ptT3 + ptA2Curve t) ≠ (1 / 2 : ℝ) • (ptT1 + ptC2Curve t) ∧
  (1 / 2 : ℝ) • (ptT3 + ptA2Curve (-t)) ≠ (1 / 2 : ℝ) • (ptT1 + ptC2Curve (-t)) ∧
  HasNoSelfIntersections modSteffenComplex (modSteffenFlex t) ∧
  HasNoSelfIntersections polyPComplex (polyPFlex t) ∧
  (∀ u v : Fin 9, (u, v) ≠ (0, 3) → (u, v) ≠ (3, 0) →
    dist (modSteffenFlex t u) (modSteffenFlex t v) ≤ 18) ∧
  (∀ v : Fin 9, v ≠ 4 → ‖modSteffenFlex t v‖ ≤ 11)

private lemma exists_admissible_flexRadius :
    ∃ r > 0, ∀ t : ℝ, |t| < r → IsAdmissibleFlexParam t := by
  have hev_abs : ∀ᶠ t : ℝ in nhds 0, |t| < 1 :=
    Filter.mem_of_superset (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
      fun t ht ↦ abs_lt.mpr ht
  have hc_neg : ContinuousAt (fun t : ℝ ↦ -t) 0 := continuousAt_id.neg
  have hev_cx : ∀ᶠ t : ℝ in nhds 0, 0 < ptC2Curve t 0 :=
    continuousAt_const.eventually_lt (differentiable_a2Disc_aux.1 0).continuousAt
      ptC2Curve_zero_0_pos
  have hev_disc : ∀ᶠ t : ℝ in nhds 0, 0 < a2Disc t :=
    continuousAt_const.eventually_lt
      (differentiableAt_a2Coeffs ptC2Curve_zero_0_pos).2.2.2.2.continuousAt a2Disc_zero_pos
  have hmid_cont : ContinuousAt
      (fun t : ℝ ↦ (1 / 2 : ℝ) • (ptT3 + ptA2Curve t) - (1 / 2 : ℝ) • (ptT1 + ptC2Curve t)) 0 :=
    (((continuousAt_const.add differentiableAt_ptA2Curve_zero.continuousAt).const_smul
      (1 / 2 : ℝ)).sub
      ((continuousAt_const.add (differentiable_ptC2Curve 0).continuousAt).const_smul (1 / 2 : ℝ)))
  have hev_mid : ∀ᶠ t : ℝ in nhds 0,
      (1 / 2 : ℝ) • (ptT3 + ptA2Curve t) ≠ (1 / 2 : ℝ) • (ptT1 + ptC2Curve t) :=
    (hmid_cont.eventually_ne (by
      rw [ptA2Curve_zero, ptC2Curve_zero]; exact sub_ne_zero.mpr midpoint_bricard_zero_ne)).mono
      fun _ h ↦ sub_ne_zero.mp h
  have hev_emb_M : ∀ᶠ t : ℝ in nhds 0,
      HasNoSelfIntersections modSteffenComplex (modSteffenFlex t) :=
    (continuousAt_pi.mpr fun v ↦ (differentiableAt_modSteffenFlex_zero v).continuousAt).eventually
      (modSteffenFlex_zero.symm ▸ eventually_hasNoSelfIntersections_modSteffen)
  have hev_emb_P : ∀ᶠ t : ℝ in nhds 0, HasNoSelfIntersections polyPComplex (polyPFlex t) :=
    (continuousAt_pi.mpr fun v ↦ (differentiableAt_polyPFlex_zero v).continuousAt).eventually
      (polyPFlex_zero.symm ▸ eventually_hasNoSelfIntersections_polyP)
  have hev_dist : ∀ᶠ t : ℝ in nhds 0, ∀ u v : Fin 9, (u, v) ≠ (0, 3) → (u, v) ≠ (3, 0) →
      dist (modSteffenFlex t u) (modSteffenFlex t v) ≤ 18 := by
    refine eventually_all.mpr fun u ↦ eventually_all.mpr fun v ↦ ?_
    by_cases huv : (u, v) ≠ (0, 3) ∧ (u, v) ≠ (3, 0)
    · have hlt : ‖modSteffenFlex 0 u - modSteffenFlex 0 v‖ < 18 := by
        rw [← dist_eq_norm, modSteffenFlex_zero_apply, modSteffenFlex_zero_apply]
        exact modSteffenPos_dist_lt_18 u v huv.1 huv.2
      exact ((((differentiableAt_modSteffenFlex_zero u).continuousAt.sub
        (differentiableAt_modSteffenFlex_zero v).continuousAt).norm.eventually_lt
        continuousAt_const hlt)).mono fun _ h _ _ ↦ by rw [dist_eq_norm]; exact h.le
    · exact Filter.Eventually.of_forall fun _ h1 h2 ↦ absurd ⟨h1, h2⟩ huv
  have hev_norm : ∀ᶠ t : ℝ in nhds 0, ∀ v : Fin 9, v ≠ 4 → ‖modSteffenFlex t v‖ ≤ 11 := by
    refine eventually_all.mpr fun v ↦ ?_
    by_cases hv : v ≠ 4
    · have hlt : ‖modSteffenFlex 0 v‖ < 11 := by
        rw [modSteffenFlex_zero_apply]; exact modSteffenPos_norm_lt_11 v hv
      exact ((differentiableAt_modSteffenFlex_zero v).continuousAt.norm.eventually_lt
        continuousAt_const hlt).mono fun _ h _ ↦ h.le
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hv
  have hall : ∀ᶠ t : ℝ in nhds 0, IsAdmissibleFlexParam t :=
    hev_abs.and (hev_cx.and ((hc_neg.eventually (by simpa only [neg_zero] using hev_cx)).and
      (hev_disc.and ((hc_neg.eventually (by simpa only [neg_zero] using hev_disc)).and
        (hev_mid.and ((hc_neg.eventually (by simpa only [neg_zero] using hev_mid)).and
          (hev_emb_M.and (hev_emb_P.and (hev_dist.and hev_norm)))))))))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp hall
  exact ⟨r, hr_pos, fun t ht ↦ hr_ball (by rwa [Real.dist_0_eq_abs])⟩

/-- Certified positive parameter radius $\beta = \mathrm{flexRadius} > 0$ on $(-\beta, \beta)$ for
which $\mathscr{M}(t)$ and $\mathscr{P}(t)$ remain smooth, preserve edge lengths, and embed. -/
noncomputable def flexRadius : ℝ := exists_admissible_flexRadius.choose
/-- Strict positivity of `flexRadius`. -/
theorem flexRadius_pos : 0 < flexRadius := exists_admissible_flexRadius.choose_spec.1
private lemma admissible_of_abs_lt {t : ℝ} (ht : |t| < flexRadius) : IsAdmissibleFlexParam t :=
  exists_admissible_flexRadius.choose_spec.2 t ht
/-- For $|t| < \mathrm{flexRadius}$, $\mathscr{M}(t)$ has no self-intersections. -/
theorem hasNoSelfIntersections_modSteffenFlex {t : ℝ} (ht : |t| < flexRadius) :
    HasNoSelfIntersections modSteffenComplex (modSteffenFlex t) :=
  (admissible_of_abs_lt ht).2.2.2.2.2.2.2.1
/-- For $|t| < \mathrm{flexRadius}$, $\mathscr{P}(t)$ has no self-intersections. -/
theorem hasNoSelfIntersections_polyPFlex {t : ℝ} (ht : |t| < flexRadius) :
    HasNoSelfIntersections polyPComplex (polyPFlex t) :=
  (admissible_of_abs_lt ht).2.2.2.2.2.2.2.2.1

private lemma continuousAt_modSteffenFlex {t : ℝ} (ht : |t| < flexRadius) (v : Fin 9) :
    ContinuousAt (fun s ↦ modSteffenFlex s v) t := by
  rcases admissible_of_abs_lt ht with ⟨_, hcx, hcxn, hd, hdn, hmid, hmidn, _⟩
  fin_cases v <;> first
    | exact continuousAt_const | exact continuous_ptC2Curve.continuousAt
    | exact (differentiableAt_ptA2Curve hcx hd).continuousAt
    | exact (differentiableAt_ptB1Curve hcx hd hmid).continuousAt
    | exact rotL.continuous.continuousAt.comp
        ((differentiableAt_ptB1Curve hcxn hdn hmidn).continuousAt.comp continuousAt_id.neg)
    | exact rotL.continuous.continuousAt.comp
        ((differentiableAt_ptA2Curve hcxn hdn).continuousAt.comp continuousAt_id.neg)
private lemma continuousAt_polyPFlex {t : ℝ} (ht : |t| < flexRadius) (v : Fin 26) :
    ContinuousAt (fun s ↦ polyPFlex s v) t :=
  (rotK.continuous.iterate (polyPSource v).1).continuousAt.comp
    (continuousAt_modSteffenFlex ht (polyPSource v).2)

/-- For $|t| < \mathrm{flexRadius}$, $\mathscr{M}(t)$ preserves the distance between every pair of
vertices spanning a simplex in `modSteffenComplex`. -/
theorem dist_modSteffenFlex_eq_of_mem {t : ℝ} (ht : |t| < flexRadius) {u v : Fin 9}
    (huv : ({u, v} : Finset (Fin 9)) ∈ modSteffenComplex) :
    dist (modSteffenFlex t u) (modSteffenFlex t v) = dist (modSteffenPos u) (modSteffenPos v) := by
  rcases eq_or_ne u v with rfl | hne
  · simp
  · have hedge : ({u, v} : Finset (Fin 9)) ∈ modSteffenEdges := by
      rw [modSteffenEdges_def, mem_edgesOfTriangles_iff]
      exact ⟨Finset.card_pair hne, (mem_complexOfTriangles_iff.mp huv).2⟩
    obtain ⟨a, b, c, d, habcd, heq⟩ := exists_mem_modSteffenEdgeData_of_mem_modSteffenEdges hedge
    have hu : u ∈ ({a, b} : Finset (Fin 9)) := heq ▸ Finset.mem_insert_self u {v}
    have hv : v ∈ ({a, b} : Finset (Fin 9)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    suffices hd : dist (modSteffenFlex t a) (modSteffenFlex t b) =
        dist (modSteffenPos a) (modSteffenPos b) by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl hne
      · exact hd
      · rw [dist_comm (modSteffenFlex t u), dist_comm (modSteffenPos u)]; exact hd
      · exact absurd rfl hne
    rcases admissible_of_abs_lt ht with ⟨_, hcx, hcxn, hd, hdn, hmid, hmidn, _⟩
    obtain ⟨haT1, haT2, haC2⟩ := dist_ptA2Curve hcx hd.le
    obtain ⟨hbT3, hbA2, hbT1, hbC2⟩ := dist_ptB1Curve hcx hd.le hmid
    obtain ⟨hbbT4, hbbT3, hbbC2, habT2, habbb, habT4, habC2⟩ :=
      dist_ptA2bCurve_ptB1bCurve hcxn hdn.le hmidn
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
    (· simp); (· simp); (· simp); (· simp [dist_comm ptT1, haT1, dist_ptA2_ptT1])
    (· simp [dist_comm ptT1, hbT1, dist_ptB1_ptT1]); (· simp)
    (· simp [dist_comm ptT2, dist_ptC2Curve_ptT2, dist_ptC2_ptT2])
    (· simp [dist_comm ptT2, haT2, dist_ptA2_ptT2])
    (· simp [dist_comm ptT2, habT2, dist_ptA2b_ptT2]); (· simp)
    (· simp [dist_comm ptT3, dist_ptC2Curve_ptT3, dist_ptC2_ptT3])
    (· simp [dist_comm ptT3, hbT3, dist_ptB1_ptT3])
    (· simp [dist_comm ptT3, hbbT3, dist_ptB1b_ptT3])
    (· simp [dist_comm ptT4, habT4, dist_ptA2b_ptT4])
    (· simp [dist_comm ptT4, hbbT4, dist_ptB1b_ptT4])
    (· simp [dist_comm (ptC2Curve t), dist_comm ptC2, haC2, dist_ptA2_ptC2])
    (· simp [dist_comm (ptC2Curve t), dist_comm ptC2, hbC2, dist_ptB1_ptC2])
    (· simp [dist_comm (ptC2Curve t), dist_comm ptC2, habC2, dist_ptA2b_ptC2])
    (· simp [dist_comm (ptC2Curve t), dist_comm ptC2, hbbC2, dist_ptB1b_ptC2])
    (· simp [dist_comm (ptA2Curve t), hbA2, dist_ptA2_ptB1]); simp [habbb, dist_ptA2b_ptB1b]

private lemma orbit_rep_sub_modSteffen {r : Finset (Fin 26)} (hr : r ∈ polyPOrbitFaceReps)
    {u v : Fin 26} (hu : u ∈ r) (hv : v ∈ r) :
    ∃ u' v' : Fin 9, u = modSteffenToPolyP u' ∧ v = modSteffenToPolyP v' ∧
      ({u', v'} : Finset (Fin 9)) ∈ modSteffenComplex := by
  have hex : ∃ r' ∈ modSteffenTriangles, r = r'.image modSteffenToPolyP := by
    rw [polyPOrbitFaceReps_def] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    (· exact ⟨{0, 1, 5}, by rw [modSteffenTriangles_def]; decide, by decide⟩)
    (· exact ⟨{0, 2, 6}, by rw [modSteffenTriangles_def]; decide, by decide⟩)
    (· exact ⟨{0, 5, 6}, by rw [modSteffenTriangles_def]; decide, by decide⟩)
    (· exact ⟨{1, 4, 5}, by rw [modSteffenTriangles_def]; decide, by decide⟩)
    (· exact ⟨{1, 4, 7}, by rw [modSteffenTriangles_def]; decide, by decide⟩)
    exact ⟨{4, 5, 6}, by rw [modSteffenTriangles_def]; decide, by decide⟩
  obtain ⟨r', hr', rfl⟩ := hex
  obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu; obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
  refine ⟨u', v', rfl, rfl, mem_complexOfTriangles_iff.mpr
    ⟨⟨u', Finset.mem_insert_self u' {v'}⟩, r', hr', fun z hz ↦ ?_⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption

/-- For $|t| < \mathrm{flexRadius}$, $\mathscr{P}(t)$ preserves the distance between every pair of
vertices spanning a simplex in `polyPComplex`. -/
theorem dist_polyPFlex_eq_of_mem {t : ℝ} (ht : |t| < flexRadius) {u v : Fin 26}
    (huv : ({u, v} : Finset (Fin 26)) ∈ polyPComplex) :
    dist (polyPFlex t u) (polyPFlex t v) = dist (polyPPos u) (polyPPos v) := by
  obtain ⟨_, τ, hτ, hsub⟩ := mem_complexOfTriangles_iff.mp huv
  have huτ : u ∈ τ := hsub (Finset.mem_insert_self u {v})
  have hvτ : v ∈ τ := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have hbase : ∀ {s : ℝ} (hs : |s| < flexRadius) {r : Finset (Fin 26)} (hr : r ∈ polyPOrbitFaceReps)
      {a b : Fin 26}, a ∈ r → b ∈ r →
      dist (polyPFlex s a) (polyPFlex s b) = dist (polyPPos a) (polyPPos b) := by
    intro s hs r hr a b ha hb; obtain ⟨a', b', rfl, rfl, hab'⟩ := orbit_rep_sub_modSteffen hr ha hb
    rw [polyPFlex_modSteffen, polyPFlex_modSteffen, polyPPos_modSteffen, polyPPos_modSteffen]
    exact dist_modSteffenFlex_eq_of_mem hs hab'
  have hisoK : ∀ (k : ℕ) (x y : EuclideanSpace ℝ (Fin 3)),
      dist ((rotK^[k]) x) ((rotK^[k]) y) = dist x y := fun k x y ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rotK.dist_map, ih]
  obtain ⟨r, hr, k, rfl | rfl⟩ := mem_polyPTriangles_iff_orbit.mp hτ
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp huτ; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hvτ
    rw [← rotK_iter_polyPFlex, ← rotK_iter_polyPFlex, ← polyPFlex_zero_apply,
      ← polyPFlex_zero_apply, ← rotK_iter_polyPFlex, ← rotK_iter_polyPFlex,
      hisoK, hisoK, polyPFlex_zero_apply, polyPFlex_zero_apply]
    exact hbase ht hr ha hb
  · obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp huτ; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hvτ; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw₂
    have hL : ∀ s : ℝ, ∀ x : Fin 26,
        polyPFlex s (rotLIdx ((rotKIdx^[k.1]) x)) = rotL ((rotK^[k.1]) (polyPFlex (-s) x)) := by
      intro s x; have h1 := rotL_polyPFlex (-s) ((rotKIdx^[k.1]) x)
      rw [neg_neg, ← rotK_iter_polyPFlex] at h1; exact h1.symm
    rw [← polyPFlex_zero_apply, ← polyPFlex_zero_apply, hL t a, hL t b, hL 0 a, hL 0 b,
      rotL.dist_map, rotL.dist_map, hisoK, hisoK, neg_zero,
      polyPFlex_zero_apply, polyPFlex_zero_apply]
    exact hbase (by rwa [abs_neg]) hr ha hb

/-- Filter-eventual form at $t = 0$ of edge-length preservation along $\mathscr{M}(t)$. -/
theorem eventually_dist_modSteffenFlex_eq {u v : Fin 9}
    (huv : ({u, v} : Finset (Fin 9)) ∈ modSteffenComplex) :
    ∀ᶠ t in nhds 0, dist (modSteffenFlex t u) (modSteffenFlex t v) =
      dist (modSteffenPos u) (modSteffenPos v) :=
  Filter.mem_of_superset (Ioo_mem_nhds (neg_lt_zero.mpr flexRadius_pos) flexRadius_pos)
    fun _ ht ↦ dist_modSteffenFlex_eq_of_mem (abs_lt.mpr ht) huv
/-- Filter-eventual form at $t = 0$ of edge-length preservation along $\mathscr{P}(t)$. -/
theorem eventually_dist_polyPFlex_eq {u v : Fin 26}
    (huv : ({u, v} : Finset (Fin 26)) ∈ polyPComplex) :
    ∀ᶠ t in nhds 0, dist (polyPFlex t u) (polyPFlex t v) = dist (polyPPos u) (polyPPos v) :=
  Filter.mem_of_superset (Ioo_mem_nhds (neg_lt_zero.mpr flexRadius_pos) flexRadius_pos)
    fun _ ht ↦ dist_polyPFlex_eq_of_mem (abs_lt.mpr ht) huv

private lemma norm_ptC2Curve_sq (t : ℝ) :
    ‖ptC2Curve t‖ ^ 2 = 100 + (33 * Real.sqrt 31 / 2) * Real.cos (t / steffenCircleRadius) := by
  rw [← dist_zero_right, dist_sq_eq_three_coords]
  simp only [ptC2Curve_def, PiLp.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  set θ := t / steffenCircleRadius; have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [mul_pow steffenCircleRadius (Real.sin θ), steffenCircleRadius_sq,
    show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
  field_simp [hs2]; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linear_combination (72 : ℝ) * Real.cos θ ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 31)

private lemma cos_div_steffenCircleRadius_lt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.cos (t / steffenCircleRadius) < 1 := by
  have hR_gt : (8 : ℝ) < steffenCircleRadius := by
    rw [steffenCircleRadius_def]; linarith [sqrt_31_bounds.1]
  have hdiv_pos : 0 < t / steffenCircleRadius := div_pos ht0 steffenCircleRadius_pos
  have hlt1 := (div_lt_one steffenCircleRadius_pos).mpr (by linarith : t < steffenCircleRadius)
  rw [← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨hdiv_pos.le, by linarith [Real.two_le_pi]⟩ hdiv_pos

private lemma not_areCongruentSurfaces_modSteffenFlex {t : ℝ} (ht : t ∈ Set.Ioo 0 flexRadius) :
    ¬ AreCongruentSurfaces (polyhedronSet modSteffenComplex modSteffenPos)
        (polyhedronSet modSteffenComplex (modSteffenFlex t)) := by
  have hadm := admissible_of_abs_lt (by rw [abs_of_pos ht.1]; exact ht.2)
  have ht1 : t < 1 := (abs_lt.mp hadm.1).2
  have hdist18 := hadm.2.2.2.2.2.2.2.2.2.1; have hnorm11 := hadm.2.2.2.2.2.2.2.2.2.2
  let q := modSteffenFlex t; let D := dist ptT1 ptT4
  have hD_gt_18 : 18 < D := by
    have hsq : (18 : ℝ) ^ 2 < D ^ 2 := by
      dsimp only [D]; rw [dist_ptT1_ptT4, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [dist_nonneg (x := ptT1) (y := ptT4)]
  have hD_all : ∀ u v : Fin 9, dist (q u) (q v) ≤ D := fun u v ↦ by
    by_cases h03 : (u, v) = (0, 3)
    · rcases Prod.mk.inj h03 with ⟨rfl, rfl⟩; dsimp only [q, D]; simp
    · by_cases h30 : (u, v) = (3, 0)
      · rcases Prod.mk.inj h30 with ⟨rfl, rfl⟩; dsimp only [q, D]; simp [dist_comm]
      · exact (hdist18 u v h03 h30).trans hD_gt_18.le
  have ht4_neg : ptT4 = -ptT1 := by rw [ptT1_def, ptT4_def]; ext i; fin_cases i <;> simp
  have hspan_point : ∀ {x y : EuclideanSpace ℝ (Fin 3)},
      x ∈ polyhedronSet modSteffenComplex q → y ∈ polyhedronSet modSteffenComplex q →
      dist x y = D → ∃ α : ℝ, -1 ≤ α ∧ α ≤ 1 ∧ x = α • ptT1 := by
    rintro x y ⟨rx, rfl⟩ hy_surf hxy
    have hy := polyhedronSet_subset_convexHull_range _ _ hy_surf
    let w : Fin 9 → ℝ := fun v ↦ rx.1 v
    have hw_nn := AbstractSimplicialComplex.Realization.nonneg modSteffenComplex rx
    have hw_sum : ∑ v : Fin 9, w v = 1 := by
      rw [← Finsupp.sum_fintype rx.1 (fun _ r ↦ r) (fun _ ↦ rfl)]
      exact AbstractSimplicialComplex.Realization.sum_eq_one modSteffenComplex rx
    have hcomb : ∑ v : Fin 9, w v • q v = realizeMap modSteffenComplex q rx := by
      rw [realizeMap_def, Finsupp.sum_fintype rx.1 _ (fun v ↦ zero_smul ℝ (q v))]
    have hy_close : ∀ u : Fin 9, u ≠ 0 → u ≠ 3 → dist (q u) y ≤ 18 := fun u hu0 hu3 ↦ by
      have hsub : Set.range q ⊆ Metric.closedBall (q u) 18 := by
        rintro _ ⟨v, rfl⟩; rw [Metric.mem_closedBall]
        exact hdist18 v u (fun h ↦ hu3 (Prod.mk.inj h).2) (fun h ↦ hu0 (Prod.mk.inj h).2)
      have hyb := convexHull_min hsub (convex_closedBall (q u) 18) hy
      rwa [Metric.mem_closedBall, dist_comm] at hyb
    have hy_all : ∀ u : Fin 9, dist (q u) y ≤ D :=
      fun u ↦ dist_le_of_mem_polyhedronSet hD_all (vertex_mem_polyhedronSet _ _ u) hy_surf
    have hsupp_sub : rx.1.support ⊆ ({0, 3} : Finset (Fin 9)) := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot; push Not at hnot
      have hwu_pos := lt_of_le_of_ne (hw_nn u) (Ne.symm (Finsupp.mem_support_iff.mp hu))
      have hy1 : (∑ v : Fin 9, w v • y) = y := by rw [← Finset.sum_smul, hw_sum, one_smul]
      have hx_sub_y : realizeMap modSteffenComplex q rx - y = ∑ v : Fin 9, w v • (q v - y) := by
        conv_lhs => rw [← hcomb, ← hy1]
        rw [← Finset.sum_sub_distrib]; simp only [smul_sub]
      have hnle : ‖realizeMap modSteffenComplex q rx - y‖ ≤ ∑ v : Fin 9, w v * ‖q v - y‖ := by
        rw [hx_sub_y]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn v)]
      have hterm_lt : ∑ v : Fin 9, w v * ‖q v - y‖ < ∑ v : Fin 9, w v * D :=
        Finset.sum_lt_sum (fun v _ ↦ mul_le_mul_of_nonneg_left
          (by rw [← dist_eq_norm]; exact hy_all v) (hw_nn v))
          ⟨u, Finset.mem_univ u, mul_lt_mul_of_pos_left
            (by rw [← dist_eq_norm]; exact (hy_close u hnot.1 hnot.2).trans_lt hD_gt_18) hwu_pos⟩
      rw [← Finset.sum_mul, hw_sum, one_mul] at hterm_lt
      rw [← dist_eq_norm, hxy] at hnle; linarith
    have hsum_03 : w 0 + w 3 = 1 := by
      have hs := Finsupp.sum_of_support_subset rx.1 hsupp_sub (fun _ r ↦ r) (fun _ _ ↦ rfl)
      rw [AbstractSimplicialComplex.Realization.sum_eq_one modSteffenComplex rx,
        Finset.sum_pair (by decide : (0 : Fin 9) ≠ 3)] at hs; exact hs.symm
    have hx_03 : realizeMap modSteffenComplex q rx = w 0 • ptT1 + w 3 • (-ptT1) := by
      have hs := Finsupp.sum_of_support_subset rx.1 hsupp_sub
        (fun v c ↦ c • q v) (fun v _ ↦ zero_smul ℝ (q v))
      rw [← realizeMap_def, Finset.sum_pair (by decide : (0 : Fin 9) ≠ 3)] at hs
      dsimp only [q] at hs; rw [hs, modSteffenFlex_0, modSteffenFlex_3, ht4_neg]
    exact ⟨w 0 - w 3, by linarith [hw_nn 0, hw_nn 3], by linarith [hw_nn 0, hw_nn 3],
      by rw [hx_03, sub_smul, smul_neg, sub_eq_add_neg]⟩
  rintro ⟨g, hg⟩
  have hmem : ∀ v : Fin 9, g (modSteffenPos v) ∈ polyhedronSet modSteffenComplex q := fun v ↦ by
    rw [← hg]; exact ⟨modSteffenPos v, vertex_mem_polyhedronSet _ _ v, rfl⟩
  have hxy_D : dist (g ptT1) (g ptT4) = D := g.dist_eq ptT1 ptT4
  obtain ⟨α, hα_lo, hα_hi, hα_eq⟩ :=
    hspan_point (by simpa using hmem 0) (by simpa using hmem 3) hxy_D
  obtain ⟨β, hβ_lo, hβ_hi, hβ_eq⟩ :=
    hspan_point (by simpa using hmem 3) (by simpa using hmem 0) (by rwa [dist_comm])
  have h2n : D = 2 * ‖ptT1‖ := by
    dsimp only [D]; rw [dist_eq_norm, ht4_neg, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have habs2 : |α - β| = 2 := mul_right_cancel₀ (by linarith : ‖ptT1‖ ≠ 0)
    (by rw [← Real.norm_eq_abs, ← norm_smul, sub_smul, ← hα_eq, ← hβ_eq, ← dist_eq_norm, hxy_D,
      h2n])
  have hsum_ab : α + β = 0 := by rcases abs_cases (α - β) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hg_sum : g ptT1 + g ptT4 = 0 := by rw [hα_eq, hβ_eq, ← add_smul, hsum_ab, zero_smul]
  have hg0 : g 0 = 0 := by
    let A := g.toRealAffineIsometryEquiv.toAffineMap
    have hlm0 : AffineMap.lineMap ptT1 ptT4 (1 / 2 : ℝ) = 0 := by
      rw [AffineMap.lineMap_apply_module, ht4_neg]; ext i; fin_cases i
      (· simp); (· simp); (simp; ring)
    have hmap := A.apply_lineMap ptT1 ptT4 (1 / 2 : ℝ)
    rw [hlm0, show (A : _ → _) = g from rfl, AffineMap.lineMap_apply_module] at hmap
    rw [hmap, show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num, ← smul_add, hg_sum, smul_zero]
  have hgC2_norm : ‖g ptC2‖ = ‖ptC2‖ := by
    rw [← dist_zero_right, ← hg0, g.dist_eq, dist_zero_right]
  have hC2_lt : ‖ptC2Curve t‖ < ‖ptC2‖ := by
    have hpos : 0 < 33 * Real.sqrt 31 / 2 := by positivity
    have hsq_lt : ‖ptC2Curve t‖ ^ 2 < ‖ptC2‖ ^ 2 := by
      rw [← ptC2Curve_zero, norm_ptC2Curve_sq t, norm_ptC2Curve_sq 0, zero_div, Real.cos_zero,
        mul_one]; nlinarith [cos_div_steffenCircleRadius_lt_one ht.1 ht1]
    nlinarith [norm_nonneg (ptC2Curve t), norm_nonneg ptC2]
  have h11_lt : (11 : ℝ) < ‖ptC2‖ := by
    have hsq : (11 : ℝ) ^ 2 < ‖ptC2‖ ^ 2 := by
      rw [← ptC2Curve_zero, norm_ptC2Curve_sq 0, zero_div, Real.cos_zero, mul_one]
      linarith [sqrt_31_bounds.1]
    nlinarith [norm_nonneg ptC2]
  let B := max (11 : ℝ) ‖ptC2Curve t‖; have hB_lt : B < ‖ptC2‖ := max_lt h11_lt hC2_lt
  have hq_sub_B : Set.range q ⊆ Metric.closedBall 0 B := by
    rintro _ ⟨v, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hv4 : v = 4
    · subst hv4; dsimp only [q]; rw [modSteffenFlex_4]; exact le_max_right _ _
    · exact (hnorm11 v hv4).trans (le_max_left _ _)
  have hb := convexHull_min hq_sub_B (convex_closedBall 0 B)
    (polyhedronSet_subset_convexHull_range _ _ (hmem 4))
  rw [Metric.mem_closedBall, dist_zero_right, modSteffenPos_4, hgC2_norm] at hb; linarith

private lemma dist_polyPPos_4_16 : dist (polyPPos 4) (polyPPos 16) = 11 + 3 * Real.sqrt 31 := by
  apply dist_eq_of_sq_eq_coords (by positivity); rw [polyPPos_4, polyPPos_16]
  simp only [rotK_apply_zero, rotK_apply_one, rotK_apply_two, ptC2_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hs2]; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

private lemma polyPSource_snd_eq_four_iff (v : Fin 26) :
    (polyPSource v).2 = 4 ↔ v = 4 ∨ v = 10 ∨ v = 16 ∨ v = 21 := by revert v; decide

private lemma c2_orbit_coords {t : ℝ} (hcx_pos : 0 < ptC2Curve t 0) {v : Fin 26}
    (hv : (polyPSource v).2 = 4) :
    |polyPFlex t v 0| = ptC2Curve t 0 ∧ |polyPFlex t v 1| = ptC2Curve t 0 ∧
      polyPFlex t v 2 = ptC2Curve t 2 := by
  have h10 : ptC2Curve t 1 = ptC2Curve t 0 := ptC2Curve_eq_01 t
  rcases (polyPSource_snd_eq_four_iff v).mp hv with rfl | rfl | rfl | rfl <;>
    simp only [polyPFlex_4, polyPFlex_10, polyPFlex_16, polyPFlex_21, rotK_apply_zero,
      rotK_apply_one, rotK_apply_two, h10, abs_neg, abs_of_pos hcx_pos, and_self]

private lemma norm_rotK_iter (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ‖(rotK^[k]) x‖ = ‖x‖ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', rotK.norm_map, ih]

private lemma not_areCongruentSurfaces_polyPFlex {t : ℝ} (ht : t ∈ Set.Ioo 0 flexRadius) :
    ¬ AreCongruentSurfaces (polyhedronSet polyPComplex polyPPos)
        (polyhedronSet polyPComplex (polyPFlex t)) := by
  have hadm := admissible_of_abs_lt (by rw [abs_of_pos ht.1]; exact ht.2)
  have ht1 : t < 1 := (abs_lt.mp hadm.1).2; have hcx_pos : 0 < ptC2Curve t 0 := hadm.2.1
  have hnorm11 := hadm.2.2.2.2.2.2.2.2.2.2
  have hcos_lt := cos_div_steffenCircleRadius_lt_one ht.1 ht1
  have h2sqrt2_cx : 2 * Real.sqrt 2 * ptC2Curve t 0 =
      11 + 3 * Real.sqrt 31 * Real.cos (t / steffenCircleRadius) := by
    simp only [ptC2Curve_def, Matrix.cons_val_zero]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs2]
  have hnorm_C2_le : ‖ptC2Curve t‖ ≤ 14 := by
    have hsq : ‖ptC2Curve t‖ ^ 2 ≤ 14 ^ 2 := by
      rw [norm_ptC2Curve_sq]; have hpos : 0 < 33 * Real.sqrt 31 / 2 := by positivity
      have hm := mul_le_of_le_one_right hpos.le (Real.cos_le_one (t / steffenCircleRadius))
      linarith [sqrt_31_bounds.2]
    nlinarith [norm_nonneg (ptC2Curve t)]
  have hnorm_polyP_le_14 : ∀ v : Fin 26, ‖polyPFlex t v‖ ≤ 14 := fun v ↦ by
    rw [polyPFlex_def, norm_rotK_iter]
    by_cases hw : (polyPSource v).2 = 4
    · rw [hw, modSteffenFlex_4]; exact hnorm_C2_le
    · exact (hnorm11 _ hw).trans (by norm_num)
  have hnorm_nonC2_le_11 : ∀ v : Fin 26, (polyPSource v).2 ≠ 4 → ‖polyPFlex t v‖ ≤ 11 :=
    fun v hv ↦ by rw [polyPFlex_def, norm_rotK_iter]; exact hnorm11 _ hv
  set c := 2 * Real.sqrt 2 * ptC2Curve t 0 with hc_def
  have hbound : ∀ u v : Fin 26, dist (polyPFlex t u) (polyPFlex t v) ≤ max 25 c := fun u v ↦ by
    by_cases hu4 : (polyPSource u).2 = 4
    · by_cases hv4 : (polyPSource v).2 = 4
      · obtain ⟨hu0, hu1, hu2⟩ := c2_orbit_coords hcx_pos hu4
        obtain ⟨hv0, hv1, hv2⟩ := c2_orbit_coords hcx_pos hv4
        have habs0 : |polyPFlex t u 0 - polyPFlex t v 0| ≤ 2 * ptC2Curve t 0 :=
          (abs_sub _ _).trans (by rw [hu0, hv0]; linarith)
        have habs1 : |polyPFlex t u 1 - polyPFlex t v 1| ≤ 2 * ptC2Curve t 0 :=
          (abs_sub _ _).trans (by rw [hu1, hv1]; linarith)
        have h2cx_nn : 0 ≤ 2 * ptC2Curve t 0 := by positivity
        have hsq0 : (polyPFlex t u 0 - polyPFlex t v 0) ^ 2 ≤ (2 * ptC2Curve t 0) ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg h2cx_nn])
        have hsq1 : (polyPFlex t u 1 - polyPFlex t v 1) ^ 2 ≤ (2 * ptC2Curve t 0) ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg h2cx_nn])
        have hdsq : dist (polyPFlex t u) (polyPFlex t v) ^ 2 ≤ c ^ 2 := by
          rw [dist_sq_eq_three_coords, hu2, hv2, sub_self, hc_def,
            show (2 * Real.sqrt 2 * ptC2Curve t 0) ^ 2 = 2 * (2 * ptC2Curve t 0) ^ 2 by
              linear_combination (4 : ℝ) * ptC2Curve t 0 ^ 2 *
                Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          linarith
        have hc_nn : 0 ≤ c := by rw [hc_def]; positivity
        exact ((sq_le_sq₀ dist_nonneg hc_nn).mp hdsq).trans (le_max_right 25 c)
      · exact (dist_le_norm_add_norm _ _).trans
          (((add_le_add (hnorm_polyP_le_14 u) (hnorm_nonC2_le_11 v hv4)).trans
            (by norm_num : (14 : ℝ) + 11 ≤ 25)).trans (le_max_left 25 c))
    · exact (dist_le_norm_add_norm _ _).trans
        (((add_le_add (hnorm_nonC2_le_11 u hu4) (hnorm_polyP_le_14 v)).trans
          (by norm_num : (11 : ℝ) + 14 ≤ 25)).trans (le_max_left 25 c))
  have hD_lt : max 25 c < dist (polyPPos 4) (polyPPos 16) := by
    rw [dist_polyPPos_4_16, h2sqrt2_cx]; refine max_lt (by linarith [sqrt_31_bounds.1]) ?_
    have hs31_pos : 0 < 3 * Real.sqrt 31 := by positivity
    linarith [mul_lt_mul_of_pos_left hcos_lt hs31_pos]
  exact not_areCongruentSurfaces_of_strict_diameter hbound hD_lt

/-- `modSteffenFlex` is a spatial flex of $\mathscr{M}$ on $[0, \mathrm{flexRadius})$. -/
theorem isSpatialFlex_modSteffenFlex :
    IsSpatialFlex modSteffenComplex modSteffenPos 0 flexRadius modSteffenFlex :=
  ⟨flexRadius_pos, modSteffenFlex_zero,
    fun v _ ht ↦
      (continuousAt_modSteffenFlex (by rw [abs_of_nonneg ht.1]; exact ht.2) v).continuousWithinAt,
    fun _ ht _ _ huv ↦
      dist_modSteffenFlex_eq_of_mem (by rw [abs_of_nonneg ht.1]; exact ht.2) huv,
    fun _ ht ↦ not_areCongruentSurfaces_modSteffenFlex ht⟩
/-- `polyPFlex` is a spatial flex of $\mathscr{P}$ on $[0, \mathrm{flexRadius})$. -/
theorem isSpatialFlex_polyPFlex :
    IsSpatialFlex polyPComplex polyPPos 0 flexRadius polyPFlex :=
  ⟨flexRadius_pos, polyPFlex_zero,
    fun v _ ht ↦
      (continuousAt_polyPFlex (by rw [abs_of_nonneg ht.1]; exact ht.2) v).continuousWithinAt,
    fun _ ht _ _ huv ↦
      dist_polyPFlex_eq_of_mem (by rw [abs_of_nonneg ht.1]; exact ht.2) huv,
    fun _ ht ↦ not_areCongruentSurfaces_polyPFlex ht⟩
/-- $\mathscr{M}$ is a flexible polyhedron in $\mathbb{R}^3$. -/
theorem isFlexiblePolyhedron_modSteffen :
    IsFlexiblePolyhedron modSteffenComplex modSteffenPos :=
  ⟨0, flexRadius, modSteffenFlex, isSpatialFlex_modSteffenFlex⟩
/-- $\mathscr{M}$ is a pure $2$-dimensional combinatorial $2$-sphere without self-intersections
(homeomorphic to $\mathbb{S}^2$) and is flexible. -/
theorem lemma3_modSteffen :
    modSteffenComplex.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2 ∧
    modSteffenComplex.toPreAbstractSimplicialComplex.IsPure 2 ∧
    HasNoSelfIntersections modSteffenComplex modSteffenPos ∧
    Nonempty (polyhedronSet modSteffenComplex modSteffenPos ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    IsFlexiblePolyhedron modSteffenComplex modSteffenPos :=
  ⟨isCombinatorialSphere_modSteffenComplex, isPure_modSteffenComplex,
    hasNoSelfIntersections_modSteffen, nonempty_homeomorph_sphere_modSteffen,
    isFlexiblePolyhedron_modSteffen⟩
/-- $\mathscr{P}$ is a flexible polyhedron in $\mathbb{R}^3$. -/
theorem isFlexiblePolyhedron_polyP :
    IsFlexiblePolyhedron polyPComplex polyPPos :=
  ⟨0, flexRadius, polyPFlex, isSpatialFlex_polyPFlex⟩
/-- $\mathscr{P}$ is a combinatorial $2$-sphere without self-intersections (homeomorphic to
$\mathbb{S}^2$) and is flexible. -/
theorem lemma4_polyP :
    polyPComplex.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2 ∧
    HasNoSelfIntersections polyPComplex polyPPos ∧
    Nonempty (polyhedronSet polyPComplex polyPPos ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    IsFlexiblePolyhedron polyPComplex polyPPos :=
  ⟨isCombinatorialSphere_polyPComplex, hasNoSelfIntersections_polyP,
    nonempty_homeomorph_sphere_polyP, isFlexiblePolyhedron_polyP⟩
end OpenFlexRadius

/-! ### 6. Diagonals and Small Diagonals -/

section ConcludingRemarks

/-- $T_2 T_3$ (`1, 2`) is a diagonal of $\mathscr{M}$. -/
theorem isDiagonal_modSteffen_T2_T3 : IsDiagonal modSteffenComplex 1 2 :=
  ⟨by decide, fun h ↦ by
    have ht := (mem_complexOfTriangles_iff.mp h).2; rw [modSteffenTriangles_def] at ht
    revert ht; decide⟩
/-- $|T_2 T_3| = 11$ along $\mathscr{M}(t)$ for all $t$. -/
theorem dist_modSteffenFlex_T2_T3 (t : ℝ) :
    dist (modSteffenFlex t 1) (modSteffenFlex t 2) = 11 := by simp [dist_ptT2_ptT3]
/-- $T_1 T_4$ (`0, 3`) is a diagonal of $\mathscr{P}$. -/
theorem isDiagonal_polyP_T1_T4 : IsDiagonal polyPComplex 0 3 :=
  ⟨by decide, fun h ↦ by
    have ht := (mem_complexOfTriangles_iff.mp h).2; rw [polyPTriangles_def] at ht
    revert ht; decide⟩
/-- $T_2 T_3$ (`1, 2`) is a diagonal of $\mathscr{P}$. -/
theorem isDiagonal_polyP_T2_T3 : IsDiagonal polyPComplex 1 2 :=
  ⟨by decide, fun h ↦ by
    have ht := (mem_complexOfTriangles_iff.mp h).2; rw [polyPTriangles_def] at ht
    revert ht; decide⟩
/-- $|T_1 T_4| = \sqrt{334}$ along $\mathscr{P}(t)$. -/
theorem dist_polyPFlex_T1_T4 (t : ℝ) :
    dist (polyPFlex t 0) (polyPFlex t 3) = Real.sqrt 334 := by simp [dist_ptT1_ptT4]
/-- $|T_2 T_3| = 11$ along $\mathscr{P}(t)$. -/
theorem dist_polyPFlex_T2_T3 (t : ℝ) :
    dist (polyPFlex t 1) (polyPFlex t 2) = 11 := by simp [dist_ptT2_ptT3]

/-- For two nondegenerate adjacent triangular faces $\{a, b, c\}, \{a, b, d\} \in K$ that are the
unique $3$-vertex faces of $K$ containing $\{a, b\}$, constancy of $|P_t(c) P_t(d)|$ on
$[\alpha, \beta)$ during an edge-preserving deformation is equivalent to constancy of the dihedral
angle of $K$ at $\{a, b\}$. -/
theorem smallDiagonal_const_iff_dihedralAngle_const {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} {p₀ : V → EuclideanSpace ℝ (Fin 3)}
    {α β : ℝ} {P : ℝ → V → EuclideanSpace ℝ (Fin 3)}
    (hαβ : α < β) (hPα : P α = p₀)
    (hdist : ∀ t ∈ Set.Ico α β, ∀ u v : V, ({u, v} : Finset V) ∈ K →
      dist (P t u) (P t v) = dist (p₀ u) (p₀ v))
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hc : c ∉ ({a, b} : Finset V)) (hd : d ∉ ({a, b} : Finset V))
    (habc : ({a, b, c} : Finset V) ∈ K) (habd : ({a, b, d} : Finset V) ∈ K)
    (huniq : ∀ τ ∈ K, τ.card = 3 → ({a, b} : Finset V) ⊆ τ → τ = {a, b, c} ∨ τ = {a, b, d})
    (haff_c : AffineIndependent ℝ ![p₀ a, p₀ b, p₀ c])
    (haff_d : AffineIndependent ℝ ![p₀ a, p₀ b, p₀ d]) :
    (∃ d₀ : ℝ, ∀ t ∈ Set.Ico α β, dist (P t c) (P t d) = d₀) ↔
      (∃ θ₀ : ℝ, ∀ t ∈ Set.Ico α β, edgeDihedralAngle K (P t) {a, b} = θ₀) := by
  have sub_m (x y : V) {τ : Finset V} (hτ : τ ∈ K)
      (hs : ∀ z, z = x ∨ z = y → z ∈ τ) : ({x, y} : Finset V) ∈ K :=
    (K.isRelLowerSet_faces hτ).2
      (fun z hz ↦ hs z (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hz))
      ⟨x, Finset.mem_insert_self x {y}⟩
  have hab_m := sub_m a b habc (by rintro _ (rfl | rfl) <;> simp)
  have hac_m := sub_m a c habc (by rintro _ (rfl | rfl) <;> simp)
  have hbc_m := sub_m b c habc (by rintro _ (rfl | rfl) <;> simp)
  have had_m := sub_m a d habd (by rintro _ (rfl | rfl) <;> simp)
  have hbd_m := sub_m b d habd (by rintro _ (rfl | rfl) <;> simp)
  have hang_eq := fun q ↦ edgeDihedralAngle_eq K q hab hcd hc hd habc habd huniq
  have hα_mem : α ∈ Set.Ico α β := Set.left_mem_Ico.mpr hαβ
  exact ⟨fun ⟨d₀, hd₀⟩ ↦ ⟨edgeDihedralAngle K p₀ {a, b}, fun t ht ↦ by
      rw [hang_eq (P t), hang_eq p₀]
      exact ((dihedralAngle_eq_iff_dist_eq (hdist t ht a b hab_m) (hdist t ht a c hac_m)
        (hdist t ht b c hbc_m) (hdist t ht a d had_m) (hdist t ht b d hbd_m) haff_c haff_d).mpr
        (by rw [← hPα, hd₀ α hα_mem, hd₀ t ht])).symm⟩,
    fun ⟨θ₀, hθ₀⟩ ↦ ⟨dist (p₀ c) (p₀ d), fun t ht ↦
      ((dihedralAngle_eq_iff_dist_eq (hdist t ht a b hab_m) (hdist t ht a c hac_m)
        (hdist t ht b c hbc_m) (hdist t ht a d had_m) (hdist t ht b d hbd_m) haff_c haff_d).mp
        (by rw [← hang_eq p₀, ← hang_eq (P t), ← hPα, hθ₀ t ht, hθ₀ α hα_mem])).symm⟩⟩
end ConcludingRemarks

end FlexibleDihedralAngles
