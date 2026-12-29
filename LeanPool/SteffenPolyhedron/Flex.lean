/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
/- Copied from https://github.com/google-deepmind/formal-papers-2025,
commit 2b76adaaed316373e74e4d8467083fc1f8d8b6c7:
  `arxiv/2508.02392/Papers/arxiv_2508_02392/Flex.lean`.
Modified for Lean Pool: module paths and the namespace `SteffenPolyhedron`. -/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Victor Alexandrov and Evgenii Volokitin, "Steffen's flexible polyhedron is embedded. A proof via
symbolic computations", arXiv:2508.02392 (v1; also J. Geom. Graph. 29, No. 1, 79-88, 2025),
https://arxiv.org/abs/2508.02392v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proof translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import LeanPool.SteffenPolyhedron.AlgorithmAndMain

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Continuous Flex of Steffen's Polyhedron and Constant Volume (`arXiv:2508.02392`)

Formalization of the one-parameter continuous flex $\{S_t\}_{t \in (-1/2, 1/2)}$ of Steffen's
polyhedron $S_0$ from Section 2 (`steffenFlexVertex`, `steffenFlex`), exact verification of all $21$
edge lengths and facewise affine independence on `[-1/2, 1/2]`, continuity, initial coincidence
$S_0 = \mathrm{steffenPolyhedron}$, diameter-based non-congruence for $t \neq 0$, the Section 1/2
theorems `steffenFlex_isFlexOf` and `steffenPolyhedron_isFlexible`, reflection symmetry
$S_{-t} \cong S_t$, and the Section 6 constant-volume identity
$\mathrm{Vol}(S_t) = 187\sqrt{83}/(6\sqrt{2})$.

## Main declarations

- `SteffenPolyhedron.steffenFlexWy`, `SteffenPolyhedron.steffenFlexWz`,
  `SteffenPolyhedron.steffenFlexD`, `SteffenPolyhedron.steffenFlexK0`,
  `SteffenPolyhedron.steffenFlexK1`, `SteffenPolyhedron.steffenFlexPolyA`,
  `SteffenPolyhedron.steffenFlexPolyB`, `SteffenPolyhedron.steffenFlexPolyC`,
  `SteffenPolyhedron.steffenFlexPolyQ`, `SteffenPolyhedron.steffenFlexRMinus`,
  `SteffenPolyhedron.steffenFlexRPlus`, `SteffenPolyhedron.steffenFlexV5`,
  `SteffenPolyhedron.steffenFlexV6`, `SteffenPolyhedron.steffenFlexVertex`,
  `SteffenPolyhedron.steffenFlex`:
  parametric vertex positions $v_1(t),\dots,v_9(t)$ and flex family $S_t$.
- `SteffenPolyhedron.steffenFlexD_bounds`,
  `SteffenPolyhedron.steffenFlexPolyA_pos`,
  `SteffenPolyhedron.steffenFlexPolyQ_pos`,
  `SteffenPolyhedron.steffenFlexVertex_eight_mem_steffenCircleGamma`,
  `SteffenPolyhedron.steffenFlexVertex_eight_orientedAngle`:
  well-definedness bounds on $[-1/2, 1/2]$ and rotation of $v_9(t)$ along $\gamma$ by angle $t$.
- `SteffenPolyhedron.dist_steffenFlexVertex_of_mem_steffenEdgePairs`,
  `SteffenPolyhedron.dist_steffenFlexVertex_eq_steffenEdgeLength`,
  `SteffenPolyhedron.steffenFlexVertex_affineIndependent_of_mem_steffenComplex`,
  `SteffenPolyhedron.steffenFlex_isPolyhedron`:
  exact edge-length invariance and facewise nondegeneracy across $[-1/2, 1/2]$.
- `SteffenPolyhedron.steffenFlexVertex_zero`,
  `SteffenPolyhedron.steffenFlex_zero`,
  `SteffenPolyhedron.continuousOn_steffenFlexVertex`,
  `SteffenPolyhedron.diam_steffenPolyhedron`,
  `SteffenPolyhedron.diam_steffenPolyhedron_lt_dist_of_pos`,
  `SteffenPolyhedron.diam_steffenPolyhedron_lt_dist_of_neg`,
  `SteffenPolyhedron.not_areCongruent_steffenFlex_of_ne_zero`,
  `SteffenPolyhedron.steffenFlex_isFlexOf`,
  `SteffenPolyhedron.steffenPolyhedron_isFlexible`:
  continuity, non-congruence, and flexibility of Steffen's polyhedron $S_0$.
- `SteffenPolyhedron.isEmbeddedPolyhedron_steffenFlex_neg_iff`,
  `SteffenPolyhedron.steffenSignedVolume_steffenFlexVertex`,
  `SteffenPolyhedron.steffenVolume_steffenFlexVertex`,
  `SteffenPolyhedron.steffenVolume_steffenFlexVertex_eq_const`:
  $\pm t$ symmetry and Section 6 Bellows-constant-volume identity along $\{S_t\}$.

## Source correspondence

- `av_steffen.tex` (`arXiv:2508.02392v1`):
  - `\label{sec1}` and `\label{sec2}` (flex definition): `steffenFlexVertex`, `steffenFlex`,
    `steffenFlexVertex_eight_orientedAngle`, `steffenFlex_isFlexOf`, `steffenPolyhedron_isFlexible`.
  - `\label{sec6}` (volume invariance along the flex): `steffenSignedVolume_steffenFlexVertex`,
    `steffenVolume_steffenFlexVertex`, `steffenVolume_steffenFlexVertex_eq_const`.

## Formalization Notes

None for the statements formalized here.
-/

namespace SteffenPolyhedron

@[expose] public section

open scoped Matrix

/-! ### Parametric Flex Equations -/

/-- Auxiliary $y$-difference `y₁ - y₉(t)` between $v_1$ and $v_9(t)$ on the hinge circle. -/
noncomputable def steffenFlexWy (t : ℝ) : ℝ :=
  -17 / 2 - (3 * Real.sqrt 31 / 2) * Real.sin t

/-- Definitional equation for `SteffenPolyhedron.steffenFlexWy`. -/
theorem steffenFlexWy_def (t : ℝ) :
    steffenFlexWy t = -17 / 2 - (3 * Real.sqrt 31 / 2) * Real.sin t := rfl

/-- Auxiliary $z$-difference `z₁ - z₉(t)` between $v_1$ and $v_9(t)$ on the hinge circle. -/
noncomputable def steffenFlexWz (t : ℝ) : ℝ :=
  Real.sqrt 166 / 2 + (3 * Real.sqrt 31 / 2) * Real.cos t

/-- Definitional equation for `SteffenPolyhedron.steffenFlexWz`. -/
theorem steffenFlexWz_def (t : ℝ) :
    steffenFlexWz t = Real.sqrt 166 / 2 + (3 * Real.sqrt 31 / 2) * Real.cos t := rfl

/-- Squared Euclidean distance `‖v₁ - v₉(t)‖² = wy(t)² + wz(t)²`. -/
noncomputable def steffenFlexD (t : ℝ) : ℝ :=
  steffenFlexWy t ^ 2 + steffenFlexWz t ^ 2

/-- Definitional equation for `SteffenPolyhedron.steffenFlexD`. -/
theorem steffenFlexD_def (t : ℝ) :
    steffenFlexD t = steffenFlexWy t ^ 2 + steffenFlexWz t ^ 2 := rfl

/-- Linear constant term `K₀(t) = 1936 + (71/2) D(t)` in the flex trilateration formula. -/
noncomputable def steffenFlexK0 (t : ℝ) : ℝ :=
  1936 + (71 / 2) * steffenFlexD t

/-- Definitional equation for `SteffenPolyhedron.steffenFlexK0`. -/
theorem steffenFlexK0_def (t : ℝ) :
    steffenFlexK0 t = 1936 + (71 / 2) * steffenFlexD t := rfl

/-- Linear $r$-coefficient `K₁(t) = 2 * ((17/2) wz(t) + (√166 / 2) wy(t))` in the $x$-coordinate
formula along the flex. -/
noncomputable def steffenFlexK1 (t : ℝ) : ℝ :=
  2 * ((17 / 2) * steffenFlexWz t + (Real.sqrt 166 / 2) * steffenFlexWy t)

/-- Definitional equation for `SteffenPolyhedron.steffenFlexK1`. -/
theorem steffenFlexK1_def (t : ℝ) :
    steffenFlexK1 t =
      2 * ((17 / 2) * steffenFlexWz t + (Real.sqrt 166 / 2) * steffenFlexWy t) := rfl

/-- Leading quadratic coefficient `A(t) = -D(t)² + 488 D(t) - 1936` for the normal-coordinate
quadratic equation. -/
noncomputable def steffenFlexPolyA (t : ℝ) : ℝ :=
  -steffenFlexD t ^ 2 + 488 * steffenFlexD t - 1936

/-- Definitional equation for `SteffenPolyhedron.steffenFlexPolyA`. -/
theorem steffenFlexPolyA_def (t : ℝ) :
    steffenFlexPolyA t = -steffenFlexD t ^ 2 + 488 * steffenFlexD t - 1936 := rfl

/-- Linear quadratic coefficient `B(t) = (3872 - 50 D(t)) K₁(t)`. -/
noncomputable def steffenFlexPolyB (t : ℝ) : ℝ :=
  (3872 - 50 * steffenFlexD t) * steffenFlexK1 t

/-- Definitional equation for `SteffenPolyhedron.steffenFlexPolyB`. -/
theorem steffenFlexPolyB_def (t : ℝ) :
    steffenFlexPolyB t = (3872 - 50 * steffenFlexD t) * steffenFlexK1 t := rfl

/-- Constant quadratic coefficient `C(t) = (1936 + 96 D(t)) (3872 - 50 D(t)) / 2`. -/
noncomputable def steffenFlexPolyC (t : ℝ) : ℝ :=
  (1936 + 96 * steffenFlexD t) * (3872 - 50 * steffenFlexD t) / 2

/-- Definitional equation for `SteffenPolyhedron.steffenFlexPolyC`. -/
theorem steffenFlexPolyC_def (t : ℝ) :
    steffenFlexPolyC t = (1936 + 96 * steffenFlexD t) * (3872 - 50 * steffenFlexD t) / 2 := rfl

/-- Reduced discriminant polynomial `Q(t) = -25 D(t)² + 13511 D(t) - 896368`, satisfying
`B(t)² - 4 A(t) C(t) = 484 D(t)² Q(t)`. -/
noncomputable def steffenFlexPolyQ (t : ℝ) : ℝ :=
  -25 * steffenFlexD t ^ 2 + 13511 * steffenFlexD t - 896368

/-- Definitional equation for `SteffenPolyhedron.steffenFlexPolyQ`. -/
theorem steffenFlexPolyQ_def (t : ℝ) :
    steffenFlexPolyQ t = -25 * steffenFlexD t ^ 2 + 13511 * steffenFlexD t - 896368 := rfl

/-- Negative-branch normal parameter `r₋(t)` selecting vertex $v_5(t)$. -/
noncomputable def steffenFlexRMinus (t : ℝ) : ℝ :=
  (-steffenFlexPolyB t - 22 * steffenFlexD t * Real.sqrt (steffenFlexPolyQ t)) /
    (2 * steffenFlexPolyA t)

/-- Definitional equation for `SteffenPolyhedron.steffenFlexRMinus`. -/
theorem steffenFlexRMinus_def (t : ℝ) :
    steffenFlexRMinus t =
      (-steffenFlexPolyB t - 22 * steffenFlexD t * Real.sqrt (steffenFlexPolyQ t)) /
        (2 * steffenFlexPolyA t) := rfl

/-- Positive-branch normal parameter `r₊(t)` selecting vertex $v_6(t)$. -/
noncomputable def steffenFlexRPlus (t : ℝ) : ℝ :=
  (-steffenFlexPolyB t + 22 * steffenFlexD t * Real.sqrt (steffenFlexPolyQ t)) /
    (2 * steffenFlexPolyA t)

/-- Definitional equation for `SteffenPolyhedron.steffenFlexRPlus`. -/
theorem steffenFlexRPlus_def (t : ℝ) :
    steffenFlexRPlus t =
      (-steffenFlexPolyB t + 22 * steffenFlexD t * Real.sqrt (steffenFlexPolyQ t)) /
        (2 * steffenFlexPolyA t) := rfl

/-- Exact position of vertex $v_5(t)$ along the flex. -/
noncomputable def steffenFlexV5 (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    -(steffenFlexK0 t + steffenFlexK1 t * steffenFlexRMinus t) / (11 * steffenFlexD t),
    (44 * steffenFlexWy t - steffenFlexWz t * steffenFlexRMinus t) / steffenFlexD t,
    (44 * steffenFlexWz t + steffenFlexWy t * steffenFlexRMinus t) / steffenFlexD t]

/-- Definitional equation for `SteffenPolyhedron.steffenFlexV5`. -/
theorem steffenFlexV5_def (t : ℝ) :
    steffenFlexV5 t =
      WithLp.toLp 2 ![
        -(steffenFlexK0 t + steffenFlexK1 t * steffenFlexRMinus t) / (11 * steffenFlexD t),
        (44 * steffenFlexWy t - steffenFlexWz t * steffenFlexRMinus t) / steffenFlexD t,
        (44 * steffenFlexWz t + steffenFlexWy t * steffenFlexRMinus t) / steffenFlexD t] := rfl

/-- Exact position of vertex $v_6(t)$ along the flex. -/
noncomputable def steffenFlexV6 (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    (steffenFlexK0 t + steffenFlexK1 t * steffenFlexRPlus t) / (11 * steffenFlexD t),
    (44 * steffenFlexWy t - steffenFlexWz t * steffenFlexRPlus t) / steffenFlexD t,
    (44 * steffenFlexWz t + steffenFlexWy t * steffenFlexRPlus t) / steffenFlexD t]

/-- Definitional equation for `SteffenPolyhedron.steffenFlexV6`. -/
theorem steffenFlexV6_def (t : ℝ) :
    steffenFlexV6 t =
      WithLp.toLp 2 ![
        (steffenFlexK0 t + steffenFlexK1 t * steffenFlexRPlus t) / (11 * steffenFlexD t),
        (44 * steffenFlexWy t - steffenFlexWz t * steffenFlexRPlus t) / steffenFlexD t,
        (44 * steffenFlexWz t + steffenFlexWy t * steffenFlexRPlus t) / steffenFlexD t] := rfl

/-- Exact vertex trajectory $v_1(t),\dots,v_9(t) \in \mathbb{R}^3$ (`Fin 9`) for Steffen's
flex $\{S_t\}$. -/
noncomputable def steffenFlexVertex (t : ℝ) : Fin 9 → EuclideanSpace ℝ (Fin 3)
  | 0 => steffenVertex 0
  | 1 => steffenVertex 1
  | 2 => steffenVertex 2
  | 3 => steffenVertex 3
  | 4 => steffenFlexV5 t
  | 5 => steffenFlexV6 t
  | 6 => WithLp.toLp 2 ![-(steffenFlexV6 (-t) 0), -(steffenFlexV6 (-t) 1), steffenFlexV6 (-t) 2]
  | 7 => WithLp.toLp 2 ![-(steffenFlexV5 (-t) 0), -(steffenFlexV5 (-t) 1), steffenFlexV5 (-t) 2]
  | 8 => WithLp.toLp 2 ![0, (3 * Real.sqrt 31 / 2) * Real.sin t,
      -(3 * Real.sqrt 31 / 2) * Real.cos t]

/-- Definitional equation for `SteffenPolyhedron.steffenFlexVertex`. -/
theorem steffenFlexVertex_def (t : ℝ) (i : Fin 9) :
    steffenFlexVertex t i =
      match i with
      | 0 => steffenVertex 0
      | 1 => steffenVertex 1
      | 2 => steffenVertex 2
      | 3 => steffenVertex 3
      | 4 => steffenFlexV5 t
      | 5 => steffenFlexV6 t
      | 6 =>
          WithLp.toLp 2 ![-(steffenFlexV6 (-t) 0), -(steffenFlexV6 (-t) 1), steffenFlexV6 (-t) 2]
      | 7 =>
          WithLp.toLp 2 ![-(steffenFlexV5 (-t) 0), -(steffenFlexV5 (-t) 1), steffenFlexV5 (-t) 2]
      | 8 => WithLp.toLp 2 ![0, (3 * Real.sqrt 31 / 2) * Real.sin t,
          -(3 * Real.sqrt 31 / 2) * Real.cos t] := rfl

/-- The one-parameter flex family $S_t = P_K(v(t)) : |K| \to \mathbb{R}^3$ of Steffen's
polyhedron. -/
noncomputable def steffenFlex (t : ℝ) :
    steffenComplex.Realization → EuclideanSpace ℝ (Fin 3) :=
  steffenComplex.polyhedralMap (steffenFlexVertex t)

/-- Definitional equation for `SteffenPolyhedron.steffenFlex`. -/
theorem steffenFlex_def (t : ℝ) :
    steffenFlex t = steffenComplex.polyhedralMap (steffenFlexVertex t) := rfl

/-- Evaluating `steffenFlex t` on vertex `i` yields `steffenFlexVertex t i`. -/
@[simp, grind =]
theorem steffenFlex_vertex (t : ℝ) (i : Fin 9) :
    steffenFlex t (steffenComplex.vertex i) = steffenFlexVertex t i := by
  rw [steffenFlex_def, steffenComplex.polyhedralMap_vertex]

private lemma sq_sqrt_31' : Real.sqrt 31 ^ 2 = 31 := Real.sq_sqrt (by norm_num)
private lemma sq_sqrt_166' : Real.sqrt 166 ^ 2 = 166 := Real.sq_sqrt (by norm_num)

private lemma sqrt_31_range :
    (5567 / 1000 : ℝ) ≤ Real.sqrt 31 ∧ Real.sqrt 31 ≤ 5568 / 1000 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5567 / 1000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5568 / 1000)]
    exact Real.sqrt_le_sqrt (by norm_num)

private lemma sqrt_166_range :
    (12884 / 1000 : ℝ) ≤ Real.sqrt 166 ∧ Real.sqrt 166 ≤ 12885 / 1000 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12884 / 1000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12885 / 1000)]
    exact Real.sqrt_le_sqrt (by norm_num)

private lemma steffenFlexD_eq_trig (t : ℝ) :
    steffenFlexD t = 367 / 2 +
      (51 / 2) * Real.sqrt 31 * Real.sin t +
      (3 / 2) * Real.sqrt 31 * Real.sqrt 166 * Real.cos t := by
  rw [steffenFlexD, steffenFlexWy, steffenFlexWz]
  have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  ring_nf
  simp only [sq_sqrt_31', sq_sqrt_166']
  ring_nf
  linear_combination (279 / 4 : ℝ) * hsc

/-- Uniform enclosure `206 ≤ steffenFlexD t ≤ 363` for all `t ∈ [-1/2, 1/2]`. -/
theorem steffenFlexD_bounds {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    206 ≤ steffenFlexD t ∧ steffenFlexD t ≤ 363 := by
  rw [steffenFlexD_eq_trig]
  have habs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have hsin_abs : |Real.sin t| ≤ 1 / 2 := Real.abs_sin_le_abs.trans habs
  have hsin_lo : -1 / 2 ≤ Real.sin t := by linarith [(abs_le.mp hsin_abs).1]
  have hsin_hi : Real.sin t ≤ 1 / 2 := (abs_le.mp hsin_abs).2
  have hcos_lo : 7 / 8 ≤ Real.cos t := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
    nlinarith [ht.1, ht.2]
  have hcos_hi : Real.cos t ≤ 1 := Real.cos_le_one t
  obtain ⟨s31_lo, s31_hi⟩ := sqrt_31_range
  obtain ⟨s166_lo, s166_hi⟩ := sqrt_166_range
  have hs31_nn : 0 ≤ Real.sqrt 31 := Real.sqrt_nonneg _
  have hs166_nn : 0 ≤ Real.sqrt 166 := Real.sqrt_nonneg _
  have hprod_lo : (5567 / 1000 : ℝ) * (12884 / 1000) ≤ Real.sqrt 31 * Real.sqrt 166 := by
    nlinarith
  have hprod_hi : Real.sqrt 31 * Real.sqrt 166 ≤ (5568 / 1000 : ℝ) * (12885 / 1000) := by
    nlinarith
  have hs_sin_lo : -((51 / 2 : ℝ) * (5568 / 1000) * (1 / 2)) ≤
      (51 / 2) * Real.sqrt 31 * Real.sin t := by nlinarith
  have hs_sin_hi : (51 / 2) * Real.sqrt 31 * Real.sin t ≤
      (51 / 2 : ℝ) * (5568 / 1000) * (1 / 2) := by nlinarith
  have hs_cos_lo : (3 / 2 : ℝ) * ((5567 / 1000) * (12884 / 1000)) * (7 / 8) ≤
      (3 / 2) * (Real.sqrt 31 * Real.sqrt 166) * Real.cos t := by nlinarith
  have hs_cos_hi : (3 / 2) * (Real.sqrt 31 * Real.sqrt 166) * Real.cos t ≤
      (3 / 2 : ℝ) * ((5568 / 1000) * (12885 / 1000)) * 1 := by nlinarith
  exact ⟨by linarith, by linarith⟩

/-- Uniform strict positivity `43439 ≤ steffenFlexPolyA t` for all `t ∈ [-1/2, 1/2]`. -/
theorem steffenFlexPolyA_pos {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    43439 ≤ steffenFlexPolyA t := by
  obtain ⟨hlo, hhi⟩ := steffenFlexD_bounds ht
  rw [steffenFlexPolyA]
  nlinarith

/-- Uniform strict positivity `713900 ≤ steffenFlexPolyQ t` for all `t ∈ [-1/2, 1/2]`. -/
theorem steffenFlexPolyQ_pos {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    713900 ≤ steffenFlexPolyQ t := by
  obtain ⟨hlo, hhi⟩ := steffenFlexD_bounds ht
  rw [steffenFlexPolyQ]
  nlinarith

/-- For every `t : ℝ`, vertex $v_9(t)$ lies on the hinge circle `steffenCircleGamma`. -/
theorem steffenFlexVertex_eight_mem_steffenCircleGamma (t : ℝ) :
    steffenFlexVertex t 8 ∈ steffenCircleGamma := by
  rw [mem_steffenCircleGamma_iff_coords]
  simp only [steffenFlexVertex_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by norm_num, ?_⟩
  have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  ring_nf
  simp only [sq_sqrt_31']
  ring_nf
  linear_combination (279 / 4 : ℝ) * hsc

/-- Oriented angle verification: $v_9(t)$ and $v_9(0)$ both have norm `3√31/2`, inner product
`(279 / 4) * Real.cos t`, and $yz$-plane cross component `-(279 / 4) * Real.sin t`, corresponding to
the oriented angle $\angle v_9(t) 0 v_9 = t$ radians. -/
theorem steffenFlexVertex_eight_orientedAngle (t : ℝ) :
    (steffenFlexVertex t 8).ofLp ⬝ᵥ (steffenVertex 8).ofLp = (279 / 4) * Real.cos t ∧
      (steffenFlexVertex t 8) 1 * (steffenVertex 8) 2 -
        (steffenFlexVertex t 8) 2 * (steffenVertex 8) 1 = -(279 / 4) * Real.sin t := by
  simp only [steffenFlexVertex_def, steffenVertex_eight, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_toLp]
  constructor
  · linear_combination (9 / 4 : ℝ) * Real.cos t * sq_sqrt_31'
  · linear_combination -(9 / 4 : ℝ) * Real.sin t * sq_sqrt_31'

/-! ### Exact Algebraic Solution of the Trilateration Equations Along the Flex -/

private lemma flex_k1_sq (t : ℝ) :
    steffenFlexK1 t ^ 2 = -steffenFlexD t ^ 2 + 367 * steffenFlexD t - 1936 := by
  rw [steffenFlexK1, steffenFlexD, steffenFlexWy, steffenFlexWz]
  have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have hcube31 : Real.sqrt 31 ^ 3 = 31 * Real.sqrt 31 := by
    calc Real.sqrt 31 ^ 3 = Real.sqrt 31 ^ 2 * Real.sqrt 31 := by ring
      _ = 31 * Real.sqrt 31 := by rw [sq_sqrt_31']
  have hcube166 : Real.sqrt 166 ^ 3 = 166 * Real.sqrt 166 := by
    calc Real.sqrt 166 ^ 3 = Real.sqrt 166 ^ 2 * Real.sqrt 166 := by ring
      _ = 166 * Real.sqrt 166 := by rw [sq_sqrt_166']
  have hfourth31 : Real.sqrt 31 ^ 4 = 961 := by
    calc Real.sqrt 31 ^ 4 = (Real.sqrt 31 ^ 2) ^ 2 := by ring
      _ = 961 := by rw [sq_sqrt_31']; norm_num
  have hfourth166 : Real.sqrt 166 ^ 4 = 27556 := by
    calc Real.sqrt 166 ^ 4 = (Real.sqrt 166 ^ 2) ^ 2 := by ring
      _ = 27556 := by rw [sq_sqrt_166']; norm_num
  have h1 : (2 * ((17 / 2) * (Real.sqrt 166 / 2 + 3 * Real.sqrt 31 / 2 * Real.cos t) +
      Real.sqrt 166 / 2 * (-17 / 2 - 3 * Real.sqrt 31 / 2 * Real.sin t))) ^ 2 +
      ((-17 / 2 - 3 * Real.sqrt 31 / 2 * Real.sin t) ^ 2 +
        (Real.sqrt 166 / 2 + 3 * Real.sqrt 31 / 2 * Real.cos t) ^ 2 - 367 / 2) ^ 2 =
      126945 / 4 := by
    ring_nf
    simp only [hfourth31, hfourth166, hcube31, hcube166, sq_sqrt_31', sq_sqrt_166']
    ring_nf
    linear_combination
      ((77841 / 16) * (Real.sin t ^ 2 + Real.cos t ^ 2 + 1) +
        (176049 / 8) +
        (837 / 4) * Real.sqrt 166 * Real.sqrt 31 * Real.cos t +
        (14229 / 4) * Real.sqrt 31 * Real.sin t) * hsc
  linear_combination h1

private lemma flex_dot_v1 (t : ℝ) :
    (-17 / 2 : ℝ) * steffenFlexWy t + (Real.sqrt 166 / 2) * steffenFlexWz t =
      22 + steffenFlexD t / 2 := by
  rw [steffenFlexD, steffenFlexWy, steffenFlexWz]
  have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  ring_nf
  simp only [sq_sqrt_31', sq_sqrt_166']
  ring_nf
  linear_combination -(279 / 8 : ℝ) * hsc

private lemma flex_dot_v9 (t : ℝ) :
    ((3 * Real.sqrt 31 / 2) * Real.sin t) * steffenFlexWy t +
      (-(3 * Real.sqrt 31 / 2) * Real.cos t) * steffenFlexWz t =
      22 - steffenFlexD t / 2 := by
  rw [steffenFlexD, steffenFlexWy, steffenFlexWz]
  have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  ring_nf
  simp only [sq_sqrt_31', sq_sqrt_166']
  ring_nf
  linear_combination -(279 / 8 : ℝ) * hsc

private lemma flex_disc_eq (t : ℝ) :
    steffenFlexPolyB t ^ 2 - 4 * steffenFlexPolyA t * steffenFlexPolyC t =
      484 * steffenFlexD t ^ 2 * steffenFlexPolyQ t := by
  rw [steffenFlexPolyB, steffenFlexPolyA, steffenFlexPolyC, steffenFlexPolyQ]
  linear_combination (3872 - 50 * steffenFlexD t) ^ 2 * flex_k1_sq t

private lemma flex_r_quad {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (s : ℝ)
    (hs : s = steffenFlexRMinus t ∨ s = steffenFlexRPlus t) :
    steffenFlexPolyA t * s ^ 2 + steffenFlexPolyB t * s + steffenFlexPolyC t = 0 := by
  have hA : steffenFlexPolyA t ≠ 0 := by linarith [steffenFlexPolyA_pos ht]
  have hQ : 0 ≤ steffenFlexPolyQ t := by linarith [steffenFlexPolyQ_pos ht]
  have hsq : Real.sqrt (steffenFlexPolyQ t) ^ 2 = steffenFlexPolyQ t := Real.sq_sqrt hQ
  have hdisc := flex_disc_eq t
  rcases hs with rfl | rfl
  · rw [steffenFlexRMinus]
    field_simp [hA]
    linear_combination -hdisc + 484 * steffenFlexD t ^ 2 * hsq
  · rw [steffenFlexRPlus]
    field_simp [hA]
    linear_combination -hdisc + 484 * steffenFlexD t ^ 2 * hsq

private lemma flex_vieta {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    steffenFlexRMinus t + steffenFlexRPlus t = -steffenFlexPolyB t / steffenFlexPolyA t ∧
      steffenFlexRMinus t * steffenFlexRPlus t = steffenFlexPolyC t / steffenFlexPolyA t := by
  have hA : steffenFlexPolyA t ≠ 0 := by linarith [steffenFlexPolyA_pos ht]
  have hQ : 0 ≤ steffenFlexPolyQ t := by linarith [steffenFlexPolyQ_pos ht]
  have hsq : Real.sqrt (steffenFlexPolyQ t) ^ 2 = steffenFlexPolyQ t := Real.sq_sqrt hQ
  have hdisc := flex_disc_eq t
  rw [steffenFlexRMinus, steffenFlexRPlus]
  refine ⟨by field_simp [hA]; ring, ?_⟩
  field_simp [hA]
  linear_combination hdisc - 484 * steffenFlexD t ^ 2 * hsq

private lemma dist_eq_iff_coord_sq {p q : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r) :
    dist p q = r ↔
      (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 = r ^ 2 := by
  have hd : 0 ≤ dist p q := dist_nonneg
  have hsq : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [Real.dist_eq, sq_abs]
  rw [← hsq]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith⟩

private lemma flex_trilat_dists {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    (r sgn : ℝ) (hr : steffenFlexPolyA t * r ^ 2 + steffenFlexPolyB t * r + steffenFlexPolyC t = 0)
    (hsgn : sgn ^ 2 = 1) :
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![
      sgn * (steffenFlexK0 t + steffenFlexK1 t * r) / (11 * steffenFlexD t),
      (44 * steffenFlexWy t - steffenFlexWz t * r) / steffenFlexD t,
      (44 * steffenFlexWz t + steffenFlexWy t * r) / steffenFlexD t]
    dist p (steffenFlexVertex t 0) = 10 ∧
      dist p (WithLp.toLp 2 ![sgn * (11 / 2), 0, 0]) = 5 ∧
      dist p (steffenFlexVertex t 8) = 12 := by
  have hD : steffenFlexD t ≠ 0 := by linarith [steffenFlexD_bounds ht]
  have hD_def : steffenFlexWy t ^ 2 + steffenFlexWz t ^ 2 = steffenFlexD t := rfl
  have hk1 := flex_k1_sq t
  have hd1 := flex_dot_v1 t
  have hd9 := flex_dot_v9 t
  have h4 : dist (WithLp.toLp 2 ![
        sgn * (steffenFlexK0 t + steffenFlexK1 t * r) / (11 * steffenFlexD t),
        (44 * steffenFlexWy t - steffenFlexWz t * r) / steffenFlexD t,
        (44 * steffenFlexWz t + steffenFlexWy t * r) / steffenFlexD t] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![sgn * (11 / 2), 0, 0]) = 5 := by
    rw [dist_eq_iff_coord_sq (by norm_num)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hnum : (sgn * (steffenFlexK0 t + steffenFlexK1 t * r) / (11 * steffenFlexD t) -
          sgn * (11 / 2)) ^ 2 +
        ((44 * steffenFlexWy t - steffenFlexWz t * r) / steffenFlexD t - 0) ^ 2 +
        ((44 * steffenFlexWz t + steffenFlexWy t * r) / steffenFlexD t - 0) ^ 2 - 5 ^ 2 = 0 := by
      rw [steffenFlexK0]
      rw [steffenFlexPolyA, steffenFlexPolyB, steffenFlexPolyC] at hr
      field_simp [hD]
      linear_combination 4 * hr + 4 * r ^ 2 * hk1 + 484 * (1936 + r ^ 2) * hD_def +
        (3872 - 50 * steffenFlexD t + 2 * steffenFlexK1 t * r) ^ 2 * hsgn
    linarith
  have h1 : dist (WithLp.toLp 2 ![
        sgn * (steffenFlexK0 t + steffenFlexK1 t * r) / (11 * steffenFlexD t),
        (44 * steffenFlexWy t - steffenFlexWz t * r) / steffenFlexD t,
        (44 * steffenFlexWz t + steffenFlexWy t * r) / steffenFlexD t] : EuclideanSpace ℝ (Fin 3))
      (steffenFlexVertex t 0) = 10 := by
    rw [dist_eq_iff_coord_sq (by norm_num)]
    simp only [steffenFlexVertex_def, steffenVertex_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_toLp]
    have hk1_dot : 17 / 2 * steffenFlexWz t + Real.sqrt 166 / 2 * steffenFlexWy t =
        steffenFlexK1 t / 2 := by rw [steffenFlexK1]; ring
    have hdiff : ((sgn * (steffenFlexK0 t + steffenFlexK1 t * r) / (11 * steffenFlexD t) - 0) ^ 2 +
        ((44 * steffenFlexWy t - steffenFlexWz t * r) / steffenFlexD t - (-17 / 2)) ^ 2 +
        ((44 * steffenFlexWz t + steffenFlexWy t * r) / steffenFlexD t -
          Real.sqrt 166 / 2) ^ 2 - 10 ^ 2) -
        ((sgn * (steffenFlexK0 t + steffenFlexK1 t * r) / (11 * steffenFlexD t) -
          sgn * (11 / 2)) ^ 2 +
        ((44 * steffenFlexWy t - steffenFlexWz t * r) / steffenFlexD t - 0) ^ 2 +
        ((44 * steffenFlexWz t + steffenFlexWy t * r) / steffenFlexD t - 0) ^ 2 - 5 ^ 2) = 0 := by
      rw [steffenFlexK0]
      field_simp [hD]
      linear_combination -42592 * steffenFlexD t * hd1 +
        121 * steffenFlexD t ^ 2 * sq_sqrt_166' -
        968 * steffenFlexD t * r * hk1_dot +
        484 * steffenFlexD t * (1936 + (21 / 4) * steffenFlexD t + steffenFlexK1 t * r) * hsgn
    have h4sq := (dist_eq_iff_coord_sq (by norm_num)).mp h4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h4sq
    linarith
  have h9 : dist (WithLp.toLp 2 ![
        sgn * (steffenFlexK0 t + steffenFlexK1 t * r) / (11 * steffenFlexD t),
        (44 * steffenFlexWy t - steffenFlexWz t * r) / steffenFlexD t,
        (44 * steffenFlexWz t + steffenFlexWy t * r) / steffenFlexD t] : EuclideanSpace ℝ (Fin 3))
      (steffenFlexVertex t 8) = 12 := by
    rw [dist_eq_iff_coord_sq (by norm_num)]
    simp only [steffenFlexVertex_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      WithLp.ofLp_toLp]
    have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
    have hk1_v9 : 3 * Real.sqrt 31 / 2 * Real.sin t * steffenFlexWz t +
        3 * Real.sqrt 31 / 2 * Real.cos t * steffenFlexWy t = -(steffenFlexK1 t / 2) := by
      rw [steffenFlexK1, steffenFlexWy, steffenFlexWz]
      ring
    have hdiff : ((sgn * (steffenFlexK0 t + steffenFlexK1 t * r) / (11 * steffenFlexD t) - 0) ^ 2 +
        ((44 * steffenFlexWy t - steffenFlexWz t * r) / steffenFlexD t -
          3 * Real.sqrt 31 / 2 * Real.sin t) ^ 2 +
        ((44 * steffenFlexWz t + steffenFlexWy t * r) / steffenFlexD t -
          -(3 * Real.sqrt 31 / 2 * Real.cos t)) ^ 2 - 12 ^ 2) -
        ((sgn * (steffenFlexK0 t + steffenFlexK1 t * r) / (11 * steffenFlexD t) -
          sgn * (11 / 2)) ^ 2 +
        ((44 * steffenFlexWy t - steffenFlexWz t * r) / steffenFlexD t - 0) ^ 2 +
        ((44 * steffenFlexWz t + steffenFlexWy t * r) / steffenFlexD t - 0) ^ 2 - 5 ^ 2) = 0 := by
      rw [steffenFlexK0]
      field_simp [hD]
      linear_combination -42592 * steffenFlexD t * hd9 +
        1089 * steffenFlexD t ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) * sq_sqrt_31' +
        1089 * 31 * steffenFlexD t ^ 2 * hsc +
        968 * steffenFlexD t * r * hk1_v9 +
        484 * steffenFlexD t * (1936 + (21 / 4) * steffenFlexD t + steffenFlexK1 t * r) * hsgn
    have h4sq := (dist_eq_iff_coord_sq (by norm_num)).mp h4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h4sq
    linarith
  exact ⟨h1, h4, h9⟩

private lemma dist_v5_v6_flex {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    dist (steffenFlexV5 t) (steffenFlexV6 t) = 11 := by
  have hD : steffenFlexD t ≠ 0 := by linarith [steffenFlexD_bounds ht]
  have hA : steffenFlexPolyA t ≠ 0 := by linarith [steffenFlexPolyA_pos ht]
  have hD_def : steffenFlexWy t ^ 2 + steffenFlexWz t ^ 2 = steffenFlexD t := rfl
  obtain ⟨hsum, _⟩ := flex_vieta ht
  have hk1 := flex_k1_sq t
  have hQ : 0 ≤ steffenFlexPolyQ t := by linarith [steffenFlexPolyQ_pos ht]
  have hsqQ : Real.sqrt (steffenFlexPolyQ t) ^ 2 = steffenFlexPolyQ t := Real.sq_sqrt hQ
  have hdiff_sq : (steffenFlexRPlus t - steffenFlexRMinus t) ^ 2 =
      484 * steffenFlexD t ^ 2 * steffenFlexPolyQ t / steffenFlexPolyA t ^ 2 := by
    rw [steffenFlexRPlus, steffenFlexRMinus]
    field_simp [hA]
    ring_nf
    rw [hsqQ]
  rw [dist_eq_iff_coord_sq (by norm_num)]
  simp only [steffenFlexV5, steffenFlexV6, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, WithLp.ofLp_toLp]
  have h1 :
      (-(steffenFlexK0 t + steffenFlexK1 t * steffenFlexRMinus t) / (11 * steffenFlexD t) -
          (steffenFlexK0 t + steffenFlexK1 t * steffenFlexRPlus t) / (11 * steffenFlexD t)) ^ 2 +
        ((44 * steffenFlexWy t - steffenFlexWz t * steffenFlexRMinus t) / steffenFlexD t -
          (44 * steffenFlexWy t - steffenFlexWz t * steffenFlexRPlus t) / steffenFlexD t) ^ 2 +
        ((44 * steffenFlexWz t + steffenFlexWy t * steffenFlexRMinus t) / steffenFlexD t -
          (44 * steffenFlexWz t + steffenFlexWy t * steffenFlexRPlus t) / steffenFlexD t) ^ 2 =
      (2 * steffenFlexK0 t + steffenFlexK1 t * (steffenFlexRMinus t + steffenFlexRPlus t)) ^ 2 /
          (121 * steffenFlexD t ^ 2) +
        (steffenFlexRPlus t - steffenFlexRMinus t) ^ 2 / steffenFlexD t := by
    field_simp [hD]
    linear_combination 14641 * (steffenFlexRPlus t - steffenFlexRMinus t) ^ 2 * hD_def
  rw [h1, hsum, hdiff_sq, steffenFlexPolyB]
  have hx : (2 * steffenFlexK0 t +
        steffenFlexK1 t * (-((3872 - 50 * steffenFlexD t) * steffenFlexK1 t) /
          steffenFlexPolyA t)) =
      11 * steffenFlexD t * (21296 + 4818 * steffenFlexD t - 11 * steffenFlexD t ^ 2) /
        steffenFlexPolyA t := by
    field_simp [hA]
    rw [steffenFlexK0, steffenFlexPolyA]
    linear_combination -(3872 - 50 * steffenFlexD t) * hk1
  rw [hx]
  field_simp [hD, hA]
  rw [steffenFlexPolyA, steffenFlexPolyQ]
  ring

/-- Half-turn ($180^\circ$) rotation about the $z$-axis in $\mathbb{R}^3$. -/
def steffenRotateZ (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-p 0, -p 1, p 2]

/-- Definitional equation for `SteffenPolyhedron.steffenRotateZ`. -/
theorem steffenRotateZ_def (p : EuclideanSpace ℝ (Fin 3)) :
    steffenRotateZ p = WithLp.toLp 2 ![-p 0, -p 1, p 2] := rfl

private lemma dist_steffenRotateZ (p q : EuclideanSpace ℝ (Fin 3)) :
    dist (steffenRotateZ p) (steffenRotateZ q) = dist p q := by
  have hsq : dist (steffenRotateZ p) (steffenRotateZ q) ^ 2 = dist p q ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [steffenRotateZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.dist_eq, sq_abs]
    ring
  nlinarith [dist_nonneg (x := steffenRotateZ p) (y := steffenRotateZ q),
    dist_nonneg (x := p) (y := q)]

/-- Symmetry relation between `steffenFlexVertex t` and `steffenFlexVertex (-t)` under the
$180^\circ$ $z$-axis rotation `steffenRotateZ` and the vertex involution `(0↔1, 2↔3, 4↔7, 5↔6)`. -/
theorem steffenFlexVertex_rotateZ (t : ℝ) :
    steffenFlexVertex t 1 = steffenRotateZ (steffenFlexVertex (-t) 0) ∧
      steffenFlexVertex t 2 = steffenRotateZ (steffenFlexVertex (-t) 3) ∧
      steffenFlexVertex t 3 = steffenRotateZ (steffenFlexVertex (-t) 2) ∧
      steffenFlexVertex t 6 = steffenRotateZ (steffenFlexVertex (-t) 5) ∧
      steffenFlexVertex t 7 = steffenRotateZ (steffenFlexVertex (-t) 4) ∧
      steffenFlexVertex t 8 = steffenRotateZ (steffenFlexVertex (-t) 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext k; fin_cases k <;>
      simp only [steffenRotateZ, steffenFlexVertex_def, steffenVertex_zero, steffenVertex_one,
        steffenVertex_two, steffenVertex_three, Real.sin_neg, Real.cos_neg,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_toLp] <;>
      ring_nf)

/-- Every edge `(a, b) ∈ steffenEdgePairs` of $S_t$ has its exact constant length
`steffenEdgeLength a b` for all `t ∈ [-1/2, 1/2]`. -/
theorem dist_steffenFlexVertex_of_mem_steffenEdgePairs {t : ℝ}
    (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    ∀ p ∈ steffenEdgePairs,
      dist (steffenFlexVertex t p.1) (steffenFlexVertex t p.2) = steffenEdgeLength p.1 p.2 := by
  have base_eq (s : ℝ) (hs : s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
      dist (steffenFlexVertex s 0) (steffenFlexVertex s 4) = 10 ∧
      dist (steffenFlexVertex s 2) (steffenFlexVertex s 4) = 5 ∧
      dist (steffenFlexVertex s 4) (steffenFlexVertex s 8) = 12 ∧
      dist (steffenFlexVertex s 0) (steffenFlexVertex s 5) = 10 ∧
      dist (steffenFlexVertex s 3) (steffenFlexVertex s 5) = 5 ∧
      dist (steffenFlexVertex s 5) (steffenFlexVertex s 8) = 12 ∧
      dist (steffenFlexVertex s 4) (steffenFlexVertex s 5) = 11 := by
    have hv5 := flex_trilat_dists hs (steffenFlexRMinus s) (-1)
      (flex_r_quad hs _ (Or.inl rfl)) (by norm_num)
    have hv6 := flex_trilat_dists hs (steffenFlexRPlus s) 1
      (flex_r_quad hs _ (Or.inr rfl)) (by norm_num)
    have heqv5 : steffenFlexVertex s 4 = WithLp.toLp 2 ![
        (-1 : ℝ) * (steffenFlexK0 s + steffenFlexK1 s * steffenFlexRMinus s) /
          (11 * steffenFlexD s),
        (44 * steffenFlexWy s - steffenFlexWz s * steffenFlexRMinus s) / steffenFlexD s,
        (44 * steffenFlexWz s + steffenFlexWy s * steffenFlexRMinus s) / steffenFlexD s] := by
      ext k; fin_cases k <;> simp [steffenFlexVertex_def, steffenFlexV5]
    have heqv6 : steffenFlexVertex s 5 = WithLp.toLp 2 ![
        (1 : ℝ) * (steffenFlexK0 s + steffenFlexK1 s * steffenFlexRPlus s) /
          (11 * steffenFlexD s),
        (44 * steffenFlexWy s - steffenFlexWz s * steffenFlexRPlus s) / steffenFlexD s,
        (44 * steffenFlexWz s + steffenFlexWy s * steffenFlexRPlus s) / steffenFlexD s] := by
      ext k; fin_cases k <;> simp [steffenFlexVertex_def, steffenFlexV6]
    have hv2_eq : steffenFlexVertex s 2 = WithLp.toLp 2 ![(-1 : ℝ) * (11 / 2), 0, 0] := by
      ext k; fin_cases k <;> simp [steffenFlexVertex_def, steffenVertex_two]; norm_num
    have hv3_eq : steffenFlexVertex s 3 = WithLp.toLp 2 ![(1 : ℝ) * (11 / 2), 0, 0] := by
      ext k; fin_cases k <;> simp [steffenFlexVertex_def, steffenVertex_three]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dist_comm, heqv5]; exact hv5.1
    · rw [dist_comm, heqv5, hv2_eq]; exact hv5.2.1
    · rw [heqv5]; exact hv5.2.2
    · rw [dist_comm, heqv6]; exact hv6.1
    · rw [dist_comm, heqv6, hv3_eq]; exact hv6.2.1
    · rw [heqv6]; exact hv6.2.2
    · exact dist_v5_v6_flex hs
  have hnt : -t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨d04, d24, d48, d05, d35, d58, d45⟩ := base_eq t ht
  obtain ⟨d04n, d24n, d48n, d05n, d35n, d58n, d45n⟩ := base_eq (-t) hnt
  obtain ⟨hv1_rz, hv2_rz, hv3_rz, hv6_rz, hv7_rz, hv8_rz⟩ := steffenFlexVertex_rotateZ t
  have d01 : dist (steffenFlexVertex t 0) (steffenFlexVertex t 1) = 17 :=
    dist_steffenVertex_of_mem_steffenEdgePairs (0, 1) (by decide)
  have d02 : dist (steffenFlexVertex t 0) (steffenFlexVertex t 2) = 12 :=
    dist_steffenVertex_of_mem_steffenEdgePairs (0, 2) (by decide)
  have d03 : dist (steffenFlexVertex t 0) (steffenFlexVertex t 3) = 12 :=
    dist_steffenVertex_of_mem_steffenEdgePairs (0, 3) (by decide)
  have d12 : dist (steffenFlexVertex t 1) (steffenFlexVertex t 2) = 12 :=
    dist_steffenVertex_of_mem_steffenEdgePairs (1, 2) (by decide)
  have d13 : dist (steffenFlexVertex t 1) (steffenFlexVertex t 3) = 12 :=
    dist_steffenVertex_of_mem_steffenEdgePairs (1, 3) (by decide)
  have hγ := mem_steffenCircleGamma_iff.mp (steffenFlexVertex_eight_mem_steffenCircleGamma t)
  have hv2_val : steffenFlexVertex t 2 = WithLp.toLp 2 ![-11 / 2, 0, 0] := steffenVertex_two
  have hv3_val : steffenFlexVertex t 3 = WithLp.toLp 2 ![11 / 2, 0, 0] := steffenVertex_three
  have d28 : dist (steffenFlexVertex t 2) (steffenFlexVertex t 8) = 10 := by
    rw [dist_comm, hv2_val]; exact hγ.1
  have d38 : dist (steffenFlexVertex t 3) (steffenFlexVertex t 8) = 10 := by
    rw [dist_comm, hv3_val]; exact hγ.2
  have d16 : dist (steffenFlexVertex t 1) (steffenFlexVertex t 6) = 10 := by
    rw [hv1_rz, hv6_rz, dist_steffenRotateZ]; exact d05n
  have d26 : dist (steffenFlexVertex t 2) (steffenFlexVertex t 6) = 5 := by
    rw [hv2_rz, hv6_rz, dist_steffenRotateZ]; exact d35n
  have d68 : dist (steffenFlexVertex t 6) (steffenFlexVertex t 8) = 12 := by
    rw [hv6_rz, hv8_rz, dist_steffenRotateZ]; exact d58n
  have d17 : dist (steffenFlexVertex t 1) (steffenFlexVertex t 7) = 10 := by
    rw [hv1_rz, hv7_rz, dist_steffenRotateZ]; exact d04n
  have d37 : dist (steffenFlexVertex t 3) (steffenFlexVertex t 7) = 5 := by
    rw [hv3_rz, hv7_rz, dist_steffenRotateZ]; exact d24n
  have d78 : dist (steffenFlexVertex t 7) (steffenFlexVertex t 8) = 12 := by
    rw [hv7_rz, hv8_rz, dist_steffenRotateZ]; exact d48n
  have d67 : dist (steffenFlexVertex t 6) (steffenFlexVertex t 7) = 11 := by
    rw [hv6_rz, hv7_rz, dist_steffenRotateZ, dist_comm]; exact d45n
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

/-- Every $1$-simplex `{i, j}` (`i ≠ j`) of `steffenComplex` under `steffenFlexVertex t` has
Euclidean distance `steffenEdgeLength i j` for all `t ∈ [-1/2, 1/2]`. -/
theorem dist_steffenFlexVertex_eq_steffenEdgeLength {t : ℝ}
    (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (i j : Fin 9)
    (hmem : ({i, j} : Finset (Fin 9)) ∈ steffenComplex) (hij : i ≠ j) :
    dist (steffenFlexVertex t i) (steffenFlexVertex t j) = steffenEdgeLength i j := by
  obtain ⟨⟨a, b⟩, hp, heq⟩ :=
    (mem_steffenComplex_card_two_iff {i, j}).mp ⟨hmem, Finset.card_pair hij⟩
  have hm : i ∈ ({a, b} : Finset (Fin 9)) ∧ j ∈ ({a, b} : Finset (Fin 9)) := by
    rw [← heq]
    exact ⟨Finset.mem_insert_self i {j}, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with ⟨rfl | rfl, rfl | rfl⟩
  · exact absurd rfl hij
  · exact dist_steffenFlexVertex_of_mem_steffenEdgePairs ht (i, j) hp
  · rw [dist_comm, steffenEdgeLength_symm]
    exact dist_steffenFlexVertex_of_mem_steffenEdgePairs ht (j, i) hp
  · exact absurd rfl hij

/-- Every face `σ ∈ steffenComplex` has affinely independent vertices under `steffenFlexVertex t`
for all `t ∈ [-1/2, 1/2]`. -/
theorem steffenFlexVertex_affineIndependent_of_mem_steffenComplex {t : ℝ}
    (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    ∀ σ ∈ steffenComplex, AffineIndependent ℝ (fun i : σ ↦ steffenFlexVertex t i.1) :=
  affineIndependent_of_mem_steffenComplex_of_dist_eq_steffenEdgeLength
    (dist_steffenFlexVertex_of_mem_steffenEdgePairs ht)

/-- For every `t ∈ [-1/2, 1/2]`, `steffenFlex t` satisfies
`AbstractSimplicialComplex.IsPolyhedron`. -/
theorem steffenFlex_isPolyhedron {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    steffenComplex.IsPolyhedron (steffenFlex t) := by
  rw [steffenFlex_def, steffenComplex.isPolyhedron_polyhedralMap_iff]
  exact steffenFlexVertex_affineIndependent_of_mem_steffenComplex ht

/-! ### Initial Coincidence, Continuity, Diameter Non-Congruence, and Flexibility -/

private lemma flex_zero_branch_signs :
    4 < (steffenFlexV6 0) 0 ∧ -(steffenFlexV5 0) 0 < 4 := by
  have h0mem : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hD_pos : 0 < steffenFlexD 0 := by linarith [steffenFlexD_bounds h0mem]
  have hA_pos : 0 < steffenFlexPolyA 0 := by linarith [steffenFlexPolyA_pos h0mem]
  obtain ⟨s31_lo, s31_hi⟩ := sqrt_31_range
  obtain ⟨s166_lo, s166_hi⟩ := sqrt_166_range
  have hs31_nn : 0 ≤ Real.sqrt 31 := Real.sqrt_nonneg _
  have hwy : steffenFlexWy 0 = -17 / 2 := by simp [steffenFlexWy]
  have hwz_lo : 1478 / 100 ≤ steffenFlexWz 0 := by rw [steffenFlexWz, Real.cos_zero]; linarith
  have hwz_hi : steffenFlexWz 0 ≤ 1480 / 100 := by rw [steffenFlexWz, Real.cos_zero]; linarith
  have hD_lo : 290 ≤ steffenFlexD 0 := by rw [steffenFlexD, hwy]; nlinarith
  have hD_hi : steffenFlexD 0 ≤ 292 := by rw [steffenFlexD, hwy]; nlinarith
  have hK1_lo : 141 ≤ steffenFlexK1 0 := by rw [steffenFlexK1, hwy]; nlinarith
  have hK1_hi : steffenFlexK1 0 ≤ 143 := by rw [steffenFlexK1, hwy]; nlinarith
  have hA_lo : 55200 ≤ steffenFlexPolyA 0 := by
    rw [steffenFlexPolyA]
    nlinarith [mul_nonneg (sub_nonneg.mpr hD_lo) (sub_nonneg.mpr hD_hi)]
  have hA_hi : steffenFlexPolyA 0 ≤ 55600 := by rw [steffenFlexPolyA]; nlinarith
  have hB_lo : -1535000 ≤ steffenFlexPolyB 0 := by rw [steffenFlexPolyB]; nlinarith
  have hB_hi : steffenFlexPolyB 0 ≤ -1498000 := by rw [steffenFlexPolyB]; nlinarith
  have hQ_lo : 917000 ≤ steffenFlexPolyQ 0 := by
    rw [steffenFlexPolyQ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hD_lo) (sub_nonneg.mpr hD_hi)]
  have hQ_hi : steffenFlexPolyQ 0 ≤ 920000 := by rw [steffenFlexPolyQ]; nlinarith
  have hsqQ_lo : 957 ≤ Real.sqrt (steffenFlexPolyQ 0) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 957)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqQ_hi : Real.sqrt (steffenFlexPolyQ 0) ≤ 960 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 960)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrP_lo : 68 ≤ steffenFlexRPlus 0 := by
    rw [steffenFlexRPlus, le_div_iff₀ (by positivity)]
    nlinarith
  have hrM_hi : steffenFlexRMinus 0 ≤ -41 := by
    rw [steffenFlexRMinus, div_le_iff₀ (by positivity)]
    nlinarith
  have hK0_lo : 12231 ≤ steffenFlexK0 0 := by rw [steffenFlexK0]; nlinarith
  have hK0_hi : steffenFlexK0 0 ≤ 12302 := by rw [steffenFlexK0]; nlinarith
  refine ⟨?_, ?_⟩
  · simp only [steffenFlexV6, Matrix.cons_val_zero]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · simp only [steffenFlexV5, Matrix.cons_val_zero, neg_div, neg_neg]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- At `t = 0`, `steffenFlexVertex 0` coincides identically with `steffenVertex`. -/
theorem steffenFlexVertex_zero : steffenFlexVertex 0 = steffenVertex := by
  have h0mem : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have h8 : steffenFlexVertex 0 8 = steffenVertex 8 := by
    ext k; fin_cases k; all_goals simp [steffenFlexVertex_def]
    ring
  have h5_eq : steffenFlexV6 0 = steffenVertex 5 := by
    have hv6 := flex_trilat_dists h0mem (steffenFlexRPlus 0) 1
      (flex_r_quad h0mem _ (Or.inr rfl)) (by norm_num)
    have hp_eq : steffenFlexV6 0 = WithLp.toLp 2 ![
        (1 : ℝ) * (steffenFlexK0 0 + steffenFlexK1 0 * steffenFlexRPlus 0) /
          (11 * steffenFlexD 0),
        (44 * steffenFlexWy 0 - steffenFlexWz 0 * steffenFlexRPlus 0) / steffenFlexD 0,
        (44 * steffenFlexWz 0 + steffenFlexWy 0 * steffenFlexRPlus 0) / steffenFlexD 0] := by
      ext k; fin_cases k <;> simp [steffenFlexV6]
    have hv3_eq : WithLp.toLp 2 ![(1 : ℝ) * (11 / 2), 0, 0] = steffenVertex 3 := by
      ext k; fin_cases k <;> simp [steffenVertex_three]
    have h0_eq : steffenFlexVertex 0 0 = steffenVertex 0 := rfl
    rw [← hp_eq, hv3_eq, h0_eq, h8] at hv6
    rcases steffenEq2_dist_iff.mp hv6 with h | h
    · simpa [steffenVertex_five] using h
    · have hlt := flex_zero_branch_signs.1
      rw [h] at hlt
      have h4 := steffenVertex_four_approx.1
      simp only [steffenVertex_four, Matrix.cons_val_zero, abs_lt] at h4
      simp only [Matrix.cons_val_zero] at hlt
      linarith
  have h4_eq : steffenFlexV5 0 = steffenVertex 4 := by
    let p : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![-(steffenFlexV5 0 0), steffenFlexV5 0 1, steffenFlexV5 0 2]
    have hv5 := flex_trilat_dists h0mem (steffenFlexRMinus 0) (-1)
      (flex_r_quad h0mem _ (Or.inl rfl)) (by norm_num)
    have hv5_d1 : dist p (steffenVertex 0) = 10 := by
      have hp0 : dist p (steffenVertex 0) = dist (steffenFlexV5 0) (steffenVertex 0) := by
        have hsq : dist p (steffenVertex 0) ^ 2 =
            dist (steffenFlexV5 0) (steffenVertex 0) ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three,
            Fin.sum_univ_three]
          simp [p, steffenVertex_zero]
        nlinarith [dist_nonneg (x := p) (y := steffenVertex 0),
          dist_nonneg (x := steffenFlexV5 0) (y := steffenVertex 0)]
      have heqv5 : steffenFlexV5 0 = WithLp.toLp 2 ![
          (-1 : ℝ) * (steffenFlexK0 0 + steffenFlexK1 0 * steffenFlexRMinus 0) /
            (11 * steffenFlexD 0),
          (44 * steffenFlexWy 0 - steffenFlexWz 0 * steffenFlexRMinus 0) / steffenFlexD 0,
          (44 * steffenFlexWz 0 + steffenFlexWy 0 * steffenFlexRMinus 0) / steffenFlexD 0] := by
        ext k; fin_cases k <;> simp [steffenFlexV5]
      rw [hp0, heqv5]; exact hv5.1
    have hv5_d3 : dist p (steffenVertex 3) = 5 := by
      have hp3 : dist p (steffenVertex 3) =
          dist (steffenFlexV5 0) (WithLp.toLp 2 ![(-1 : ℝ) * (11 / 2), 0, 0]) := by
        have hsq : dist p (steffenVertex 3) ^ 2 =
            dist (steffenFlexV5 0) (WithLp.toLp 2 ![(-1 : ℝ) * (11 / 2), 0, 0]) ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three,
            Fin.sum_univ_three]
          simp only [p, steffenVertex_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Real.dist_eq, sq_abs]
          ring
        nlinarith [dist_nonneg (x := p) (y := steffenVertex 3),
          dist_nonneg (x := steffenFlexV5 0) (y := WithLp.toLp 2 ![(-1 : ℝ) * (11 / 2), 0, 0])]
      have heqv5 : steffenFlexV5 0 = WithLp.toLp 2 ![
          (-1 : ℝ) * (steffenFlexK0 0 + steffenFlexK1 0 * steffenFlexRMinus 0) /
            (11 * steffenFlexD 0),
          (44 * steffenFlexWy 0 - steffenFlexWz 0 * steffenFlexRMinus 0) / steffenFlexD 0,
          (44 * steffenFlexWz 0 + steffenFlexWy 0 * steffenFlexRMinus 0) / steffenFlexD 0] := by
        ext k; fin_cases k <;> simp [steffenFlexV5]
      rw [hp3, heqv5]; exact hv5.2.1
    have hv5_d8 : dist p (steffenVertex 8) = 12 := by
      have hp8 : dist p (steffenVertex 8) = dist (steffenFlexV5 0) (steffenVertex 8) := by
        have hsq : dist p (steffenVertex 8) ^ 2 =
            dist (steffenFlexV5 0) (steffenVertex 8) ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three,
            Fin.sum_univ_three]
          simp [p, steffenVertex_eight]
        nlinarith [dist_nonneg (x := p) (y := steffenVertex 8),
          dist_nonneg (x := steffenFlexV5 0) (y := steffenVertex 8)]
      have heqv5 : steffenFlexV5 0 = WithLp.toLp 2 ![
          (-1 : ℝ) * (steffenFlexK0 0 + steffenFlexK1 0 * steffenFlexRMinus 0) /
            (11 * steffenFlexD 0),
          (44 * steffenFlexWy 0 - steffenFlexWz 0 * steffenFlexRMinus 0) / steffenFlexD 0,
          (44 * steffenFlexWz 0 + steffenFlexWy 0 * steffenFlexRMinus 0) / steffenFlexD 0] := by
        ext k; fin_cases k <;> simp [steffenFlexV5]
      rw [hp8, heqv5, ← h8]; exact hv5.2.2
    rcases steffenEq2_dist_iff.mp ⟨hv5_d1, hv5_d3, hv5_d8⟩ with h | h
    · have h5 := steffenVertex_five_approx.1
      have hp_lt : p 0 < 4 := by simpa [p] using flex_zero_branch_signs.2
      rw [h] at hp_lt
      simp only [steffenVertex_five, Matrix.cons_val_zero, abs_lt,
        Matrix.cons_val_zero] at h5 hp_lt
      linarith
    · have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) h
      have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) h
      have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) h
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      ext k; fin_cases k
      · dsimp only
        change (steffenFlexV5 0).ofLp 0 = (steffenVertex 4).ofLp 0
        simp only [steffenVertex_four, Matrix.cons_val_zero, WithLp.ofLp_toLp]; linarith
      · dsimp only
        change (steffenFlexV5 0).ofLp 1 = (steffenVertex 4).ofLp 1
        simp only [steffenVertex_four, Matrix.cons_val_one, WithLp.ofLp_toLp]; exact h1
      · dsimp only
        change (steffenFlexV5 0).ofLp 2 = (steffenVertex 4).ofLp 2
        simp only [steffenVertex_four, Matrix.cons_val, WithLp.ofLp_toLp]; exact h2
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · exact h4_eq
  · exact h5_eq
  · ext k; fin_cases k <;> simp [steffenFlexVertex_def, h5_eq]
  · ext k; fin_cases k <;> simp [steffenFlexVertex_def, h4_eq]
  · exact h8

/-- At `t = 0`, `steffenFlex 0` equals `steffenPolyhedron`. -/
theorem steffenFlex_zero : steffenFlex 0 = steffenPolyhedron := by
  rw [steffenFlex_def, steffenFlexVertex_zero, steffenPolyhedron_def]

/-- Continuity of every vertex trajectory `t ↦ steffenFlexVertex t i` on `[-1/2, 1/2]`. -/
theorem continuousOn_steffenFlexVertex (i : Fin 9) :
    ContinuousOn (fun t ↦ steffenFlexVertex t i) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
  have hwy : Continuous steffenFlexWy := by
    unfold steffenFlexWy; fun_prop
  have hwz : Continuous steffenFlexWz := by
    unfold steffenFlexWz; fun_prop
  have hD : Continuous steffenFlexD := by
    unfold steffenFlexD; fun_prop
  have hK0 : Continuous steffenFlexK0 := by
    unfold steffenFlexK0; fun_prop
  have hK1 : Continuous steffenFlexK1 := by
    unfold steffenFlexK1; fun_prop
  have hA : Continuous steffenFlexPolyA := by
    unfold steffenFlexPolyA; fun_prop
  have hB : Continuous steffenFlexPolyB := by
    unfold steffenFlexPolyB; fun_prop
  have hQ : Continuous steffenFlexPolyQ := by
    unfold steffenFlexPolyQ; fun_prop
  have hD_ne : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), steffenFlexD t ≠ 0 :=
    fun t ht ↦ by linarith [steffenFlexD_bounds ht]
  have hA_ne : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), 2 * steffenFlexPolyA t ≠ 0 :=
    fun t ht ↦ by linarith [steffenFlexPolyA_pos ht]
  have hrM : ContinuousOn steffenFlexRMinus (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop)) hA_ne
  have hrP : ContinuousOn steffenFlexRPlus (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop)) hA_ne
  have hcoord : ∀ (f0 f1 f2 : ℝ → ℝ),
      ContinuousOn f0 (Set.Icc (-1 / 2 : ℝ) (1 / 2)) →
      ContinuousOn f1 (Set.Icc (-1 / 2 : ℝ) (1 / 2)) →
      ContinuousOn f2 (Set.Icc (-1 / 2 : ℝ) (1 / 2)) →
      ContinuousOn (fun t ↦ (WithLp.toLp 2 ![f0 t, f1 t, f2 t] : EuclideanSpace ℝ (Fin 3)))
        (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    intro f0 f1 f2 h0 h1 h2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp_continuousOn ?_
    rw [continuousOn_pi]
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
  have hv5 : ContinuousOn steffenFlexV5 (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine hcoord _ _ _ ?_ ?_ ?_
    · exact ((hK0.continuousOn.add (hK1.continuousOn.mul hrM)).neg).div
        (Continuous.continuousOn (by fun_prop)) fun t ht ↦ mul_ne_zero (by norm_num) (hD_ne t ht)
    · exact ((hwy.continuousOn.const_mul 44).sub (hwz.continuousOn.mul hrM)).div
        hD.continuousOn hD_ne
    · exact ((hwz.continuousOn.const_mul 44).add (hwy.continuousOn.mul hrM)).div
        hD.continuousOn hD_ne
  have hv6 : ContinuousOn steffenFlexV6 (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine hcoord _ _ _ ?_ ?_ ?_
    · exact (hK0.continuousOn.add (hK1.continuousOn.mul hrP)).div
        (Continuous.continuousOn (by fun_prop)) fun t ht ↦ mul_ne_zero (by norm_num) (hD_ne t ht)
    · exact ((hwy.continuousOn.const_mul 44).sub (hwz.continuousOn.mul hrP)).div
        hD.continuousOn hD_ne
    · exact ((hwz.continuousOn.const_mul 44).add (hwy.continuousOn.mul hrP)).div
        hD.continuousOn hD_ne
  have hneg_map : ContinuousOn (fun t : ℝ ↦ -t) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    continuous_neg.continuousOn
  have hneg_mem : Set.MapsTo (fun t : ℝ ↦ -t)
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hc_apply (g : ℝ → EuclideanSpace ℝ (Fin 3))
      (hg : ContinuousOn g (Set.Icc (-1 / 2 : ℝ) (1 / 2))) (k : Fin 3) :
      ContinuousOn (fun t ↦ g (-t) k) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).comp_continuousOn hg).comp
      hneg_map hneg_mem
  fin_cases i
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact hv5
  · exact hv6
  · exact hcoord _ _ _ (hc_apply _ hv6 0).neg (hc_apply _ hv6 1).neg (hc_apply _ hv6 2)
  · exact hcoord _ _ _ (hc_apply _ hv5 0).neg (hc_apply _ hv5 1).neg (hc_apply _ hv5 2)
  · exact hcoord _ _ _ continuousOn_const (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop))

private def distSqBoundOk (i j : Fin 9) : Bool :=
  if (i == 0 && j == 8) || (i == 8 && j == 0) || (i == 1 && j == 8) || (i == 8 && j == 1) then
    true
  else
    let dx := ivSub (steffenVertexScaledLo i 0, steffenVertexScaledHi i 0)
      (steffenVertexScaledLo j 0, steffenVertexScaledHi j 0)
    let dy := ivSub (steffenVertexScaledLo i 1, steffenVertexScaledHi i 1)
      (steffenVertexScaledLo j 1, steffenVertexScaledHi j 1)
    let dz := ivSub (steffenVertexScaledLo i 2, steffenVertexScaledHi i 2)
      (steffenVertexScaledLo j 2, steffenVertexScaledHi j 2)
    (ivAdd (ivAdd (ivMul dx dx) (ivMul dy dy)) (ivMul dz dz)).2 <= 29000000000

private lemma distSqBoundOk_all :
    ((List.finRange 9).all fun i ↦ (List.finRange 9).all fun j ↦ distSqBoundOk i j) = true := by
  decide

private lemma dist_steffenVertex_le_zero_eight (i j : Fin 9) :
    dist (steffenVertex i) (steffenVertex j) ≤ dist (steffenVertex 0) (steffenVertex 8) := by
  have h08_sq : (290 : ℝ) < dist (steffenVertex 0) (steffenVertex 8) ^ 2 := by
    have heq : dist (steffenVertex 0) (steffenVertex 8) ^ 2 = steffenFlexD 0 := by
      rw [← steffenFlexVertex_zero, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
      simp only [steffenFlexVertex_def, steffenFlexD, steffenFlexWy, steffenFlexWz,
        steffenVertex_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Real.dist_eq, sq_abs]
      ring
    rw [heq, steffenFlexD_eq_trig, Real.sin_zero, Real.cos_zero]
    obtain ⟨s31_lo, _⟩ := sqrt_31_range
    obtain ⟨s166_lo, _⟩ := sqrt_166_range
    nlinarith
  have h18_eq : dist (steffenVertex 1) (steffenVertex 8) =
      dist (steffenVertex 0) (steffenVertex 8) := by
    have hsq : dist (steffenVertex 1) (steffenVertex 8) ^ 2 =
        dist (steffenVertex 0) (steffenVertex 8) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [steffenVertex_zero, steffenVertex_one, steffenVertex_eight,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.dist_eq, sq_abs]
      ring
    nlinarith [dist_nonneg (x := steffenVertex 1) (y := steffenVertex 8),
      dist_nonneg (x := steffenVertex 0) (y := steffenVertex 8)]
  by_cases h08 : (i = 0 ∧ j = 8) ∨ (i = 8 ∧ j = 0)
  · rcases h08 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact le_rfl; exact (dist_comm _ _).le]
  · by_cases h18 : (i = 1 ∧ j = 8) ∨ (i = 8 ∧ j = 1)
    · rcases h18 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h18_eq.le
      · rw [dist_comm]; exact h18_eq.le
    · have hok := List.all_eq_true.mp (List.all_eq_true.mp distSqBoundOk_all i
        (List.mem_finRange i)) j (List.mem_finRange j)
      simp only [distSqBoundOk] at hok
      have hcond : ((i == 0 && j == 8) || (i == 8 && j == 0) ||
          (i == 1 && j == 8) || (i == 8 && j == 1)) = false := by
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        tauto
      rw [hcond] at hok
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
      have hiv (k : Fin 3) :
          ((ivSub (steffenVertexScaledLo i k, steffenVertexScaledHi i k)
            (steffenVertexScaledLo j k, steffenVertexScaledHi j k)).1 : ℝ) ≤
            10000 * steffenVertex i k - 10000 * steffenVertex j k ∧
          10000 * steffenVertex i k - 10000 * steffenVertex j k ≤
            (ivSub (steffenVertexScaledLo i k, steffenVertexScaledHi i k)
              (steffenVertexScaledLo j k, steffenVertexScaledHi j k)).2 := by
        have bi := steffenVertex_scaled_bounds i k
        have bj := steffenVertex_scaled_bounds j k
        rw [ivSub_def]
        push_cast
        exact ⟨by linarith, by linarith⟩
      have mul_up {a : ℤ × ℤ} {x : ℝ} (hx : (a.1 : ℝ) ≤ x ∧ x ≤ a.2) :
          x ^ 2 ≤ ((ivMul a a).2 : ℝ) := by
        rw [ivMul_def]
        push_cast
        rcases le_total 0 x with hx0 | hx0
        · have h1 : x ^ 2 ≤ (a.2 : ℝ) * a.2 := by nlinarith
          exact le_max_of_le_right (le_max_of_le_right h1)
        · have h1 : x ^ 2 ≤ (a.1 : ℝ) * a.1 := by nlinarith
          exact le_max_of_le_left (le_max_of_le_left h1)
      have hok' :
          ((ivAdd
            (ivAdd
              (ivMul
                (ivSub (steffenVertexScaledLo i 0, steffenVertexScaledHi i 0)
                  (steffenVertexScaledLo j 0, steffenVertexScaledHi j 0))
                (ivSub (steffenVertexScaledLo i 0, steffenVertexScaledHi i 0)
                  (steffenVertexScaledLo j 0, steffenVertexScaledHi j 0)))
              (ivMul
                (ivSub (steffenVertexScaledLo i 1, steffenVertexScaledHi i 1)
                  (steffenVertexScaledLo j 1, steffenVertexScaledHi j 1))
                (ivSub (steffenVertexScaledLo i 1, steffenVertexScaledHi i 1)
                  (steffenVertexScaledLo j 1, steffenVertexScaledHi j 1))))
            (ivMul
              (ivSub (steffenVertexScaledLo i 2, steffenVertexScaledHi i 2)
                (steffenVertexScaledLo j 2, steffenVertexScaledHi j 2))
              (ivSub (steffenVertexScaledLo i 2, steffenVertexScaledHi i 2)
                (steffenVertexScaledLo j 2, steffenVertexScaledHi j 2)))).2 : ℝ) ≤
            29000000000 := by
        exact_mod_cast hok
      rw [ivAdd_def, ivAdd_def] at hok'
      push_cast at hok'
      have hx0 := mul_up (hiv 0)
      have hx1 := mul_up (hiv 1)
      have hx2 := mul_up (hiv 2)
      have hdist_sq : dist (steffenVertex i) (steffenVertex j) ^ 2 ≤ 290 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
        simp only [Real.dist_eq, sq_abs]
        nlinarith
      nlinarith [dist_nonneg (x := steffenVertex i) (y := steffenVertex j),
        dist_nonneg (x := steffenVertex 0) (y := steffenVertex 8)]

/-- The metric diameter of `Set.range steffenPolyhedron` equals
`dist (steffenVertex 0) (steffenVertex 8)`. -/
theorem diam_steffenPolyhedron :
    Metric.diam (Set.range steffenPolyhedron) = dist (steffenVertex 0) (steffenVertex 8) := by
  rw [steffenPolyhedron_def, steffenComplex.diam_range_polyhedralMap_eq_sup']
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun p _ ↦ dist_steffenVertex_le_zero_eight p.1 p.2
  · exact Finset.le_sup' (fun p : Fin 9 × Fin 9 ↦ dist (steffenVertex p.1) (steffenVertex p.2))
      (Finset.mem_univ (0, 8))

/-- For `0 < t < 1/2`, `dist (steffenFlexVertex t 0) (steffenFlexVertex t 8)` strictly exceeds
the diameter of `steffenPolyhedron`. -/
theorem diam_steffenPolyhedron_lt_dist_of_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    Metric.diam (Set.range steffenPolyhedron) <
      dist (steffenFlexVertex t 0) (steffenFlexVertex t 8) := by
  rw [diam_steffenPolyhedron]
  have hsq : dist (steffenVertex 0) (steffenVertex 8) ^ 2 <
      dist (steffenFlexVertex t 0) (steffenFlexVertex t 8) ^ 2 := by
    have h0 : dist (steffenVertex 0) (steffenVertex 8) ^ 2 = steffenFlexD 0 := by
      rw [← steffenFlexVertex_zero, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
      simp only [steffenFlexVertex_def, steffenFlexD, steffenFlexWy, steffenFlexWz,
        steffenVertex_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Real.dist_eq, sq_abs]
      ring
    have ht_sq : dist (steffenFlexVertex t 0) (steffenFlexVertex t 8) ^ 2 = steffenFlexD t := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
      simp only [steffenFlexVertex_def, steffenFlexD, steffenFlexWy, steffenFlexWz,
        steffenVertex_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Real.dist_eq, sq_abs]
      ring
    rw [h0, ht_sq, steffenFlexD_eq_trig, steffenFlexD_eq_trig, Real.sin_zero, Real.cos_zero]
    have hsin_eq : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      simpa [two_mul] using Real.sin_two_mul (t / 2)
    have hcos_eq : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (t / 2)
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h1
      linarith
    have hsin_half_pos : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.two_le_pi])
    have hsin_half_le : Real.sin (t / 2) ≤ 1 / 4 := by
      exact (Real.sin_le (by linarith)).trans (by linarith)
    have hcos_half_ge : 31 / 32 ≤ Real.cos (t / 2) := by
      have h := Real.one_sub_sq_div_two_le_cos (x := t / 2)
      nlinarith
    obtain ⟨_, s166_hi⟩ := sqrt_166_range
    have hs31 : 0 < Real.sqrt 31 := by positivity
    have hcomb : 0 < 17 * Real.cos (t / 2) - Real.sqrt 166 * Real.sin (t / 2) := by nlinarith
    have hprod :
        0 < 2 * Real.sin (t / 2) * (17 * Real.cos (t / 2) - Real.sqrt 166 * Real.sin (t / 2)) :=
      mul_pos (by positivity) hcomb
    have hdiff : (367 / 2 + 51 / 2 * Real.sqrt 31 * Real.sin t +
          3 / 2 * Real.sqrt 31 * Real.sqrt 166 * Real.cos t) -
        (367 / 2 + 51 / 2 * Real.sqrt 31 * 0 +
          3 / 2 * Real.sqrt 31 * Real.sqrt 166 * 1) =
        (3 / 2 * Real.sqrt 31) *
          (2 * Real.sin (t / 2) * (17 * Real.cos (t / 2) - Real.sqrt 166 * Real.sin (t / 2))) := by
      rw [hsin_eq, show Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 by linarith [hcos_eq]]
      ring
    nlinarith [mul_pos (by positivity : 0 < (3 / 2 : ℝ) * Real.sqrt 31) hprod]
  nlinarith [dist_nonneg (x := steffenVertex 0) (y := steffenVertex 8),
    dist_nonneg (x := steffenFlexVertex t 0) (y := steffenFlexVertex t 8)]

/-- For `-1/2 < t < 0`, `dist (steffenFlexVertex t 1) (steffenFlexVertex t 8)` strictly exceeds
the diameter of `steffenPolyhedron`. -/
theorem diam_steffenPolyhedron_lt_dist_of_neg {t : ℝ} (ht0 : -1 / 2 < t) (ht1 : t < 0) :
    Metric.diam (Set.range steffenPolyhedron) <
      dist (steffenFlexVertex t 1) (steffenFlexVertex t 8) := by
  obtain ⟨hv1_rz, _, _, _, _, hv8_rz⟩ := steffenFlexVertex_rotateZ t
  rw [hv1_rz, hv8_rz, dist_steffenRotateZ]
  exact diam_steffenPolyhedron_lt_dist_of_pos (by linarith) (by linarith)

/-- For every nonzero `t ∈ (-1/2, 1/2)`, `Set.range (steffenFlex t)` is not globally congruent
to `Set.range steffenPolyhedron`. -/
theorem not_areCongruent_steffenFlex_of_ne_zero {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
    (ht0 : t ≠ 0) :
    ¬ (Set.range (steffenFlex t)).AreCongruent (Set.range steffenPolyhedron) := by
  intro hcong
  have hdiam_eq := hcong.diam_eq
  rcases lt_or_gt_of_ne ht0 with hn | hp
  · have hlt := diam_steffenPolyhedron_lt_dist_of_neg ht.1 hn
    have hle : dist (steffenFlexVertex t 1) (steffenFlexVertex t 8) ≤
        Metric.diam (Set.range (steffenFlex t)) := by
      refine Metric.dist_le_diam_of_mem
        (by rw [steffenFlex_def]; exact steffenComplex.isBounded_range_polyhedralMap _) ?_ ?_
      · exact ⟨steffenComplex.vertex 1, steffenFlex_vertex t 1⟩
      · exact ⟨steffenComplex.vertex 8, steffenFlex_vertex t 8⟩
    linarith
  · have hlt := diam_steffenPolyhedron_lt_dist_of_pos hp ht.2
    have hle : dist (steffenFlexVertex t 0) (steffenFlexVertex t 8) ≤
        Metric.diam (Set.range (steffenFlex t)) := by
      refine Metric.dist_le_diam_of_mem
        (by rw [steffenFlex_def]; exact steffenComplex.isBounded_range_polyhedralMap _) ?_ ?_
      · exact ⟨steffenComplex.vertex 0, steffenFlex_vertex t 0⟩
      · exact ⟨steffenComplex.vertex 8, steffenFlex_vertex t 8⟩
    linarith

/-- `steffenFlex` is a continuous nontrivial flex of `steffenPolyhedron` on `(-1/2, 1/2)`. -/
theorem steffenFlex_isFlexOf :
    steffenComplex.IsFlexOf steffenPolyhedron (1 / 2) steffenFlex := by
  rw [steffenPolyhedron_def]
  exact AbstractSimplicialComplex.IsFlexOf.of_vertexFamily steffenComplex (v₀ := steffenVertex)
    (V := steffenFlexVertex) (ε := (1 / 2 : ℝ)) (by norm_num) steffenFlexVertex_zero
    (fun i ↦ (continuousOn_steffenFlexVertex i).mono fun _ ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht σ hσ ↦
      steffenFlexVertex_affineIndependent_of_mem_steffenComplex
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ σ hσ)
    (fun t ht σ hσ i hi j hj ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · have hm : ({i, j} : Finset (Fin 9)) ∈ steffenComplex := by
          refine steffenComplex.isRelLowerSet_faces.mem_of_le hσ ?_ (Finset.insert_nonempty _ _)
          rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hi, hj⟩
        rw [dist_steffenFlexVertex_eq_steffenEdgeLength
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ i j hm hij,
          dist_steffenVertex_eq_steffenEdgeLength i j hm hij])
    (fun t ht ht0 heq ↦ by
      change Metric.diam (Set.range (steffenFlex t)) =
        Metric.diam (Set.range steffenPolyhedron) at heq
      rcases lt_or_gt_of_ne ht0 with hn | hp
      · have hlt := diam_steffenPolyhedron_lt_dist_of_neg (by linarith [ht.1]) hn
        have hle : dist (steffenFlexVertex t 1) (steffenFlexVertex t 8) ≤
            Metric.diam (Set.range (steffenFlex t)) :=
          Metric.dist_le_diam_of_mem
            (by rw [steffenFlex_def]; exact steffenComplex.isBounded_range_polyhedralMap _)
            ⟨steffenComplex.vertex 1, steffenFlex_vertex t 1⟩
            ⟨steffenComplex.vertex 8, steffenFlex_vertex t 8⟩
        linarith
      · have hlt := diam_steffenPolyhedron_lt_dist_of_pos hp ht.2
        have hle : dist (steffenFlexVertex t 0) (steffenFlexVertex t 8) ≤
            Metric.diam (Set.range (steffenFlex t)) :=
          Metric.dist_le_diam_of_mem
            (by rw [steffenFlex_def]; exact steffenComplex.isBounded_range_polyhedralMap _)
            ⟨steffenComplex.vertex 0, steffenFlex_vertex t 0⟩
            ⟨steffenComplex.vertex 8, steffenFlex_vertex t 8⟩
        linarith)

/-- Steffen's polyhedron $S_0$ (`steffenPolyhedron`) is a flexible polyhedron in $\mathbb{R}^3$. -/
theorem steffenPolyhedron_isFlexible :
    steffenComplex.IsFlexiblePolyhedron steffenPolyhedron :=
  ⟨steffenPolyhedron_isPolyhedron, 1 / 2, steffenFlex, steffenFlex_isFlexOf⟩

/-! ### Section 6 Constant Volume Along the Flex $\{S_t\}$ -/

private lemma det3_of_fn_flex (a b c : Fin 3 → ℝ) :
    Matrix.det ![a, b, c] = a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2
      + a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0 :=
  Matrix.det_fin_three (Matrix.of ![a, b, c])

private lemma signedTriOriginVol_rotateZ_flex (a b c : EuclideanSpace ℝ (Fin 3)) :
    EuclideanGeometry.signedTriOriginVol
        ![(steffenRotateZ a).ofLp, (steffenRotateZ b).ofLp, (steffenRotateZ c).ofLp] =
      EuclideanGeometry.signedTriOriginVol ![a.ofLp, b.ofLp, c.ofLp] := by
  rw [EuclideanGeometry.signedTriOriginVol_def, EuclideanGeometry.signedTriOriginVol_def,
    det3_of_fn_flex, det3_of_fn_flex]
  simp only [steffenRotateZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    WithLp.ofLp_toLp]
  ring

private lemma steffen_flex_bricard_lobe_signedVol_eq_zero {t : ℝ}
    (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    EuclideanGeometry.signedTriOriginVol
        ![(steffenFlexVertex t 0).ofLp, (steffenFlexVertex t 2).ofLp,
          (steffenFlexVertex t 4).ofLp] +
      EuclideanGeometry.signedTriOriginVol
        ![(steffenFlexVertex t 0).ofLp, (steffenFlexVertex t 4).ofLp,
          (steffenFlexVertex t 5).ofLp] +
      EuclideanGeometry.signedTriOriginVol
        ![(steffenFlexVertex t 0).ofLp, (steffenFlexVertex t 5).ofLp,
          (steffenFlexVertex t 3).ofLp] +
      EuclideanGeometry.signedTriOriginVol
        ![(steffenFlexVertex t 2).ofLp, (steffenFlexVertex t 8).ofLp,
          (steffenFlexVertex t 4).ofLp] +
      EuclideanGeometry.signedTriOriginVol
        ![(steffenFlexVertex t 4).ofLp, (steffenFlexVertex t 8).ofLp,
          (steffenFlexVertex t 5).ofLp] +
      EuclideanGeometry.signedTriOriginVol
        ![(steffenFlexVertex t 3).ofLp, (steffenFlexVertex t 5).ofLp,
          (steffenFlexVertex t 8).ofLp] = 0 := by
  have hD : steffenFlexD t ≠ 0 := by linarith [steffenFlexD_bounds ht]
  have hA : steffenFlexPolyA t ≠ 0 := by linarith [steffenFlexPolyA_pos ht]
  obtain ⟨hsum, hprod⟩ := flex_vieta ht
  have hsum' : steffenFlexPolyA t * (steffenFlexRMinus t + steffenFlexRPlus t) =
      -steffenFlexPolyB t := by
    rw [hsum]
    field_simp [hA]
  have hprod2 : 2 * steffenFlexPolyA t * (steffenFlexRMinus t * steffenFlexRPlus t) =
      (1936 + 96 * steffenFlexD t) * (3872 - 50 * steffenFlexD t) := by
    rw [hprod, steffenFlexPolyC]
    field_simp [hA]
  have hwy : (3 * Real.sqrt 31 / 2) * Real.sin t = -17 / 2 - steffenFlexWy t := by
    rw [steffenFlexWy]; ring
  have hwz : -(3 * Real.sqrt 31 / 2) * Real.cos t = Real.sqrt 166 / 2 - steffenFlexWz t := by
    rw [steffenFlexWz]; ring
  have hD_def : steffenFlexWy t ^ 2 + steffenFlexWz t ^ 2 = steffenFlexD t := rfl
  simp only [EuclideanGeometry.signedTriOriginVol_def, det3_of_fn_flex, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, steffenFlexVertex_def, steffenVertex_zero,
    steffenVertex_two, steffenVertex_three, steffenFlexV5, steffenFlexV6, WithLp.ofLp_toLp,
    hwy, hwz]
  field_simp [hD]
  rw [steffenFlexPolyA, steffenFlexPolyB] at hsum'
  rw [steffenFlexPolyA] at hprod2
  rw [steffenFlexK0]
  apply mul_right_cancel₀ hA
  rw [zero_mul, steffenFlexPolyA]
  linear_combination
    (4 * steffenFlexD t * (1936 + 96 * steffenFlexD t)) * hsum' +
    (4 * steffenFlexD t * steffenFlexK1 t) * hprod2 +
    (-steffenFlexD t ^ 2 + 488 * steffenFlexD t - 1936) *
      ((384 * steffenFlexD t + 7744) * (steffenFlexRMinus t + steffenFlexRPlus t) +
        8 * steffenFlexK1 t * (steffenFlexRMinus t * steffenFlexRPlus t)) * hD_def

/-- The signed volume enclosed by `steffenFlexVertex t` is identically equal to
`187 * √83 / (6 * √2)` for all `t ∈ [-1/2, 1/2]`. -/
theorem steffenSignedVolume_steffenFlexVertex {t : ℝ}
    (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    steffenSignedVolume (steffenFlexVertex t) = 187 * Real.sqrt 83 / (6 * Real.sqrt 2) := by
  have heq (a b c : Fin 9) :
      (fun k : Fin 3 ↦ (steffenFlexVertex t (![a, b, c] k)).ofLp) =
        ![(steffenFlexVertex t a).ofLp, (steffenFlexVertex t b).ofLp,
          (steffenFlexVertex t c).ofLp] := by
    ext k j; fin_cases k <;> rfl
  have hnt : -t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hlobe1 := steffen_flex_bricard_lobe_signedVol_eq_zero ht
  have hlobe1_neg := steffen_flex_bricard_lobe_signedVol_eq_zero hnt
  obtain ⟨hv1_rz, hv2_rz, hv3_rz, hv6_rz, hv7_rz, hv8_rz⟩ := steffenFlexVertex_rotateZ t
  have hlobe2 :
      EuclideanGeometry.signedTriOriginVol
          ![(steffenFlexVertex t 1).ofLp, (steffenFlexVertex t 6).ofLp,
            (steffenFlexVertex t 2).ofLp] +
        EuclideanGeometry.signedTriOriginVol
          ![(steffenFlexVertex t 1).ofLp, (steffenFlexVertex t 7).ofLp,
            (steffenFlexVertex t 6).ofLp] +
        EuclideanGeometry.signedTriOriginVol
          ![(steffenFlexVertex t 1).ofLp, (steffenFlexVertex t 3).ofLp,
            (steffenFlexVertex t 7).ofLp] +
        EuclideanGeometry.signedTriOriginVol
          ![(steffenFlexVertex t 2).ofLp, (steffenFlexVertex t 6).ofLp,
            (steffenFlexVertex t 8).ofLp] +
        EuclideanGeometry.signedTriOriginVol
          ![(steffenFlexVertex t 6).ofLp, (steffenFlexVertex t 7).ofLp,
            (steffenFlexVertex t 8).ofLp] +
        EuclideanGeometry.signedTriOriginVol
          ![(steffenFlexVertex t 3).ofLp, (steffenFlexVertex t 8).ofLp,
            (steffenFlexVertex t 7).ofLp] = 0 := by
    rw [hv1_rz, hv6_rz, hv7_rz,
      show ![(steffenRotateZ (steffenFlexVertex (-t) 0)).ofLp,
          (steffenRotateZ (steffenFlexVertex (-t) 5)).ofLp,
          (steffenFlexVertex t 2).ofLp] =
        ![(steffenRotateZ (steffenFlexVertex (-t) 0)).ofLp,
          (steffenRotateZ (steffenFlexVertex (-t) 5)).ofLp,
          (steffenRotateZ (steffenFlexVertex (-t) 3)).ofLp] by rw [← hv2_rz],
      show ![(steffenRotateZ (steffenFlexVertex (-t) 0)).ofLp, (steffenFlexVertex t 3).ofLp,
          (steffenRotateZ (steffenFlexVertex (-t) 4)).ofLp] =
        ![(steffenRotateZ (steffenFlexVertex (-t) 0)).ofLp,
          (steffenRotateZ (steffenFlexVertex (-t) 2)).ofLp,
          (steffenRotateZ (steffenFlexVertex (-t) 4)).ofLp] by rw [← hv3_rz],
      show ![(steffenFlexVertex t 2).ofLp,
          (steffenRotateZ (steffenFlexVertex (-t) 5)).ofLp,
          (steffenFlexVertex t 8).ofLp] =
        ![(steffenRotateZ (steffenFlexVertex (-t) 3)).ofLp,
          (steffenRotateZ (steffenFlexVertex (-t) 5)).ofLp,
          (steffenRotateZ (steffenFlexVertex (-t) 8)).ofLp] by rw [← hv2_rz, ← hv8_rz],
      show ![(steffenRotateZ (steffenFlexVertex (-t) 5)).ofLp,
          (steffenRotateZ (steffenFlexVertex (-t) 4)).ofLp,
          (steffenFlexVertex t 8).ofLp] =
        ![(steffenRotateZ (steffenFlexVertex (-t) 5)).ofLp,
          (steffenRotateZ (steffenFlexVertex (-t) 4)).ofLp,
          (steffenRotateZ (steffenFlexVertex (-t) 8)).ofLp] by rw [← hv8_rz],
      show ![(steffenFlexVertex t 3).ofLp, (steffenFlexVertex t 8).ofLp,
          (steffenRotateZ (steffenFlexVertex (-t) 4)).ofLp] =
        ![(steffenRotateZ (steffenFlexVertex (-t) 2)).ofLp,
          (steffenRotateZ (steffenFlexVertex (-t) 8)).ofLp,
          (steffenRotateZ (steffenFlexVertex (-t) 4)).ofLp] by rw [← hv3_rz, ← hv8_rz]]
    simp only [signedTriOriginVol_rotateZ_flex]
    have hcyc :
        EuclideanGeometry.signedTriOriginVol
          ![(steffenFlexVertex (-t) 5).ofLp, (steffenFlexVertex (-t) 4).ofLp,
            (steffenFlexVertex (-t) 8).ofLp] =
        EuclideanGeometry.signedTriOriginVol
          ![(steffenFlexVertex (-t) 4).ofLp, (steffenFlexVertex (-t) 8).ofLp,
            (steffenFlexVertex (-t) 5).ofLp] := by
      simp only [EuclideanGeometry.signedTriOriginVol_def, det3_of_fn_flex, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    linarith [hlobe1_neg, hcyc]
  have htop :
      EuclideanGeometry.signedTriOriginVol
          ![(steffenFlexVertex t 0).ofLp, (steffenFlexVertex t 1).ofLp,
            (steffenFlexVertex t 2).ofLp] +
        EuclideanGeometry.signedTriOriginVol
          ![(steffenFlexVertex t 0).ofLp, (steffenFlexVertex t 3).ofLp,
            (steffenFlexVertex t 1).ofLp] =
        187 * Real.sqrt 83 / (6 * Real.sqrt 2) := by
    have hs166 : Real.sqrt 166 = Real.sqrt 2 * Real.sqrt 83 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [EuclideanGeometry.signedTriOriginVol_def, det3_of_fn_flex, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, steffenFlexVertex_def, steffenVertex_zero,
      steffenVertex_one, steffenVertex_two, steffenVertex_three, WithLp.ofLp_toLp]
    rw [hs166]
    field_simp [h2]
    ring_nf
    rw [hsq2]
    ring
  rw [steffenSignedVolume_def, steffenOrientedFaces_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, heq]
  linarith [htop, hlobe1, hlobe2]

/-- The enclosed volume `steffenVolume (steffenFlexVertex t)` equals `187 * √83 / (6 * √2)`
for all `t ∈ [-1/2, 1/2]`. -/
theorem steffenVolume_steffenFlexVertex {t : ℝ}
    (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    steffenVolume (steffenFlexVertex t) = 187 * Real.sqrt 83 / (6 * Real.sqrt 2) := by
  rw [steffenVolume_def, steffenSignedVolume_steffenFlexVertex ht, abs_of_nonneg (by positivity)]

/-- Exact volume along this flex: the volume of $S_t$ equals the volume of $S_0$ for all
`t ∈ [-1/2, 1/2]`, by the explicit computation above. -/
theorem steffenVolume_steffenFlexVertex_eq_const {t : ℝ}
    (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    steffenVolume (steffenFlexVertex t) = steffenVolume steffenVertex := by
  rw [steffenVolume_steffenFlexVertex ht, steffenVolume_steffenVertex]

end

end SteffenPolyhedron
