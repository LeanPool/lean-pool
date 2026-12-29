/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
/- Copied from https://github.com/google-deepmind/formal-papers-2025,
commit 2b76adaaed316373e74e4d8467083fc1f8d8b6c7:
  `arxiv/2508.02392/Papers/arxiv_2508_02392/FlexEmbeddedness.lean`.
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

public import LeanPool.SteffenPolyhedron.Flex

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Embeddedness and Self-Intersection Thresholds Along the Flex (`arXiv:2508.02392`)

Formalization of Section 5 of Alexandrov and Volokitin (`arXiv:2508.02392v1`):

1. **Continuity embeddedness** (`exists_pos_forall_isEmbeddedPolyhedron_steffenFlex`): since the
   symbolic determinant inequalities certifying embeddedness of $S_0$ at $t = 0$ are strict, there
   exists $\varepsilon > 0$ such that $S_t$ is embedded for every
   $t \in (-\varepsilon, \varepsilon)$.
2. **Reflection symmetry** (`isEmbeddedPolyhedron_steffenFlex_neg_iff`): $S_{-t}$ is congruent to
   $S_t$ via $180^\circ$ rotation around the $z$-axis and vertex involution, so $S_{-t}$ is
   embedded if and only if $S_t$ is embedded.
3. **Symbolic embeddedness at $t = \pm \arcsin(9/40)$** (`steffenFlex_isEmbedded_at_arcsin_9_40`,
   `steffenFlex_isEmbedded_at_neg_arcsin_9_40`, `thirteen_deg_lt_arcsin_9_40`): verified
   symbolically using integer-scaled interval arithmetic (`S = 1000`). These two configurations
   have angle magnitude greater than $13^\circ$.
4. **Self-intersection at $t = \arcsin(19/80)$** (`steffenFlex_intersectBeta_edge12_tri678`,
   `steffenFlex_intersectBeta_edge67_tri012`, `steffenFlex_not_isEmbedded_at_arcsin_19_80`):
   verified symbolically using integer-scaled interval arithmetic (`S = 10000`), proving that
   the edge $\{v_2(t), v_3(t)\}$ intersects the face $\{v_7(t), v_8(t), v_9(t)\}$ and the edge
   $\{v_7(t), v_8(t)\}$ intersects the face $\{v_1(t), v_2(t), v_3(t)\}$.

## Main declarations

- `SteffenPolyhedron.exists_pos_forall_isEmbeddedPolyhedron_steffenFlex`:
  existence of an open interval $(-\varepsilon, \varepsilon)$ on which $S_t$ is embedded.
- `SteffenPolyhedron.isEmbeddedPolyhedron_steffenFlex_neg_iff`:
  equivalence of embeddedness for $S_{-t}$ and $S_t$.
- `SteffenPolyhedron.thirteen_deg_lt_arcsin_9_40`,
  `SteffenPolyhedron.steffenFlex_isEmbedded_at_arcsin_9_40`,
  `SteffenPolyhedron.steffenFlex_isEmbedded_at_neg_arcsin_9_40`:
  symbolic certification that $S_t$ is embedded at $t = \pm \arcsin(9/40)$ and $13^\circ <
  \arcsin(9/40)$.
- `SteffenPolyhedron.steffenFlex_intersectBeta_edge12_tri678`,
  `SteffenPolyhedron.steffenFlex_intersectBeta_edge67_tri012`,
  `SteffenPolyhedron.steffenFlex_not_isEmbedded_at_arcsin_19_80`:
  symbolic certification of the two self-intersections of $S_t$ at $t = \arcsin(19/80)$.

## Source correspondence

- `av_steffen.tex` (`arXiv:2508.02392v1`):
  - `\label{sec5}` (continuity embeddedness):
    `exists_pos_forall_isEmbeddedPolyhedron_steffenFlex`.
  - `\label{sec5}` ($t = \pm \arcsin(9/40)$ and $13^\circ$):
    `thirteen_deg_lt_arcsin_9_40`, `steffenFlex_isEmbedded_at_arcsin_9_40`,
    `steffenFlex_isEmbedded_at_neg_arcsin_9_40`.
  - `\label{sec5}` ($t = \arcsin(19/80)$ self-intersections):
    `steffenFlex_intersectBeta_edge12_tri678`, `steffenFlex_intersectBeta_edge67_tri012`,
    `steffenFlex_not_isEmbedded_at_arcsin_19_80`.

## Formalization Notes

Section 5 tests the sample configurations numerically. The upstream Lean development certifies
those configurations exactly and proves embeddedness on an unspecified open neighborhood of
zero. See `Errata.lean` for the displacement calculation at the smaller sample angle.
-/

namespace SteffenPolyhedron

public section

/-! ### Continuity Embeddedness in a Neighborhood of $t = 0$ -/

private lemma box0_clean_first :
    ((steffenEdgePairs.take 11).all fun δ ↦
      steffenTriangleTuples.all fun Δ ↦
        let st := classifyEdgeTriIv steffenVertexScaledLo steffenVertexScaledHi δ Δ
        st != EdgeTriStatus.undecided && st != EdgeTriStatus.intersectBeta) = true := by
  decide

private lemma box0_clean_second :
    ((steffenEdgePairs.drop 11).all fun δ ↦
      steffenTriangleTuples.all fun Δ ↦
        let st := classifyEdgeTriIv steffenVertexScaledLo steffenVertexScaledHi δ Δ
        st != EdgeTriStatus.undecided && st != EdgeTriStatus.intersectBeta) = true := by
  decide

private lemma box0_all_clean :
    ∀ δ ∈ steffenEdgePairs, ∀ Δ ∈ steffenTriangleTuples,
      classifyEdgeTriIv steffenVertexScaledLo steffenVertexScaledHi δ Δ ≠
        EdgeTriStatus.undecided ∧
      classifyEdgeTriIv steffenVertexScaledLo steffenVertexScaledHi δ Δ ≠
        EdgeTriStatus.intersectBeta := by
  have hall : (steffenEdgePairs.all fun δ ↦
      steffenTriangleTuples.all fun Δ ↦
        let st := classifyEdgeTriIv steffenVertexScaledLo steffenVertexScaledHi δ Δ
        st != EdgeTriStatus.undecided && st != EdgeTriStatus.intersectBeta) = true := by
    rw [← List.take_append_drop 11 steffenEdgePairs, List.all_append, box0_clean_first,
      box0_clean_second]
    rfl
  intro δ hδ Δ hΔ
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall δ hδ) Δ hΔ
  simp only [Bool.and_eq_true, bne_iff_ne] at h1
  exact h1

private lemma ivMul_bounds {x y : ℤ × ℤ} {u v : ℝ}
    (hu : (x.1 : ℝ) ≤ u ∧ u ≤ (x.2 : ℝ)) (hv : (y.1 : ℝ) ≤ v ∧ v ≤ (y.2 : ℝ)) :
    ((ivMul x y).1 : ℝ) ≤ u * v ∧ u * v ≤ ((ivMul x y).2 : ℝ) := by
  rw [ivMul_def]; push_cast
  have stepX (r : ℝ) :
      min ((x.1 : ℝ) * r) ((x.2 : ℝ) * r) ≤ u * r ∧
      u * r ≤ max ((x.1 : ℝ) * r) ((x.2 : ℝ) * r) := by
    rcases le_total 0 r with hr | hr
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hu.1 hr),
        le_trans (mul_le_mul_of_nonneg_right hu.2 hr) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hu.2 hr),
        le_trans (mul_le_mul_of_nonpos_right hu.1 hr) (le_max_left _ _)⟩
  have stepY (r : ℝ) :
      min (r * (y.1 : ℝ)) (r * (y.2 : ℝ)) ≤ r * v ∧
      r * v ≤ max (r * (y.1 : ℝ)) (r * (y.2 : ℝ)) := by
    rcases le_total 0 r with hr | hr
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hv.1 hr),
        le_trans (mul_le_mul_of_nonneg_left hv.2 hr) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hv.2 hr),
        le_trans (mul_le_mul_of_nonpos_left hv.1 hr) (le_max_left _ _)⟩
  exact ⟨le_trans (min_le_min (stepY x.1).1 (stepY x.2).1) (stepX v).1,
    le_trans (stepX v).2 (max_le_max (stepY x.1).2 (stepY x.2).2)⟩

private lemma tetDet3_steffenVertex_pos_of_ivSign_eq_one {a b c d : Fin 9}
    (h : ivSign (tetDet3Iv steffenVertexScaledLo steffenVertexScaledHi a b c d) = 1) :
    0 < tetDet3 (steffenVertex a) (steffenVertex b) (steffenVertex c) (steffenVertex d) := by
  have hmem : ((tetDet3Iv steffenVertexScaledLo steffenVertexScaledHi a b c d).1 : ℝ) ≤
      (10000 : ℝ) ^ 3 *
        tetDet3 (steffenVertex a) (steffenVertex b) (steffenVertex c) (steffenVertex d) := by
    have h1 := steffenVertex_scaled_bounds
    have hsmul := tetDet3_smul 10000
      (steffenVertex a) (steffenVertex b) (steffenVertex c) (steffenVertex d)
    rw [← hsmul, tetDet3Iv_def]
    have ivAdd_lo {x y : ℤ × ℤ} {u v : ℝ} (hu : (x.1 : ℝ) ≤ u) (hv : (y.1 : ℝ) ≤ v) :
        ((ivAdd x y).1 : ℝ) ≤ u + v := by
      rw [ivAdd_def]; push_cast; linarith
    have ivSub_lo {x y : ℤ × ℤ} {u v : ℝ} (hu : (x.1 : ℝ) ≤ u) (hv : v ≤ (y.2 : ℝ)) :
        ((ivSub x y).1 : ℝ) ≤ u - v := by
      rw [ivSub_def]; push_cast; linarith
    have ivSub_hi {x y : ℤ × ℤ} {u v : ℝ} (hu : u ≤ (x.2 : ℝ)) (hv : (y.1 : ℝ) ≤ v) :
        u - v ≤ ((ivSub x y).2 : ℝ) := by
      rw [ivSub_def]; push_cast; linarith
    have sb (i : Fin 9) (k : Fin 3) :
        ((steffenVertexScaledLo i k, steffenVertexScaledHi i k).1 : ℝ) ≤
          ((10000 : ℝ) • steffenVertex i) k ∧
        ((10000 : ℝ) • steffenVertex i) k ≤
          ((steffenVertexScaledLo i k, steffenVertexScaledHi i k).2 : ℝ) := by
      simpa [PiLp.smul_apply, smul_eq_mul] using h1 i k
    have sdiff (i j : Fin 9) (k : Fin 3) :
        ((ivSub (steffenVertexScaledLo i k, steffenVertexScaledHi i k)
          (steffenVertexScaledLo j k, steffenVertexScaledHi j k)).1 : ℝ) ≤
          ((10000 : ℝ) • steffenVertex i) k - ((10000 : ℝ) • steffenVertex j) k ∧
        ((10000 : ℝ) • steffenVertex i) k - ((10000 : ℝ) • steffenVertex j) k ≤
          ((ivSub (steffenVertexScaledLo i k, steffenVertexScaledHi i k)
            (steffenVertexScaledLo j k, steffenVertexScaledHi j k)).2 : ℝ) :=
      ⟨ivSub_lo (sb i k).1 (sb j k).2, ivSub_hi (sb i k).2 (sb j k).1⟩
    rw [tetDet3_expand]
    refine ivAdd_lo (ivSub_lo
      (ivMul_bounds (sdiff b a 0) ⟨ivSub_lo
        (ivMul_bounds (sdiff c a 1) (sdiff d a 2)).1
        (ivMul_bounds (sdiff c a 2) (sdiff d a 1)).2,
        ivSub_hi (ivMul_bounds (sdiff c a 1) (sdiff d a 2)).2
          (ivMul_bounds (sdiff c a 2) (sdiff d a 1)).1⟩).1
      (ivMul_bounds (sdiff b a 1) ⟨ivSub_lo
        (ivMul_bounds (sdiff c a 0) (sdiff d a 2)).1
        (ivMul_bounds (sdiff c a 2) (sdiff d a 0)).2,
        ivSub_hi (ivMul_bounds (sdiff c a 0) (sdiff d a 2)).2
          (ivMul_bounds (sdiff c a 2) (sdiff d a 0)).1⟩).2)
      (ivMul_bounds (sdiff b a 2) ⟨ivSub_lo
        (ivMul_bounds (sdiff c a 0) (sdiff d a 1)).1
        (ivMul_bounds (sdiff c a 1) (sdiff d a 0)).2,
        ivSub_hi (ivMul_bounds (sdiff c a 0) (sdiff d a 1)).2
          (ivMul_bounds (sdiff c a 1) (sdiff d a 0)).1⟩).1
  rw [ivSign_def] at h
  split_ifs at h with hpos hneg
  · have hpos' :
        (0 : ℝ) < ((tetDet3Iv steffenVertexScaledLo steffenVertexScaledHi a b c d).1 : ℝ) := by
      exact_mod_cast hpos
    have hmul : 0 < (10000 : ℝ) ^ 3 *
        tetDet3 (steffenVertex a) (steffenVertex b) (steffenVertex c) (steffenVertex d) :=
      lt_of_lt_of_le hpos' hmem
    exact pos_of_mul_pos_right hmul (by positivity)
  · simp at h

private lemma tetDet3_steffenVertex_neg_of_ivSign_eq_neg_one {a b c d : Fin 9}
    (h : ivSign (tetDet3Iv steffenVertexScaledLo steffenVertexScaledHi a b c d) = -1) :
    tetDet3 (steffenVertex a) (steffenVertex b) (steffenVertex c) (steffenVertex d) < 0 := by
  have hmem :
      (10000 : ℝ) ^ 3 *
        tetDet3 (steffenVertex a) (steffenVertex b) (steffenVertex c) (steffenVertex d) ≤
      ((tetDet3Iv steffenVertexScaledLo steffenVertexScaledHi a b c d).2 : ℝ) := by
    have h1 := steffenVertex_scaled_bounds
    have hsmul := tetDet3_smul 10000
      (steffenVertex a) (steffenVertex b) (steffenVertex c) (steffenVertex d)
    rw [← hsmul, tetDet3Iv_def]
    have ivAdd_hi {x y : ℤ × ℤ} {u v : ℝ} (hu : u ≤ (x.2 : ℝ)) (hv : v ≤ (y.2 : ℝ)) :
        u + v ≤ ((ivAdd x y).2 : ℝ) := by
      rw [ivAdd_def]; push_cast; linarith
    have ivSub_lo {x y : ℤ × ℤ} {u v : ℝ} (hu : (x.1 : ℝ) ≤ u) (hv : v ≤ (y.2 : ℝ)) :
        ((ivSub x y).1 : ℝ) ≤ u - v := by
      rw [ivSub_def]; push_cast; linarith
    have ivSub_hi {x y : ℤ × ℤ} {u v : ℝ} (hu : u ≤ (x.2 : ℝ)) (hv : (y.1 : ℝ) ≤ v) :
        u - v ≤ ((ivSub x y).2 : ℝ) := by
      rw [ivSub_def]; push_cast; linarith
    have sb (i : Fin 9) (k : Fin 3) :
        ((steffenVertexScaledLo i k, steffenVertexScaledHi i k).1 : ℝ) ≤
          ((10000 : ℝ) • steffenVertex i) k ∧
        ((10000 : ℝ) • steffenVertex i) k ≤
          ((steffenVertexScaledLo i k, steffenVertexScaledHi i k).2 : ℝ) := by
      simpa [PiLp.smul_apply, smul_eq_mul] using h1 i k
    have sdiff (i j : Fin 9) (k : Fin 3) :
        ((ivSub (steffenVertexScaledLo i k, steffenVertexScaledHi i k)
          (steffenVertexScaledLo j k, steffenVertexScaledHi j k)).1 : ℝ) ≤
          ((10000 : ℝ) • steffenVertex i) k - ((10000 : ℝ) • steffenVertex j) k ∧
        ((10000 : ℝ) • steffenVertex i) k - ((10000 : ℝ) • steffenVertex j) k ≤
          ((ivSub (steffenVertexScaledLo i k, steffenVertexScaledHi i k)
            (steffenVertexScaledLo j k, steffenVertexScaledHi j k)).2 : ℝ) :=
      ⟨ivSub_lo (sb i k).1 (sb j k).2, ivSub_hi (sb i k).2 (sb j k).1⟩
    rw [tetDet3_expand]
    refine ivAdd_hi (ivSub_hi
      (ivMul_bounds (sdiff b a 0) ⟨ivSub_lo
        (ivMul_bounds (sdiff c a 1) (sdiff d a 2)).1
        (ivMul_bounds (sdiff c a 2) (sdiff d a 1)).2,
        ivSub_hi (ivMul_bounds (sdiff c a 1) (sdiff d a 2)).2
          (ivMul_bounds (sdiff c a 2) (sdiff d a 1)).1⟩).2
      (ivMul_bounds (sdiff b a 1) ⟨ivSub_lo
        (ivMul_bounds (sdiff c a 0) (sdiff d a 2)).1
        (ivMul_bounds (sdiff c a 2) (sdiff d a 0)).2,
        ivSub_hi (ivMul_bounds (sdiff c a 0) (sdiff d a 2)).2
          (ivMul_bounds (sdiff c a 2) (sdiff d a 0)).1⟩).1)
      (ivMul_bounds (sdiff b a 2) ⟨ivSub_lo
        (ivMul_bounds (sdiff c a 0) (sdiff d a 1)).1
        (ivMul_bounds (sdiff c a 1) (sdiff d a 0)).2,
        ivSub_hi (ivMul_bounds (sdiff c a 0) (sdiff d a 1)).2
          (ivMul_bounds (sdiff c a 1) (sdiff d a 0)).1⟩).2
  rw [ivSign_def] at h
  split_ifs at h with hpos hneg
  · have hneg' : ((tetDet3Iv steffenVertexScaledLo steffenVertexScaledHi a b c d).2 : ℝ) < 0 := by
      exact_mod_cast hneg
    have hmul : (10000 : ℝ) ^ 3 *
        tetDet3 (steffenVertex a) (steffenVertex b) (steffenVertex c) (steffenVertex d) < 0 :=
      lt_of_le_of_lt hmem hneg'
    nlinarith

private lemma continuousAt_tetDet3_steffenFlexVertex (a b c d : Fin 9) :
    ContinuousAt (fun t ↦
      tetDet3 (steffenFlexVertex t a) (steffenFlexVertex t b)
        (steffenFlexVertex t c) (steffenFlexVertex t d)) 0 := by
  let g : Set.Icc (-1 / 2 : ℝ) (1 / 2) → ℝ := fun s ↦
    tetDet3 (steffenFlexVertex s.1 a) (steffenFlexVertex s.1 b)
      (steffenFlexVertex s.1 c) (steffenFlexVertex s.1 d)
  have hg : Continuous g :=
    continuous_tetDet3
      (continuousOn_iff_continuous_domRestrict.mp (continuousOn_steffenFlexVertex a))
      (continuousOn_iff_continuous_domRestrict.mp (continuousOn_steffenFlexVertex b))
      (continuousOn_iff_continuous_domRestrict.mp (continuousOn_steffenFlexVertex c))
      (continuousOn_iff_continuous_domRestrict.mp (continuousOn_steffenFlexVertex d))
  have hnhds : Set.Icc (-1 / 2 : ℝ) (1 / 2) ∈ nhds (0 : ℝ) :=
    Icc_mem_nhds (by norm_num) (by norm_num)
  exact (continuousWithinAt_iff_continuousAt hnhds).mp
    (continuousOn_iff_continuous_domRestrict.mpr hg 0 ⟨by norm_num, by norm_num⟩)

/-- **Section 5 Continuity Embeddedness**: there exists `ε > 0` (`ε ≤ 1/2`) such that for every
`t ∈ (-ε, ε)`, the flexed polyhedron $S_t$ (`steffenFlex t`) is embedded in $\mathbb{R}^3$. -/
theorem exists_pos_forall_isEmbeddedPolyhedron_steffenFlex :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ t ∈ Set.Ioo (-ε) ε, steffenComplex.IsEmbeddedPolyhedron (steffenFlex t) := by
  let sgn0 : Fin 9 → Fin 9 → Fin 9 → Fin 9 → ℤ :=
    fun a b c d ↦ ivSign (tetDet3Iv steffenVertexScaledLo steffenVertexScaledHi a b c d)
  have hex_quad : ∀ q : Fin 9 × Fin 9 × Fin 9 × Fin 9,
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
        ∀ t ∈ Set.Ioo (-δ) δ,
          (sgn0 q.1 q.2.1 q.2.2.1 q.2.2.2 = 1 →
            0 < tetDet3 (steffenFlexVertex t q.1) (steffenFlexVertex t q.2.1)
              (steffenFlexVertex t q.2.2.1) (steffenFlexVertex t q.2.2.2)) ∧
          (sgn0 q.1 q.2.1 q.2.2.1 q.2.2.2 = -1 →
            tetDet3 (steffenFlexVertex t q.1) (steffenFlexVertex t q.2.1)
              (steffenFlexVertex t q.2.2.1) (steffenFlexVertex t q.2.2.2) < 0) := by
    rintro ⟨a, b, c, d⟩
    have hcont := continuousAt_tetDet3_steffenFlexVertex a b c d
    by_cases h1 : sgn0 a b c d = 1
    · have h0 : 0 < tetDet3 (steffenFlexVertex 0 a) (steffenFlexVertex 0 b)
          (steffenFlexVertex 0 c) (steffenFlexVertex 0 d) := by
        rw [steffenFlexVertex_zero]
        exact tetDet3_steffenVertex_pos_of_ivSign_eq_one h1
      obtain ⟨δ, hδpos, hδball⟩ := Metric.continuousAt_iff.mp hcont
        (tetDet3 (steffenFlexVertex 0 a) (steffenFlexVertex 0 b)
          (steffenFlexVertex 0 c) (steffenFlexVertex 0 d)) h0
      refine ⟨min δ (1 / 2), lt_min hδpos (by norm_num), min_le_right _ _, fun t ht ↦ ?_⟩
      have hdist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_lt]
        exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,
          lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
      have hval := hδball hdist
      rw [Real.dist_eq, abs_lt] at hval
      exact ⟨fun _ ↦ by linarith [hval.1], fun hm1 ↦ absurd (h1.symm.trans hm1) (by decide)⟩
    · by_cases hm1 : sgn0 a b c d = -1
      · have h0 : tetDet3 (steffenFlexVertex 0 a) (steffenFlexVertex 0 b)
            (steffenFlexVertex 0 c) (steffenFlexVertex 0 d) < 0 := by
          rw [steffenFlexVertex_zero]
          exact tetDet3_steffenVertex_neg_of_ivSign_eq_neg_one hm1
        obtain ⟨δ, hδpos, hδball⟩ := Metric.continuousAt_iff.mp hcont
          (-tetDet3 (steffenFlexVertex 0 a) (steffenFlexVertex 0 b)
            (steffenFlexVertex 0 c) (steffenFlexVertex 0 d)) (neg_pos.mpr h0)
        refine ⟨min δ (1 / 2), lt_min hδpos (by norm_num), min_le_right _ _, fun t ht ↦ ?_⟩
        have hdist : dist t 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_lt]
          exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,
            lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
        have hval := hδball hdist
        rw [Real.dist_eq, abs_lt] at hval
        exact ⟨fun h1' ↦ absurd (h1'.symm.trans hm1) (by decide), fun _ ↦ by linarith [hval.2]⟩
      · exact ⟨1 / 2, by norm_num, le_rfl, fun _ _ ↦ ⟨fun h1' ↦ absurd h1' h1,
          fun hm1' ↦ absurd hm1' hm1⟩⟩
  choose δ hδpos hδle hδspec using hex_quad
  let S : Finset (Fin 9 × Fin 9 × Fin 9 × Fin 9) := Finset.univ
  have hSne : S.Nonempty := Finset.univ_nonempty
  let ε : ℝ := S.inf' hSne δ
  have hεpos : 0 < ε := (Finset.lt_inf'_iff hSne).mpr fun q _ ↦ hδpos q
  have hεle : ε ≤ 1 / 2 := (Finset.inf'_le δ (Finset.mem_univ (0, 0, 0, 0))).trans (hδle _)
  refine ⟨ε, hεpos, hεle, fun t ht ↦ ?_⟩
  have ht_icc : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by linarith [ht.1, hεle], by linarith [ht.2, hεle]⟩
  rw [steffenFlex_def]
  refine isEmbeddedPolyhedron_of_algorithm_clean_sgn
    (by rw [← steffenFlex_def]; exact steffenFlex_isPolyhedron ht_icc)
    (fun a b c d ↦ ?_) box0_all_clean
  have hle_q : ε ≤ δ (a, b, c, d) := Finset.inf'_le δ (Finset.mem_univ (a, b, c, d))
  have ht_q : t ∈ Set.Ioo (-δ (a, b, c, d)) (δ (a, b, c, d)) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hp, hn⟩ := hδspec (a, b, c, d) t ht_q
  refine ⟨hp, hn, ?_⟩
  rw [ivSign_def]
  split_ifs <;> simp

/-! ### Reflection Symmetry $S_{-t} \cong S_t$ -/

private def rotZLin : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := WithLp.toLp 2 ![-p 0, -p 1, p 2]
  map_add' p q := by ext k; fin_cases k <;> simp [add_comm]
  map_smul' r p := by ext k; fin_cases k <;> simp

private lemma rotZLin_apply_eq_steffenRotateZ (p : EuclideanSpace ℝ (Fin 3)) :
    rotZLin p = steffenRotateZ p := rfl

private lemma rotZLin_invol (p : EuclideanSpace ℝ (Fin 3)) : rotZLin (rotZLin p) = p := by
  ext k; fin_cases k <;> simp [rotZLin]

private def symmPerm : Equiv.Perm (Fin 9) where
  toFun := ![1, 0, 3, 2, 7, 6, 5, 4, 8]
  invFun := ![1, 0, 3, 2, 7, 6, 5, 4, 8]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma symmPerm_mem_steffenComplex {σ : Finset (Fin 9)} (hσ : σ ∈ steffenComplex) :
    σ.map symmPerm.toEmbedding ∈ steffenComplex := by
  rw [mem_steffenComplex_iff] at hσ ⊢
  obtain ⟨hne, t, ht, hsub⟩ := hσ
  have hall : steffenTriangleTuples.all (fun u ↦
      steffenTriangleTuples.any fun v ↦
        decide (symmPerm u.1 ∈ ({v.1, v.2.1, v.2.2} : Finset (Fin 9)) ∧
          symmPerm u.2.1 ∈ ({v.1, v.2.1, v.2.2} : Finset (Fin 9)) ∧
          symmPerm u.2.2 ∈ ({v.1, v.2.1, v.2.2} : Finset (Fin 9)))) = true := by
    decide
  obtain ⟨v, hv, hdec⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall t ht)
  simp only [decide_eq_true_eq] at hdec
  obtain ⟨hv1, hv2, hv3⟩ := hdec
  refine ⟨hne.map, v, hv, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  have hy' := hsub hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
  rcases hy' with rfl | rfl | rfl
  · exact hv1
  · exact hv2
  · exact hv3

private lemma steffenFlexVertex_neg_eq_rotZLin (t : ℝ) (i : Fin 9) :
    steffenFlexVertex (-t) i = rotZLin (steffenFlexVertex t (symmPerm i)) := by
  obtain ⟨hv1, hv2, hv3, hv6, hv7, _⟩ := steffenFlexVertex_rotateZ t
  obtain ⟨hv1n, hv2n, hv3n, hv6n, hv7n, hv8n⟩ := steffenFlexVertex_rotateZ (-t)
  rw [neg_neg] at hv1n hv2n hv3n hv6n hv7n hv8n
  rw [← rotZLin_apply_eq_steffenRotateZ] at hv1 hv2 hv3 hv6 hv7 hv1n hv2n hv3n hv6n hv7n hv8n
  fin_cases i <;>
    simp only [symmPerm, Equiv.coe_fn_mk, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [hv1, rotZLin_invol]
  · exact hv1n
  · exact hv2n
  · exact hv3n
  · rw [hv7, rotZLin_invol]
  · rw [hv6, rotZLin_invol]
  · exact hv6n
  · exact hv7n
  · exact hv8n

private noncomputable def mapSteffenRealization (u : steffenComplex.Realization) :
    steffenComplex.Realization := by
  let w : Fin 9 →₀ ℝ := u.1.equivMapDomain symmPerm
  refine ⟨w, ?_⟩
  rw [AbstractSimplicialComplex.mem_realization_iff]
  obtain ⟨σ, hσ, huσ⟩ := AbstractSimplicialComplex.mem_realization_iff.mp u.2
  simp only [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff] at huσ
  refine ⟨σ.map symmPerm.toEmbedding, symmPerm_mem_steffenComplex hσ, ?_⟩
  simp only [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · simp [w, Finsupp.equivMapDomain_apply, huσ.1]
  · simp [w, Finsupp.sum_equivMapDomain, huσ.2.1]
  · intro i hi
    simp only [w, Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply, ne_eq] at hi
    rw [Finset.mem_map]
    exact ⟨symmPerm.symm i, Finset.mem_coe.mp (huσ.2.2 (Finsupp.mem_support_iff.mpr hi)),
      Equiv.apply_symm_apply _ _⟩

private lemma mapSteffenRealization_injective : Function.Injective mapSteffenRealization := by
  intro u₁ u₂ h
  have h1 : (mapSteffenRealization u₁).1 = (mapSteffenRealization u₂).1 := congrArg Subtype.val h
  apply Subtype.ext
  ext i
  have h2 := DFunLike.congr_fun h1 (symmPerm i)
  simpa [mapSteffenRealization, Finsupp.equivMapDomain_apply] using h2

private lemma steffenFlex_neg_eq_comp (t : ℝ) (u : steffenComplex.Realization) :
    steffenFlex (-t) u = rotZLin (steffenFlex t (mapSteffenRealization u)) := by
  rw [steffenFlex_def, steffenFlex_def, steffenComplex.polyhedralMap_eq_sum,
    steffenComplex.polyhedralMap_eq_sum, map_sum]
  refine (Equiv.sum_comp symmPerm fun i ↦ u.1 i • steffenFlexVertex (-t) i).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinv : symmPerm (symmPerm i) = i := by fin_cases i <;> rfl
  have hsymm : symmPerm.symm i = symmPerm i := by fin_cases i <;> rfl
  rw [steffenFlexVertex_neg_eq_rotZLin, hinv, map_smul]
  simp [mapSteffenRealization, Finsupp.equivMapDomain_apply, hsymm]

/-- For every `t ∈ [-1/2, 1/2]`, `steffenFlex (-t)` is an embedded polyhedron if and only if
`steffenFlex t` is an embedded polyhedron. -/
theorem isEmbeddedPolyhedron_steffenFlex_neg_iff {t : ℝ}
    (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    steffenComplex.IsEmbeddedPolyhedron (steffenFlex (-t)) ↔
      steffenComplex.IsEmbeddedPolyhedron (steffenFlex t) := by
  have hnt : -t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hrot_inj : Function.Injective rotZLin := fun x y h ↦ by
    have := congrArg rotZLin h
    simpa [rotZLin_invol] using this
  constructor
  · rintro ⟨_, hinj⟩
    refine ⟨steffenFlex_isPolyhedron ht, fun u₁ u₂ heq ↦ ?_⟩
    have hneg : steffenFlex (-t) (mapSteffenRealization u₁) =
        steffenFlex (-t) (mapSteffenRealization u₂) := by
      rw [steffenFlex_neg_eq_comp, steffenFlex_neg_eq_comp]
      have hm1 : mapSteffenRealization (mapSteffenRealization u₁) = u₁ := by
        apply Subtype.ext; ext i
        have hs : symmPerm.symm (symmPerm.symm i) = i := by fin_cases i <;> rfl
        simp [mapSteffenRealization, Finsupp.equivMapDomain_apply, hs]
      have hm2 : mapSteffenRealization (mapSteffenRealization u₂) = u₂ := by
        apply Subtype.ext; ext i
        have hs : symmPerm.symm (symmPerm.symm i) = i := by fin_cases i <;> rfl
        simp [mapSteffenRealization, Finsupp.equivMapDomain_apply, hs]
      rw [hm1, hm2, heq]
    exact mapSteffenRealization_injective (hinj hneg)
  · rintro ⟨_, hinj⟩
    refine ⟨steffenFlex_isPolyhedron hnt, fun u₁ u₂ heq ↦ ?_⟩
    rw [steffenFlex_neg_eq_comp, steffenFlex_neg_eq_comp] at heq
    exact mapSteffenRealization_injective (hinj (hrot_inj heq))

/-! ### Rational Interval Enclosure for `steffenFlexV5` and `steffenFlexV6` -/

private structure FlexBranchBox where
  s_lo : ℚ
  s_hi : ℚ
  c_lo : ℚ
  c_hi : ℚ
  wy_lo : ℚ
  wy_hi : ℚ
  wz_lo : ℚ
  wz_hi : ℚ
  d_lo : ℚ
  d_hi : ℚ
  k0_lo : ℚ
  k0_hi : ℚ
  k1_lo : ℚ
  k1_hi : ℚ
  a_lo : ℚ
  a_hi : ℚ
  b_lo : ℚ
  b_hi : ℚ
  q_lo : ℚ
  q_hi : ℚ
  sq_lo : ℚ
  sq_hi : ℚ
  rm_lo : ℚ
  rm_hi : ℚ
  rp_lo : ℚ
  rp_hi : ℚ
  v5_0_lo : ℚ
  v5_0_hi : ℚ
  v5_1_lo : ℚ
  v5_1_hi : ℚ
  v5_2_lo : ℚ
  v5_2_hi : ℚ
  v6_0_lo : ℚ
  v6_0_hi : ℚ
  v6_1_lo : ℚ
  v6_1_hi : ℚ
  v6_2_lo : ℚ
  v6_2_hi : ℚ

private lemma sqrt_31_rat_bounds :
    (5567764 / 1000000 : ℝ) ≤ Real.sqrt 31 ∧
      Real.sqrt 31 ≤ (5567765 / 1000000 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5567764 / 1000000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5567765 / 1000000)]
    exact Real.sqrt_le_sqrt (by norm_num)

private lemma sqrt_166_rat_bounds :
    (12884098 / 1000000 : ℝ) ≤ Real.sqrt 166 ∧
      Real.sqrt 166 ≤ (12884099 / 1000000 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12884098 / 1000000)]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12884099 / 1000000)]
    exact Real.sqrt_le_sqrt (by norm_num)

/-- The vertex coordinates of the flex lie in the box, given bounds on the intermediate
quantities of `steffenFlexV5` and `steffenFlexV6`. -/
private lemma flexBranchBox_vertex_sound (B : FlexBranchBox) (t : ℝ)
    (hd : (B.d_lo : ℝ) ≤ steffenFlexD t ∧ steffenFlexD t ≤ B.d_hi) (hd_pos' : (0 : ℝ) < B.d_lo)
    (hk0 : (B.k0_lo : ℝ) ≤ steffenFlexK0 t ∧ steffenFlexK0 t ≤ B.k0_hi)
    (hk1 : (B.k1_lo : ℝ) ≤ steffenFlexK1 t ∧ steffenFlexK1 t ≤ B.k1_hi)
    (hk1_pos' : (0 : ℝ) ≤ B.k1_lo)
    (hwy : (B.wy_lo : ℝ) ≤ steffenFlexWy t ∧ steffenFlexWy t ≤ B.wy_hi)
    (hwy_neg' : (B.wy_hi : ℝ) ≤ 0)
    (hwz : (B.wz_lo : ℝ) ≤ steffenFlexWz t ∧ steffenFlexWz t ≤ B.wz_hi)
    (hwz_pos' : (0 : ℝ) ≤ B.wz_lo)
    (hrm : (B.rm_lo : ℝ) ≤ steffenFlexRMinus t ∧ steffenFlexRMinus t ≤ B.rm_hi)
    (hrm_neg' : (B.rm_hi : ℝ) ≤ 0)
    (hrp : (B.rp_lo : ℝ) ≤ steffenFlexRPlus t ∧ steffenFlexRPlus t ≤ B.rp_hi)
    (hrp_pos' : (0 : ℝ) ≤ B.rp_lo)
    (hv50_l : B.v5_0_lo * (11 * B.d_lo) ≤ -(B.k0_hi + B.k1_lo * B.rm_hi))
    (hv50_u : -(B.k0_lo + B.k1_hi * B.rm_lo) ≤ B.v5_0_hi * (11 * B.d_hi)) (hv50_neg : B.v5_0_hi ≤ 0)
    (hv50_le : B.v5_0_lo ≤ B.v5_0_hi)
    (hv51_l : B.v5_1_lo * B.d_hi ≤ 44 * B.wy_lo - B.wz_lo * B.rm_hi)
    (hv51_u : 44 * B.wy_hi - B.wz_hi * B.rm_lo ≤ B.v5_1_hi * B.d_lo) (hv51_pos : 0 ≤ B.v5_1_lo)
    (hv51_le : B.v5_1_lo ≤ B.v5_1_hi)
    (hv52_l : B.v5_2_lo * B.d_hi ≤ 44 * B.wz_lo + B.wy_hi * B.rm_hi)
    (hv52_u : 44 * B.wz_hi + B.wy_lo * B.rm_lo ≤ B.v5_2_hi * B.d_lo) (hv52_pos : 0 ≤ B.v5_2_lo)
    (hv52_le : B.v5_2_lo ≤ B.v5_2_hi)
    (hv60_l : B.v6_0_lo * (11 * B.d_hi) ≤ B.k0_lo + B.k1_lo * B.rp_lo)
    (hv60_u : B.k0_hi + B.k1_hi * B.rp_hi ≤ B.v6_0_hi * (11 * B.d_lo)) (hv60_pos : 0 ≤ B.v6_0_lo)
    (hv61_l : B.v6_1_lo * B.d_lo ≤ 44 * B.wy_lo - B.wz_hi * B.rp_hi)
    (hv61_u : 44 * B.wy_hi - B.wz_lo * B.rp_lo ≤ B.v6_1_hi * B.d_hi) (hv61_neg : B.v6_1_hi ≤ 0)
    (hv62_l : B.v6_2_lo * (if 0 ≤ B.v6_2_lo then B.d_hi else B.d_lo) ≤
      44 * B.wz_lo + B.wy_lo * B.rp_hi)
    (hv62_u : 44 * B.wz_hi + B.wy_hi * B.rp_lo ≤
      B.v6_2_hi * (if 0 ≤ B.v6_2_hi then B.d_lo else B.d_hi)) :
    ((B.v5_0_lo : ℝ) ≤ steffenFlexV5 t 0 ∧ steffenFlexV5 t 0 ≤ B.v5_0_hi) ∧
    ((B.v5_1_lo : ℝ) ≤ steffenFlexV5 t 1 ∧ steffenFlexV5 t 1 ≤ B.v5_1_hi) ∧
    ((B.v5_2_lo : ℝ) ≤ steffenFlexV5 t 2 ∧ steffenFlexV5 t 2 ≤ B.v5_2_hi) ∧
    ((B.v6_0_lo : ℝ) ≤ steffenFlexV6 t 0 ∧ steffenFlexV6 t 0 ≤ B.v6_0_hi) ∧
    ((B.v6_1_lo : ℝ) ≤ steffenFlexV6 t 1 ∧ steffenFlexV6 t 1 ≤ B.v6_1_hi) ∧
    ((B.v6_2_lo : ℝ) ≤ steffenFlexV6 t 2 ∧ steffenFlexV6 t 2 ≤ B.v6_2_hi) := by
  have hv50_neg' : (B.v5_0_hi : ℝ) ≤ 0 := Rat.cast_nonpos.mpr hv50_neg
  have hv51_pos' : (0 : ℝ) ≤ B.v5_1_lo := Rat.cast_nonneg.mpr hv51_pos
  have hv52_pos' : (0 : ℝ) ≤ B.v5_2_lo := Rat.cast_nonneg.mpr hv52_pos
  have hv60_pos' : (0 : ℝ) ≤ B.v6_0_lo := Rat.cast_nonneg.mpr hv60_pos
  have hv61_neg' : (B.v6_1_hi : ℝ) ≤ 0 := Rat.cast_nonpos.mpr hv61_neg
  simp only [steffenFlexV5_def, steffenFlexV6_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, WithLp.ofLp_toLp]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h1 := Rat.cast_le (K := ℝ).mpr hv50_l; push_cast at h1; rw [neg_add] at h1
    rw [le_div_iff₀ (by linarith only [hd_pos', hd.1]), neg_add]
    have hm2 : (B.k1_lo : ℝ) * (-B.rm_hi) ≤ steffenFlexK1 t * (-steffenFlexRMinus t) :=
      mul_le_mul hk1.1 (by linarith only [hrm.2]) (by linarith only [hrm_neg'])
        (by linarith only [hk1.1, hk1_pos'])
    ring_nf at hm2
    have hv50_lo_np : (B.v5_0_lo : ℝ) ≤ 0 :=
      le_trans (Rat.cast_le (K := ℝ).mpr hv50_le) hv50_neg'
    have hm1 : (B.v5_0_lo : ℝ) * (11 * steffenFlexD t) ≤
        (B.v5_0_lo : ℝ) * (11 * (B.d_lo : ℝ)) :=
      mul_le_mul_of_nonpos_left (by linarith only [hd.1]) hv50_lo_np
    linarith only [h1, hm1, hm2, hk0.2]
  · have h2 := Rat.cast_le (K := ℝ).mpr hv50_u; push_cast at h2; rw [neg_add] at h2
    rw [div_le_iff₀ (by linarith only [hd_pos', hd.1]), neg_add]
    have hm1 : (B.v5_0_hi : ℝ) * (11 * (B.d_hi : ℝ)) ≤
        (B.v5_0_hi : ℝ) * (11 * steffenFlexD t) :=
      mul_le_mul_of_nonpos_left (by linarith only [hd.2]) hv50_neg'
    have hm2 : steffenFlexK1 t * (-steffenFlexRMinus t) ≤ (B.k1_hi : ℝ) * (-B.rm_lo) :=
      mul_le_mul hk1.2 (by linarith only [hrm.1]) (by linarith only [hrm.1, hrm.2, hrm_neg'])
        (by linarith only [hk1.1, hk1.2, hk1_pos'])
    ring_nf at hm2
    linarith only [h2, hm1, hm2, hk0.1]
  · have h1 := Rat.cast_le (K := ℝ).mpr hv51_l; push_cast at h1
    rw [le_div_iff₀ (by linarith only [hd_pos', hd.1])]
    have hm1 : (B.v5_1_lo : ℝ) * steffenFlexD t ≤ (B.v5_1_lo : ℝ) * (B.d_hi : ℝ) :=
      mul_le_mul_of_nonneg_left hd.2 hv51_pos'
    have hm2 : (B.wz_lo : ℝ) * (-B.rm_hi) ≤ steffenFlexWz t * (-steffenFlexRMinus t) :=
      mul_le_mul hwz.1 (by linarith only [hrm.2]) (by linarith only [hrm_neg'])
        (by linarith only [hwz.1, hwz_pos'])
    ring_nf at hm2
    linarith only [h1, hm1, hm2, hwy.1]
  · have h2 := Rat.cast_le (K := ℝ).mpr hv51_u; push_cast at h2
    have hle : (B.v5_1_lo : ℝ) ≤ B.v5_1_hi := Rat.cast_le (K := ℝ).mpr hv51_le
    rw [div_le_iff₀ (by linarith only [hd_pos', hd.1])]
    have hm1 : (B.v5_1_hi : ℝ) * (B.d_lo : ℝ) ≤ (B.v5_1_hi : ℝ) * steffenFlexD t :=
      mul_le_mul_of_nonneg_left hd.1 (by linarith only [hv51_pos', hle])
    have hm2 : steffenFlexWz t * (-steffenFlexRMinus t) ≤ (B.wz_hi : ℝ) * (-B.rm_lo) :=
      mul_le_mul hwz.2 (by linarith only [hrm.1]) (by linarith only [hrm.2, hrm_neg'])
        (by linarith only [hwz.1, hwz.2, hwz_pos'])
    ring_nf at hm2
    linarith only [h2, hm1, hm2, hwy.2]
  · have h1 := Rat.cast_le (K := ℝ).mpr hv52_l; push_cast at h1
    rw [le_div_iff₀ (by linarith only [hd_pos', hd.1])]
    have hm1 : (B.v5_2_lo : ℝ) * steffenFlexD t ≤ (B.v5_2_lo : ℝ) * (B.d_hi : ℝ) :=
      mul_le_mul_of_nonneg_left hd.2 hv52_pos'
    have hm2 : (-(B.wy_hi : ℝ)) * (-B.rm_hi) ≤ (-steffenFlexWy t) * (-steffenFlexRMinus t) :=
      mul_le_mul (by linarith only [hwy.2]) (by linarith only [hrm.2])
        (by linarith only [hrm_neg']) (by linarith only [hwy.2, hwy_neg'])
    ring_nf at hm2
    linarith only [h1, hm1, hm2, hwz.1]
  · have h2 := Rat.cast_le (K := ℝ).mpr hv52_u; push_cast at h2
    have hle : (B.v5_2_lo : ℝ) ≤ B.v5_2_hi := Rat.cast_le (K := ℝ).mpr hv52_le
    rw [div_le_iff₀ (by linarith only [hd_pos', hd.1])]
    have hm1 : (B.v5_2_hi : ℝ) * (B.d_lo : ℝ) ≤ (B.v5_2_hi : ℝ) * steffenFlexD t :=
      mul_le_mul_of_nonneg_left hd.1 (by linarith only [hv52_pos', hle])
    have hm2 : (-steffenFlexWy t) * (-steffenFlexRMinus t) ≤ (-(B.wy_lo : ℝ)) * (-B.rm_lo) :=
      mul_le_mul (by linarith only [hwy.1]) (by linarith only [hrm.1])
        (by linarith only [hrm.2, hrm_neg']) (by linarith only [hwy.1, hwy.2, hwy_neg'])
    ring_nf at hm2
    linarith only [h2, hm1, hm2, hwz.2]
  · have h1 := Rat.cast_le (K := ℝ).mpr hv60_l; push_cast at h1
    rw [le_div_iff₀ (by linarith only [hd_pos', hd.1])]
    nlinarith only [h1, hd.2, hd_pos', hk0.1, hk1.1, hk1_pos', hrp.1, hrp_pos', hv60_pos']
  · have h2 := Rat.cast_le (K := ℝ).mpr hv60_u; push_cast at h2
    rw [div_le_iff₀ (by linarith only [hd_pos', hd.1])]
    have hm2 : steffenFlexK1 t * steffenFlexRPlus t ≤ (B.k1_hi : ℝ) * (B.rp_hi : ℝ) :=
      mul_le_mul hk1.2 hrp.2 (by linarith only [hrp_pos', hrp.1])
        (by linarith only [hk1.1, hk1.2, hk1_pos'])
    have hk0_pos : (0 : ℝ) < B.k0_hi := by
      rw [steffenFlexK0_def] at hk0; linarith only [hk0.1, hk0.2, hd.1, hd_pos']
    have hprod_nn : (0 : ℝ) ≤ (B.k1_hi : ℝ) * (B.rp_hi : ℝ) :=
      mul_nonneg (by linarith only [hk1_pos', hk1.1, hk1.2])
        (by linarith only [hrp_pos', hrp.1, hrp.2])
    have hv60_hi_nn : (0 : ℝ) ≤ B.v6_0_hi := by
      have hpos : (0 : ℝ) < B.v6_0_hi * (11 * (B.d_lo : ℝ)) := by
        linarith only [h2, hprod_nn, hk0.2, hk0_pos]
      exact nonneg_of_mul_nonneg_left hpos.le (by linarith only [hd_pos'])
    have hm1 : (B.v6_0_hi : ℝ) * (11 * (B.d_lo : ℝ)) ≤
        (B.v6_0_hi : ℝ) * (11 * steffenFlexD t) :=
      mul_le_mul_of_nonneg_left (by linarith only [hd.1]) hv60_hi_nn
    linarith only [h2, hm1, hm2, hk0.2]
  · have h1 := Rat.cast_le (K := ℝ).mpr hv61_l; push_cast at h1
    rw [le_div_iff₀ (by linarith only [hd_pos', hd.1])]
    have hm2 : steffenFlexWz t * steffenFlexRPlus t ≤ (B.wz_hi : ℝ) * (B.rp_hi : ℝ) :=
      mul_le_mul hwz.2 hrp.2 (by linarith only [hrp_pos', hrp.1])
        (by linarith only [hwz.1, hwz.2, hwz_pos'])
    have hprod_nn : (0 : ℝ) ≤ (B.wz_hi : ℝ) * (B.rp_hi : ℝ) :=
      mul_nonneg (by linarith only [hwz_pos', hwz.1, hwz.2])
        (by linarith only [hrp_pos', hrp.1, hrp.2])
    have hv61_lo_np : (B.v6_1_lo : ℝ) ≤ 0 := by
      have hneg : (B.v6_1_lo : ℝ) * (B.d_lo : ℝ) ≤ 0 := by
        linarith only [h1, hprod_nn, hwy.1, hwy.2, hwy_neg']
      exact nonpos_of_mul_nonpos_left hneg hd_pos'
    have hm1 : (B.v6_1_lo : ℝ) * steffenFlexD t ≤ (B.v6_1_lo : ℝ) * (B.d_lo : ℝ) :=
      mul_le_mul_of_nonpos_left hd.1 hv61_lo_np
    linarith only [h1, hm1, hm2, hwy.1]
  · have h2 := Rat.cast_le (K := ℝ).mpr hv61_u; push_cast at h2
    rw [div_le_iff₀ (by linarith only [hd_pos', hd.1])]
    nlinarith only [h2, hd.2, hd_pos', hwy.2, hwz.1, hwz_pos', hrp.1, hrp_pos', hv61_neg']
  · rw [le_div_iff₀ (by linarith only [hd_pos', hd.1])]
    split_ifs at hv62_l with hcond
    · have h1 := Rat.cast_le (K := ℝ).mpr hv62_l; push_cast at h1
      have hc' : (0 : ℝ) ≤ B.v6_2_lo := Rat.cast_nonneg.mpr hcond
      nlinarith only [hc', h1, hd.2, hd_pos', hwz.1, hwy.1, hwy.2, hwy_neg', hrp.1, hrp.2, hrp_pos']
    · have h1 := Rat.cast_le (K := ℝ).mpr hv62_l; push_cast at h1
      have hc' : (B.v6_2_lo : ℝ) ≤ 0 := by
        have := Rat.cast_le (K := ℝ).mpr (le_of_not_ge hcond); push_cast at this; exact this
      nlinarith only [hc', h1, hd.1, hd_pos', hwz.1, hwy.1, hwy.2, hwy_neg', hrp.1, hrp.2, hrp_pos']
  · rw [div_le_iff₀ (by linarith only [hd_pos', hd.1])]
    split_ifs at hv62_u with hcond
    · have h2 := Rat.cast_le (K := ℝ).mpr hv62_u; push_cast at h2
      have hc' : (0 : ℝ) ≤ B.v6_2_hi := Rat.cast_nonneg.mpr hcond
      nlinarith only [hc', h2, hd.1, hd_pos', hwz.2, hwy.2, hwy_neg', hrp.1, hrp_pos']
    · have h2 := Rat.cast_le (K := ℝ).mpr hv62_u; push_cast at h2
      have hc' : (B.v6_2_hi : ℝ) ≤ 0 := by
        have := Rat.cast_le (K := ℝ).mpr (le_of_not_ge hcond); push_cast at this; exact this
      nlinarith only [hc', h2, hd.2, hd_pos', hwz.2, hwy.2, hwy_neg', hrp.1, hrp_pos']

private lemma flexBranchBox_sound (B : FlexBranchBox) (t : ℝ)
    (hs : (B.s_lo : ℝ) ≤ Real.sin t ∧ Real.sin t ≤ B.s_hi)
    (hc : (B.c_lo : ℝ) ≤ Real.cos t ∧ Real.cos t ≤ B.c_hi)
    (hc_nn : 0 ≤ B.c_lo)
    (hwy_l : B.wy_lo ≤ -17 / 2 - (3 / 2) *
      max ((5567764 / 1000000) * B.s_hi) ((5567765 / 1000000) * B.s_hi))
    (hwy_u : -17 / 2 - (3 / 2) *
      min ((5567764 / 1000000) * B.s_lo) ((5567765 / 1000000) * B.s_lo) ≤ B.wy_hi)
    (hwz_l : B.wz_lo ≤ (1 / 2) * (12884098 / 1000000) +
      (3 / 2) * (5567764 / 1000000) * B.c_lo)
    (hwz_u : (1 / 2) * (12884099 / 1000000) +
      (3 / 2) * (5567765 / 1000000) * B.c_hi ≤ B.wz_hi)
    (hwy_neg : B.wy_hi ≤ 0) (hwz_pos : 0 ≤ B.wz_lo)
    (hd_l : B.d_lo ≤ B.wy_hi ^ 2 + B.wz_lo ^ 2)
    (hd_u : B.wy_lo ^ 2 + B.wz_hi ^ 2 ≤ B.d_hi)
    (hd_pos : 0 < B.d_lo)
    (hk0_l : B.k0_lo ≤ 1936 + (71 / 2) * B.d_lo)
    (hk0_u : 1936 + (71 / 2) * B.d_hi ≤ B.k0_hi)
    (hk1_l : B.k1_lo ≤ 2 * ((17 / 2) * B.wz_lo + (1 / 2) * (12884099 / 1000000) * B.wy_lo))
    (hk1_u : 2 * ((17 / 2) * B.wz_hi + (1 / 2) * (12884098 / 1000000) * B.wy_hi) ≤ B.k1_hi)
    (hk1_pos : 0 ≤ B.k1_lo)
    (ha_l : B.a_lo ≤ 488 * B.d_lo - B.d_hi ^ 2 - 1936)
    (ha_u : 488 * B.d_hi - B.d_lo ^ 2 - 1936 ≤ B.a_hi)
    (ha_pos : 0 < B.a_lo)
    (hb_l : B.b_lo ≤ (3872 - 50 * B.d_hi) *
      (if 50 * B.d_hi ≤ 3872 then B.k1_lo else B.k1_hi))
    (hb_u : (3872 - 50 * B.d_lo) *
      (if 50 * B.d_lo ≤ 3872 then B.k1_hi else B.k1_lo) ≤ B.b_hi)
    (hq_l : B.q_lo ≤ 13511 * B.d_lo - 25 * B.d_hi ^ 2 - 896368)
    (hq_u : 13511 * B.d_hi - 25 * B.d_lo ^ 2 - 896368 ≤ B.q_hi)
    (hq_nn : 0 ≤ B.q_lo) (hsq_nn : 0 ≤ B.sq_lo) (hsq_hi_nn : 0 ≤ B.sq_hi)
    (hsq_l : B.sq_lo ^ 2 ≤ B.q_lo) (hsq_u : B.q_hi ≤ B.sq_hi ^ 2)
    (hrm_l : B.rm_lo * (2 * B.a_lo) ≤ -B.b_hi - 22 * B.d_hi * B.sq_hi)
    (hrm_u : -B.b_lo - 22 * B.d_lo * B.sq_lo ≤ B.rm_hi * (2 * B.a_hi))
    (hrm_neg : B.rm_hi ≤ 0) (hrm_le : B.rm_lo ≤ B.rm_hi)
    (hrp_l : B.rp_lo * (2 * B.a_hi) ≤ -B.b_hi + 22 * B.d_lo * B.sq_lo)
    (hrp_u : -B.b_lo + 22 * B.d_hi * B.sq_hi ≤ B.rp_hi * (2 * B.a_lo))
    (hrp_pos : 0 ≤ B.rp_lo) (hrp_le : B.rp_lo ≤ B.rp_hi)
    (hv50_l : B.v5_0_lo * (11 * B.d_lo) ≤ -(B.k0_hi + B.k1_lo * B.rm_hi))
    (hv50_u : -(B.k0_lo + B.k1_hi * B.rm_lo) ≤ B.v5_0_hi * (11 * B.d_hi))
    (hv50_neg : B.v5_0_hi ≤ 0) (hv50_le : B.v5_0_lo ≤ B.v5_0_hi)
    (hv51_l : B.v5_1_lo * B.d_hi ≤ 44 * B.wy_lo - B.wz_lo * B.rm_hi)
    (hv51_u : 44 * B.wy_hi - B.wz_hi * B.rm_lo ≤ B.v5_1_hi * B.d_lo)
    (hv51_pos : 0 ≤ B.v5_1_lo) (hv51_le : B.v5_1_lo ≤ B.v5_1_hi)
    (hv52_l : B.v5_2_lo * B.d_hi ≤ 44 * B.wz_lo + B.wy_hi * B.rm_hi)
    (hv52_u : 44 * B.wz_hi + B.wy_lo * B.rm_lo ≤ B.v5_2_hi * B.d_lo)
    (hv52_pos : 0 ≤ B.v5_2_lo) (hv52_le : B.v5_2_lo ≤ B.v5_2_hi)
    (hv60_l : B.v6_0_lo * (11 * B.d_hi) ≤ B.k0_lo + B.k1_lo * B.rp_lo)
    (hv60_u : B.k0_hi + B.k1_hi * B.rp_hi ≤ B.v6_0_hi * (11 * B.d_lo))
    (hv60_pos : 0 ≤ B.v6_0_lo)
    (hv61_l : B.v6_1_lo * B.d_lo ≤ 44 * B.wy_lo - B.wz_hi * B.rp_hi)
    (hv61_u : 44 * B.wy_hi - B.wz_lo * B.rp_lo ≤ B.v6_1_hi * B.d_hi)
    (hv61_neg : B.v6_1_hi ≤ 0)
    (hv62_l : B.v6_2_lo * (if 0 ≤ B.v6_2_lo then B.d_hi else B.d_lo) ≤
      44 * B.wz_lo + B.wy_lo * B.rp_hi)
    (hv62_u : 44 * B.wz_hi + B.wy_hi * B.rp_lo ≤
      B.v6_2_hi * (if 0 ≤ B.v6_2_hi then B.d_lo else B.d_hi)) :
    ((B.v5_0_lo : ℝ) ≤ steffenFlexV5 t 0 ∧ steffenFlexV5 t 0 ≤ B.v5_0_hi) ∧
    ((B.v5_1_lo : ℝ) ≤ steffenFlexV5 t 1 ∧ steffenFlexV5 t 1 ≤ B.v5_1_hi) ∧
    ((B.v5_2_lo : ℝ) ≤ steffenFlexV5 t 2 ∧ steffenFlexV5 t 2 ≤ B.v5_2_hi) ∧
    ((B.v6_0_lo : ℝ) ≤ steffenFlexV6 t 0 ∧ steffenFlexV6 t 0 ≤ B.v6_0_hi) ∧
    ((B.v6_1_lo : ℝ) ≤ steffenFlexV6 t 1 ∧ steffenFlexV6 t 1 ≤ B.v6_1_hi) ∧
    ((B.v6_2_lo : ℝ) ≤ steffenFlexV6 t 2 ∧ steffenFlexV6 t 2 ≤ B.v6_2_hi) := by
  obtain ⟨s31_l, s31_u⟩ := sqrt_31_rat_bounds
  obtain ⟨s166_l, s166_u⟩ := sqrt_166_rat_bounds
  have hwy : (B.wy_lo : ℝ) ≤ steffenFlexWy t ∧ steffenFlexWy t ≤ B.wy_hi := by
    have h1 : (B.wy_lo : ℝ) ≤ -17 / 2 - (3 / 2) *
        max ((5567764 / 1000000 : ℝ) * B.s_hi) ((5567765 / 1000000 : ℝ) * B.s_hi) := by
      have h1' := Rat.cast_le (K := ℝ).mpr hwy_l
      push_cast at h1'
      exact h1'
    have h2 : -17 / 2 - (3 / 2) *
        min ((5567764 / 1000000 : ℝ) * B.s_lo) ((5567765 / 1000000 : ℝ) * B.s_lo) ≤ B.wy_hi := by
      have h2' := Rat.cast_le (K := ℝ).mpr hwy_u
      push_cast at h2'
      exact h2'
    have hprod_hi : Real.sqrt 31 * Real.sin t ≤
        max ((5567764 / 1000000 : ℝ) * B.s_hi) ((5567765 / 1000000 : ℝ) * B.s_hi) := by
      rcases le_total 0 (Real.sin t) with hsn | hsn
      · exact le_trans (mul_le_mul s31_u hs.2 hsn (by norm_num)) (le_max_right _ _)
      · exact le_trans (le_trans (mul_le_mul_of_nonpos_right s31_l hsn)
          (mul_le_mul_of_nonneg_left hs.2 (by norm_num))) (le_max_left _ _)
    have hprod_lo :
        min ((5567764 / 1000000 : ℝ) * B.s_lo) ((5567765 / 1000000 : ℝ) * B.s_lo) ≤
          Real.sqrt 31 * Real.sin t := by
      rcases le_total 0 (Real.sin t) with hsn | hsn
      · exact le_trans (min_le_left _ _) (le_trans (mul_le_mul_of_nonneg_left hs.1 (by norm_num))
          (mul_le_mul_of_nonneg_right s31_l hsn))
      · exact le_trans (min_le_right _ _) (le_trans (mul_le_mul_of_nonneg_left hs.1 (by norm_num))
          (mul_le_mul_of_nonpos_right s31_u hsn))
    rw [steffenFlexWy_def]
    exact ⟨by linarith, by linarith⟩
  have hwz : (B.wz_lo : ℝ) ≤ steffenFlexWz t ∧ steffenFlexWz t ≤ B.wz_hi := by
    have h1 : (B.wz_lo : ℝ) ≤ (1 / 2) * (12884098 / 1000000) +
        (3 / 2) * (5567764 / 1000000) * B.c_lo := by
      have h1' := Rat.cast_le (K := ℝ).mpr hwz_l
      push_cast at h1'
      exact h1'
    have h2 : (1 / 2 : ℝ) * (12884099 / 1000000) +
        (3 / 2) * (5567765 / 1000000) * (B.c_hi : ℝ) ≤ (B.wz_hi : ℝ) := by
      have h2' := Rat.cast_le (K := ℝ).mpr hwz_u
      push_cast at h2'
      exact h2'
    have hc_nn' : (0 : ℝ) ≤ B.c_lo := Rat.cast_nonneg.mpr hc_nn
    have hprod_lo : (5567764 / 1000000 : ℝ) * B.c_lo ≤ Real.sqrt 31 * Real.cos t :=
      mul_le_mul s31_l hc.1 hc_nn' (by positivity)
    have hprod_hi : Real.sqrt 31 * Real.cos t ≤ (5567765 / 1000000 : ℝ) * B.c_hi :=
      mul_le_mul s31_u hc.2 (le_trans hc_nn' hc.1) (by norm_num)
    rw [steffenFlexWz_def]
    exact ⟨by linarith, by linarith⟩
  have hwy_neg' : (B.wy_hi : ℝ) ≤ 0 := Rat.cast_nonpos.mpr hwy_neg
  have hwz_pos' : (0 : ℝ) ≤ B.wz_lo := Rat.cast_nonneg.mpr hwz_pos
  have hd : (B.d_lo : ℝ) ≤ steffenFlexD t ∧ steffenFlexD t ≤ B.d_hi := by
    have h1 := Rat.cast_le (K := ℝ).mpr hd_l; push_cast at h1
    have h2 := Rat.cast_le (K := ℝ).mpr hd_u; push_cast at h2
    rw [steffenFlexD_def]
    exact ⟨by nlinarith only [h1, hwy.2, hwy_neg', hwz.1, hwz_pos'],
      by nlinarith only [h2, hwy.1, hwy.2, hwy_neg', hwz.1, hwz.2, hwz_pos']⟩
  have hd_pos' : (0 : ℝ) < B.d_lo := Rat.cast_pos.mpr hd_pos
  have hd_sq : (B.d_lo : ℝ) ^ 2 ≤ steffenFlexD t ^ 2 ∧
      steffenFlexD t ^ 2 ≤ (B.d_hi : ℝ) ^ 2 :=
    ⟨by nlinarith only [hd.1, hd_pos'], by nlinarith only [hd.1, hd.2, hd_pos']⟩
  have hk0 : (B.k0_lo : ℝ) ≤ steffenFlexK0 t ∧ steffenFlexK0 t ≤ B.k0_hi := by
    have h1 := Rat.cast_le (K := ℝ).mpr hk0_l; push_cast at h1
    have h2 := Rat.cast_le (K := ℝ).mpr hk0_u; push_cast at h2
    rw [steffenFlexK0_def]; exact ⟨by linarith, by linarith⟩
  have hk1 : (B.k1_lo : ℝ) ≤ steffenFlexK1 t ∧ steffenFlexK1 t ≤ B.k1_hi := by
    have h1 := Rat.cast_le (K := ℝ).mpr hk1_l; push_cast at h1
    have h2 := Rat.cast_le (K := ℝ).mpr hk1_u; push_cast at h2
    rw [steffenFlexK1_def]
    exact ⟨by nlinarith only [h1, s166_u, hwz.1, hwy.1, hwy.2, hwy_neg'],
      by nlinarith only [h2, s166_l, hwz.2, hwy.2, hwy_neg']⟩
  have hk1_pos' : (0 : ℝ) ≤ B.k1_lo := Rat.cast_nonneg.mpr hk1_pos
  have ha : (B.a_lo : ℝ) ≤ steffenFlexPolyA t ∧ steffenFlexPolyA t ≤ B.a_hi := by
    have h1 := Rat.cast_le (K := ℝ).mpr ha_l; push_cast at h1
    have h2 := Rat.cast_le (K := ℝ).mpr ha_u; push_cast at h2
    rw [steffenFlexPolyA_def]
    exact ⟨by linarith only [h1, hd.1, hd_sq.2], by linarith only [h2, hd.2, hd_sq.1]⟩
  have ha_pos' : (0 : ℝ) < B.a_lo := Rat.cast_pos.mpr ha_pos
  have hb : (B.b_lo : ℝ) ≤ steffenFlexPolyB t ∧ steffenFlexPolyB t ≤ B.b_hi := by
    rw [steffenFlexPolyB_def]
    refine ⟨?_, ?_⟩
    · split_ifs at hb_l with hcond
      · have h1 := Rat.cast_le (K := ℝ).mpr hb_l; push_cast at h1
        have hc' := Rat.cast_le (K := ℝ).mpr hcond; push_cast at hc'
        nlinarith only [h1, hc', hd.2, hk1.1, hk1_pos']
      · have h1 := Rat.cast_le (K := ℝ).mpr hb_l; push_cast at h1
        have hc' : (3872 : ℝ) ≤ 50 * (B.d_hi : ℝ) := by
          have := Rat.cast_le (K := ℝ).mpr (le_of_not_ge hcond); push_cast at this; exact this
        nlinarith only [h1, hc', hd.2, hk1.1, hk1.2, hk1_pos']
    · split_ifs at hb_u with hcond
      · have h2 := Rat.cast_le (K := ℝ).mpr hb_u; push_cast at h2
        have hc' := Rat.cast_le (K := ℝ).mpr hcond; push_cast at hc'
        nlinarith only [h2, hc', hd.1, hk1.1, hk1.2, hk1_pos']
      · have h2 := Rat.cast_le (K := ℝ).mpr hb_u; push_cast at h2
        have hc' : (3872 : ℝ) ≤ 50 * (B.d_lo : ℝ) := by
          have := Rat.cast_le (K := ℝ).mpr (le_of_not_ge hcond); push_cast at this; exact this
        nlinarith only [h2, hc', hd.1, hk1.1, hk1_pos']
  have hq : (B.q_lo : ℝ) ≤ steffenFlexPolyQ t ∧ steffenFlexPolyQ t ≤ B.q_hi := by
    have h1 := Rat.cast_le (K := ℝ).mpr hq_l; push_cast at h1
    have h2 := Rat.cast_le (K := ℝ).mpr hq_u; push_cast at h2
    rw [steffenFlexPolyQ_def]
    exact ⟨by linarith only [h1, hd.1, hd_sq.2], by linarith only [h2, hd.2, hd_sq.1]⟩
  have hq_nn' : (0 : ℝ) ≤ B.q_lo := Rat.cast_nonneg.mpr hq_nn
  have hsq_nn' : (0 : ℝ) ≤ B.sq_lo := Rat.cast_nonneg.mpr hsq_nn
  have hsq_l' : (B.sq_lo : ℝ) ^ 2 ≤ B.q_lo := by
    have h1 := Rat.cast_le (K := ℝ).mpr hsq_l; push_cast at h1; exact h1
  have hsq_u' : (B.q_hi : ℝ) ≤ (B.sq_hi : ℝ) ^ 2 := by
    have h1 := Rat.cast_le (K := ℝ).mpr hsq_u; push_cast at h1; exact h1
  have hsq : (B.sq_lo : ℝ) ≤ Real.sqrt (steffenFlexPolyQ t) ∧
      Real.sqrt (steffenFlexPolyQ t) ≤ B.sq_hi := by
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq hsq_nn']
      exact Real.sqrt_le_sqrt (by linarith only [hsq_l', hq.1])
    · rw [← Real.sqrt_sq (Rat.cast_nonneg.mpr hsq_hi_nn)]
      exact Real.sqrt_le_sqrt (by linarith only [hsq_u', hq.2])
  have hrm_neg' : (B.rm_hi : ℝ) ≤ 0 := Rat.cast_nonpos.mpr hrm_neg
  have hrm_le' : (B.rm_lo : ℝ) ≤ B.rm_hi := Rat.cast_le.mpr hrm_le
  have hrm : (B.rm_lo : ℝ) ≤ steffenFlexRMinus t ∧ steffenFlexRMinus t ≤ B.rm_hi := by
    have h1 := Rat.cast_le (K := ℝ).mpr hrm_l; push_cast at h1
    have h2 := Rat.cast_le (K := ℝ).mpr hrm_u; push_cast at h2
    rw [steffenFlexRMinus_def,
      le_div_iff₀ (by linarith only [ha_pos', ha.1]),
      div_le_iff₀ (by linarith only [ha_pos', ha.1])]
    refine ⟨?_, ?_⟩
    · nlinarith only [h1, ha.1, ha_pos', hb.2, hd.1, hd.2, hd_pos', hsq.1, hsq.2, hsq_nn',
        hrm_neg', hrm_le']
    · nlinarith only [h2, ha.2, ha_pos', hb.1, hd.1, hd_pos', hsq.1, hsq_nn', hrm_neg']
  have hrp_pos' : (0 : ℝ) ≤ B.rp_lo := Rat.cast_nonneg.mpr hrp_pos
  have hrp : (B.rp_lo : ℝ) ≤ steffenFlexRPlus t ∧ steffenFlexRPlus t ≤ B.rp_hi := by
    have h1 := Rat.cast_le (K := ℝ).mpr hrp_l; push_cast at h1
    have h2 := Rat.cast_le (K := ℝ).mpr hrp_u; push_cast at h2
    have hle : (B.rp_lo : ℝ) ≤ B.rp_hi := Rat.cast_le (K := ℝ).mpr hrp_le
    rw [steffenFlexRPlus_def,
      le_div_iff₀ (by linarith only [ha_pos', ha.1]),
      div_le_iff₀ (by linarith only [ha_pos', ha.1])]
    refine ⟨?_, ?_⟩
    · have hm1 : (B.rp_lo : ℝ) * (2 * steffenFlexPolyA t) ≤
          (B.rp_lo : ℝ) * (2 * (B.a_hi : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [ha.2]) hrp_pos'
      have hm2 : (B.d_lo : ℝ) * (B.sq_lo : ℝ) ≤
          steffenFlexD t * Real.sqrt (steffenFlexPolyQ t) :=
        mul_le_mul hd.1 hsq.1 hsq_nn' (by linarith only [hd_pos', hd.1])
      linarith only [h1, hm1, hm2, hb.2]
    · have hm1 : (B.rp_hi : ℝ) * (2 * (B.a_lo : ℝ)) ≤
          (B.rp_hi : ℝ) * (2 * steffenFlexPolyA t) :=
        mul_le_mul_of_nonneg_left (by linarith only [ha.1]) (by linarith only [hrp_pos', hle])
      have hm2 : steffenFlexD t * Real.sqrt (steffenFlexPolyQ t) ≤
          (B.d_hi : ℝ) * (B.sq_hi : ℝ) :=
        mul_le_mul hd.2 hsq.2 (by linarith only [hsq_nn', hsq.1])
          (by linarith only [hd_pos', hd.1, hd.2])
      linarith only [h2, hm1, hm2, hb.1]
  exact flexBranchBox_vertex_sound B t hd hd_pos' hk0 hk1 hk1_pos' hwy hwy_neg' hwz hwz_pos' hrm
    hrm_neg' hrp hrp_pos' hv50_l hv50_u hv50_neg hv50_le hv51_l hv51_u hv51_pos hv51_le hv52_l
    hv52_u hv52_pos hv52_le hv60_l hv60_u hv60_pos hv61_l hv61_u hv61_neg hv62_l hv62_u

/-! ### Section 5 Symbolic Certification at $t = \pm \arcsin(9/40)$ and $13^\circ$ Bound -/

/-- Angular bound from Section 5: $13^\circ = 13\pi/180 < \arcsin(9/40)$. -/
theorem thirteen_deg_lt_arcsin_9_40 :
    13 * Real.pi / 180 < Real.arcsin (9 / 40) := by
  have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hpi_lo : 31415 / 10000 < Real.pi := by linarith [Real.pi_gt_d4]
  set x : ℝ := 13 * Real.pi / 180
  set y : ℝ := x / 2
  have hx0 : 0 < x := by positivity
  have hy0 : 0 < y := by positivity
  have hy_hi : y < 2269 / 20000 := by dsimp [y, x]; linarith
  have hy_lo : 11344 / 100000 < y := by dsimp [y, x]; linarith
  have hy_abs : |y| ≤ 1 := by rw [abs_of_pos hy0]; linarith
  have hsin_b := abs_le.mp (Real.sin_bound hy_abs)
  have hcos_b := abs_le.mp (Real.cos_bound hy_abs)
  rw [abs_of_pos hy0] at hsin_b hcos_b
  have hy_sq_hi : y ^ 2 < (2269 / 20000 : ℝ) ^ 2 := by nlinarith
  have hy_sq_lo : (11344 / 100000 : ℝ) ^ 2 ≤ y ^ 2 := by nlinarith
  have hy_cube : (2269 / 20000 : ℝ) ^ 3 - 3 * (2269 / 20000 : ℝ) ^ 2 * (2269 / 20000 - y) ≤
      y ^ 3 := by
    have hid : y ^ 3 - (2269 / 20000 : ℝ) ^ 3 =
        (y - 2269 / 20000) * (y ^ 2 + (2269 / 20000) * y + (2269 / 20000) ^ 2) := by ring
    have hfac : y ^ 2 + (2269 / 20000) * y + (2269 / 20000) ^ 2 ≤
        3 * (2269 / 20000 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hy_four : y ^ 4 < (2269 / 20000 : ℝ) ^ 4 := by nlinarith [sq_nonneg y]
  have hy_five : y ^ 5 < (2269 / 20000 : ℝ) ^ 5 := by nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
  have hsin_y_hi : Real.sin y < 11322 / 100000 := by linarith [hsin_b.2]
  have hcos_y_hi : Real.cos y < 9936 / 10000 := by linarith [hcos_b.2]
  have hsin_y_nn : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy0.le
    (by dsimp [y, x]; linarith [Real.two_le_pi])
  have hcos_y_nn : 0 ≤ Real.cos y := Real.cos_nonneg_of_mem_Icc
    ⟨by dsimp [y, x]; linarith [Real.two_le_pi], by dsimp [y, x]; linarith [Real.two_le_pi]⟩
  have hsin_bound : Real.sin x < 9 / 40 := by
    have h2y : x = 2 * y := by dsimp [y]; ring
    rw [h2y, Real.sin_two_mul]
    nlinarith
  rw [Real.lt_arcsin_iff_sin_lt
    ⟨by dsimp [x]; linarith [Real.two_le_pi], by dsimp [x]; linarith [Real.two_le_pi]⟩
    ⟨by norm_num, by norm_num⟩]
  exact hsin_bound

private def box9_40Pos : FlexBranchBox where
  s_lo := 9 / 40
  s_hi := 9 / 40
  c_lo := 9743587 / 10000000
  c_hi := 2435897 / 2500000
  wy_lo := -12973901 / 1250000
  wy_hi := -51895601 / 5000000
  wz_lo := 72897739 / 5000000
  wz_hi := 145795509 / 10000000
  d_lo := 6405787 / 20000
  d_hi := 800723633 / 2500000
  k0_lo := 133062719249 / 10000000
  k0_hi := 133062755887 / 10000000
  k1_lo := 45650677 / 400000
  k1_hi := 285316909 / 2500000
  a_lo := 517798689687 / 10000000
  a_hi := 517799854383 / 10000000
  b_lo := -6928905533937 / 5000000
  b_hi := -3464449136409 / 2500000
  q_lo := 866428062071 / 1000000
  q_hi := 4332155545499 / 5000000
  sq_lo := 4654105881 / 5000000
  sq_hi := 930822813 / 1000000
  rm_lo := -49953201 / 1000000
  rm_hi := -24976471 / 500000
  rp_lo := 767158003 / 10000000
  rp_hi := 76716119 / 1000000
  v5_0_lo := -269831 / 125000
  v5_0_hi := -539659 / 250000
  v5_1_lo := 424007 / 500000
  v5_1_hi := 848027 / 1000000
  v5_2_lo := 3621623 / 1000000
  v5_2_hi := 1810817 / 500000
  v6_0_lo := 313091 / 50000
  v6_0_hi := 313093 / 50000
  v6_1_lo := -491797 / 100000
  v6_1_hi := -30737 / 6250
  v6_2_lo := -12079 / 25000
  v6_2_hi := -6039 / 12500

private def box9_40Neg : FlexBranchBox where
  s_lo := -9 / 40
  s_hi := -9 / 40
  c_lo := 9743587 / 10000000
  c_hi := 2435897 / 2500000
  wy_lo := -33104399 / 5000000
  wy_hi := -8276099 / 1250000
  wz_lo := 72897739 / 5000000
  wz_hi := 145795509 / 10000000
  d_lo := 2563992553 / 10000000
  d_hi := 2563993539 / 10000000
  k0_lo := 11038173563 / 1000000
  k0_hi := 27595442659 / 2500000
  k1_lo := 101592651 / 625000
  k1_hi := 162548309 / 1000000
  a_lo := 574462079059 / 10000000
  a_hi := 11489261317 / 200000
  b_lo := -1454477017809 / 1000000
  b_hi := -14544756133529 / 10000000
  q_lo := 9243266213497 / 10000000
  q_hi := 1155411521979 / 1250000
  sq_lo := 1201773833 / 1250000
  sq_hi := 9614204167 / 10000000
  rm_lo := -2158917 / 62500
  rm_hi := -6908503 / 200000
  rp_lo := 299306993 / 5000000
  rp_hi := 37413499 / 625000
  v5_0_lo := -480727 / 250000
  v5_0_hi := -384579 / 200000
  v5_1_lo := 827987 / 1000000
  v5_1_hi := 413999 / 500000
  v5_2_lo := 3393931 / 1000000
  v5_2_hi := 1696969 / 500000
  v6_0_lo := 736369 / 100000
  v6_0_hi := 368187 / 50000
  v6_1_lo := -45401 / 10000
  v6_1_hi := -90801 / 20000
  v6_2_lo := 2988 / 3125
  v6_2_hi := 4781 / 5000

private def lo9_40 (i : Fin 9) (k : Fin 3) : ℤ :=
  match i, k with
  | 0, 0 => 0 | 0, 1 => -8500 | 0, 2 => 6442
  | 1, 0 => 0 | 1, 1 => 8500 | 1, 2 => 6442
  | 2, 0 => -5500 | 2, 1 => 0 | 2, 2 => 0
  | 3, 0 => 5500 | 3, 1 => 0 | 3, 2 => 0
  | 4, 0 => -2159 | 4, 1 => 848 | 4, 2 => 3621
  | 5, 0 => 6261 | 5, 1 => -4918 | 5, 2 => -484
  | 6, 0 => -7364 | 6, 1 => 4540 | 6, 2 => 956
  | 7, 0 => 1922 | 7, 1 => -828 | 7, 2 => 3393
  | 8, 0 => 0 | 8, 1 => 1879 | 8, 2 => -8138

private def hi9_40 (i : Fin 9) (k : Fin 3) : ℤ :=
  match i, k with
  | 0, 0 => 0 | 0, 1 => -8500 | 0, 2 => 6443
  | 1, 0 => 0 | 1, 1 => 8500 | 1, 2 => 6443
  | 2, 0 => -5500 | 2, 1 => 0 | 2, 2 => 0
  | 3, 0 => 5500 | 3, 1 => 0 | 3, 2 => 0
  | 4, 0 => -2158 | 4, 1 => 849 | 4, 2 => 3622
  | 5, 0 => 6262 | 5, 1 => -4917 | 5, 2 => -483
  | 6, 0 => -7363 | 6, 1 => 4541 | 6, 2 => 957
  | 7, 0 => 1923 | 7, 1 => -827 | 7, 2 => 3394
  | 8, 0 => 0 | 8, 1 => 1880 | 8, 2 => -8137

private lemma arcsin_9_40_mem_Icc :
    Real.arcsin (9 / 40) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  refine ⟨?_, ?_⟩
  · have h0 : 0 ≤ Real.arcsin (9 / 40 : ℝ) := Real.arcsin_nonneg.mpr (by norm_num)
    linarith
  · rw [Real.arcsin_le_iff_le_sin (by norm_num) ⟨by linarith [Real.two_le_pi],
      by linarith [Real.two_le_pi]⟩]
    have h1 := Real.sin_gt_sub_cube (x := 1 / 2) (by norm_num)
    linarith

private lemma steffenFlexVertex_9_40_scaled_bounds (i : Fin 9) (k : Fin 3) :
    (lo9_40 i k : ℝ) ≤ 1000 * steffenFlexVertex (Real.arcsin (9 / 40)) i k ∧
      1000 * steffenFlexVertex (Real.arcsin (9 / 40)) i k ≤ (hi9_40 i k : ℝ) := by
  set t := Real.arcsin (9 / 40)
  have hsin : Real.sin t = 9 / 40 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos_eq : Real.cos t = Real.sqrt (1519 / 1600) := by
    rw [Real.cos_arcsin]; norm_num
  have hcos_b : (9743587 / 10000000 : ℝ) ≤ Real.cos t ∧
      Real.cos t ≤ (2435897 / 2500000 : ℝ) := by
    rw [hcos_eq]
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9743587 / 10000000)]
      exact Real.sqrt_le_sqrt (by norm_num)
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2435897 / 2500000)]
      exact Real.sqrt_le_sqrt (by norm_num)
  have hb_pos :
      ((box9_40Pos.v5_0_lo : ℝ) ≤ steffenFlexV5 t 0 ∧ steffenFlexV5 t 0 ≤ box9_40Pos.v5_0_hi) ∧
      ((box9_40Pos.v5_1_lo : ℝ) ≤ steffenFlexV5 t 1 ∧ steffenFlexV5 t 1 ≤ box9_40Pos.v5_1_hi) ∧
      ((box9_40Pos.v5_2_lo : ℝ) ≤ steffenFlexV5 t 2 ∧ steffenFlexV5 t 2 ≤ box9_40Pos.v5_2_hi) ∧
      ((box9_40Pos.v6_0_lo : ℝ) ≤ steffenFlexV6 t 0 ∧ steffenFlexV6 t 0 ≤ box9_40Pos.v6_0_hi) ∧
      ((box9_40Pos.v6_1_lo : ℝ) ≤ steffenFlexV6 t 1 ∧ steffenFlexV6 t 1 ≤ box9_40Pos.v6_1_hi) ∧
      ((box9_40Pos.v6_2_lo : ℝ) ≤ steffenFlexV6 t 2 ∧ steffenFlexV6 t 2 ≤ box9_40Pos.v6_2_hi) := by
    apply flexBranchBox_sound box9_40Pos t
    · dsimp only [box9_40Pos]; norm_num [hsin]
    · dsimp only [box9_40Pos]; norm_num; exact hcos_b
    all_goals (dsimp only [box9_40Pos]; norm_num [max_def, min_def])
  have hb_neg :
      ((box9_40Neg.v5_0_lo : ℝ) ≤ steffenFlexV5 (-t) 0 ∧
        steffenFlexV5 (-t) 0 ≤ box9_40Neg.v5_0_hi) ∧
      ((box9_40Neg.v5_1_lo : ℝ) ≤ steffenFlexV5 (-t) 1 ∧
        steffenFlexV5 (-t) 1 ≤ box9_40Neg.v5_1_hi) ∧
      ((box9_40Neg.v5_2_lo : ℝ) ≤ steffenFlexV5 (-t) 2 ∧
        steffenFlexV5 (-t) 2 ≤ box9_40Neg.v5_2_hi) ∧
      ((box9_40Neg.v6_0_lo : ℝ) ≤ steffenFlexV6 (-t) 0 ∧
        steffenFlexV6 (-t) 0 ≤ box9_40Neg.v6_0_hi) ∧
      ((box9_40Neg.v6_1_lo : ℝ) ≤ steffenFlexV6 (-t) 1 ∧
        steffenFlexV6 (-t) 1 ≤ box9_40Neg.v6_1_hi) ∧
      ((box9_40Neg.v6_2_lo : ℝ) ≤ steffenFlexV6 (-t) 2 ∧
        steffenFlexV6 (-t) 2 ≤ box9_40Neg.v6_2_hi) := by
    apply flexBranchBox_sound box9_40Neg (-t)
    · dsimp only [box9_40Neg]; norm_num [Real.sin_neg, hsin]
    · dsimp only [box9_40Neg]; norm_num; exact hcos_b
    all_goals (dsimp only [box9_40Neg]; norm_num [max_def, min_def])
  obtain ⟨s31_l, s31_u⟩ := sqrt_31_rat_bounds
  obtain ⟨s166_l, s166_u⟩ := sqrt_166_rat_bounds
  have hs31_cos_lo : 8137 ≤ 1000 * (3 * Real.sqrt 31 / 2 * Real.cos t) := by
    have : (5567764 / 1000000 : ℝ) * (9743587 / 10000000) ≤ Real.sqrt 31 * Real.cos t :=
      mul_le_mul s31_l hcos_b.1 (by norm_num) (by positivity)
    linarith
  have hs31_cos_hi : 1000 * (3 * Real.sqrt 31 / 2 * Real.cos t) ≤ 8138 := by
    have : Real.sqrt 31 * Real.cos t ≤ (5567765 / 1000000 : ℝ) * (2435897 / 2500000) :=
      mul_le_mul s31_u hcos_b.2 (by linarith [hcos_b.1]) (by norm_num)
    linarith
  rcases hb_pos with ⟨hp50, hp51, hp52, hp60, hp61, hp62⟩
  rcases hb_neg with ⟨hn50, hn51, hn52, hn60, hn61, hn62⟩
  dsimp only [box9_40Pos, box9_40Neg] at hp50 hp51 hp52 hp60 hp61 hp62
  dsimp only [box9_40Pos, box9_40Neg] at hn50 hn51 hn52 hn60 hn61 hn62
  fin_cases i <;> fin_cases k <;>
    (dsimp only [lo9_40, hi9_40];
      simp only [steffenFlexVertex_def, steffenVertex_zero, steffenVertex_one,
        steffenVertex_two, steffenVertex_three, WithLp.ofLp_toLp];
      norm_num [hsin];
      first | done | exact ⟨by linarith, by linarith⟩)

private lemma box9_40_clean_first :
    ((steffenEdgePairs.take 11).all fun δ ↦
      steffenTriangleTuples.all fun Δ ↦
        let st := classifyEdgeTriIv lo9_40 hi9_40 δ Δ
        st != EdgeTriStatus.undecided && st != EdgeTriStatus.intersectBeta) = true := by
  decide

private lemma box9_40_clean_second :
    ((steffenEdgePairs.drop 11).all fun δ ↦
      steffenTriangleTuples.all fun Δ ↦
        let st := classifyEdgeTriIv lo9_40 hi9_40 δ Δ
        st != EdgeTriStatus.undecided && st != EdgeTriStatus.intersectBeta) = true := by
  decide

private lemma box9_40_all_clean :
    ∀ δ ∈ steffenEdgePairs, ∀ Δ ∈ steffenTriangleTuples,
      classifyEdgeTriIv lo9_40 hi9_40 δ Δ ≠ EdgeTriStatus.undecided ∧
      classifyEdgeTriIv lo9_40 hi9_40 δ Δ ≠ EdgeTriStatus.intersectBeta := by
  have hall : (steffenEdgePairs.all fun δ ↦
      steffenTriangleTuples.all fun Δ ↦
        let st := classifyEdgeTriIv lo9_40 hi9_40 δ Δ
        st != EdgeTriStatus.undecided && st != EdgeTriStatus.intersectBeta) = true := by
    rw [← List.take_append_drop 11 steffenEdgePairs, List.all_append, box9_40_clean_first,
      box9_40_clean_second]
    rfl
  intro δ hδ Δ hΔ
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall δ hδ) Δ hΔ
  simp only [Bool.and_eq_true, bne_iff_ne] at h1
  exact h1

/-- **Section 5 Embeddedness at $t = \arcsin(9/40)$**: Steffen's flexed polyhedron
`steffenFlex (Real.arcsin (9 / 40))` is embedded in $\mathbb{R}^3$. -/
theorem steffenFlex_isEmbedded_at_arcsin_9_40 :
    steffenComplex.IsEmbeddedPolyhedron (steffenFlex (Real.arcsin (9 / 40))) := by
  rw [steffenFlex_def]
  exact isEmbeddedPolyhedron_of_iv_clean (by norm_num : (0 : ℝ) < 1000) lo9_40 hi9_40
    (by rw [← steffenFlex_def]; exact steffenFlex_isPolyhedron arcsin_9_40_mem_Icc)
    steffenFlexVertex_9_40_scaled_bounds box9_40_all_clean

/-- **Section 5 Embeddedness at $t = -\arcsin(9/40)$**: Steffen's flexed polyhedron
`steffenFlex (-Real.arcsin (9 / 40))` is embedded in $\mathbb{R}^3$. -/
theorem steffenFlex_isEmbedded_at_neg_arcsin_9_40 :
    steffenComplex.IsEmbeddedPolyhedron (steffenFlex (-Real.arcsin (9 / 40))) :=
  (isEmbeddedPolyhedron_steffenFlex_neg_iff arcsin_9_40_mem_Icc).mpr
    steffenFlex_isEmbedded_at_arcsin_9_40

/-! ### Section 5 Self-Intersection Certification at $t = \arcsin(19/80)$ -/

private def box19_80Pos : FlexBranchBox where
  s_lo := 19 / 80
  s_hi := 19 / 80
  c_lo := 77711 / 80000
  c_hi := 2428469 / 2500000
  wy_lo := -26208791 / 2500000
  wy_hi := -52417579 / 5000000
  wz_lo := 72773667 / 5000000
  wz_hi := 29109473 / 2000000
  d_lo := 3217443677 / 10000000
  d_hi := 804361177 / 2500000
  k0_lo := 33394812633 / 2500000
  k0_hi := 26715857427 / 2000000
  k1_lo := 224719609 / 2000000
  k1_hi := 1123598757 / 10000000
  a_lo := 515557469471 / 10000000
  a_hi := 515558636039 / 10000000
  b_lo := -13725009986023 / 10000000
  b_hi := -13724995496633 / 10000000
  q_lo := 1078415674669 / 1250000
  q_hi := 8627355913121 / 10000000
  sq_lo := 9288339677 / 10000000
  sq_hi := 1857671221 / 2000000
  rm_lo := -25225851 / 500000
  rm_hi := -630643 / 12500
  rp_lo := 96341317 / 1250000
  rp_hi := 192683439 / 2500000
  v5_0_lo := -2172593 / 1000000
  v5_0_hi := -2172581 / 1000000
  v5_1_lo := 4243 / 5000
  v5_1_hi := 424307 / 500000
  v5_2_lo := 1817151 / 500000
  v5_2_hi := 3634313 / 1000000
  v6_0_lo := 311057 / 50000
  v6_0_hi := 311059 / 50000
  v6_1_lo := -19681 / 4000
  v6_1_hi := -24601 / 5000
  v6_2_lo := -5209 / 10000
  v6_2_hi := -26043 / 50000

private def box19_80Neg : FlexBranchBox where
  s_lo := -19 / 80
  s_hi := -19 / 80
  c_lo := 77711 / 80000
  c_hi := 2428469 / 2500000
  wy_lo := -32582421 / 5000000
  wy_hi := -16291209 / 2500000
  wz_lo := 72773667 / 5000000
  wz_hi := 29109473 / 2000000
  d_lo := 2543048227 / 10000000
  d_hi := 2543049211 / 10000000
  k0_lo := 109638212057 / 10000000
  k0_hi := 6852390437 / 625000
  k1_lo := 1634714401 / 10000000
  k1_hi := 1634715073 / 10000000
  a_lo := 287468802909 / 5000000
  a_hi := 114987717297 / 2000000
  b_lo := -7228093810179 / 5000000
  b_hi := -14456173634899 / 10000000
  q_lo := 2306924092769 / 2500000
  q_hi := 9227722177703 / 10000000
  sq_lo := 1200761241 / 1250000
  sq_hi := 9606103361 / 10000000
  rm_lo := -17083233 / 500000
  rm_hi := -4270789 / 125000
  rp_lo := 593101811 / 10000000
  rp_hi := 296551891 / 5000000
  v5_0_lo := -7691 / 4000
  v5_0_hi := -1922737 / 1000000
  v5_1_lo := 827967 / 1000000
  v5_1_hi := 413989 / 500000
  v5_2_lo := 339377 / 100000
  v5_2_hi := 3393777 / 1000000
  v6_0_lo := 73853 / 10000
  v6_0_hi := 147707 / 20000
  v6_1_lo := -45221 / 10000
  v6_1_hi := -2261 / 500
  v6_2_lo := 24961 / 25000
  v6_2_hi := 12481 / 12500

private def lo19_80 (i : Fin 9) (k : Fin 3) : ℤ :=
  match i, k with
  | 0, 0 => 0 | 0, 1 => -85000 | 0, 2 => 64420
  | 1, 0 => 0 | 1, 1 => 85000 | 1, 2 => 64420
  | 2, 0 => -55000 | 2, 1 => 0 | 2, 2 => 0
  | 3, 0 => 55000 | 3, 1 => 0 | 3, 2 => 0
  | 4, 0 => -21726 | 4, 1 => 8486 | 4, 2 => 36343
  | 5, 0 => 62211 | 5, 1 => -49203 | 5, 2 => -5209
  | 6, 0 => -73854 | 6, 1 => 45220 | 6, 2 => 9984
  | 7, 0 => 19227 | 7, 1 => -8280 | 7, 2 => 33937
  | 8, 0 => 0 | 8, 1 => 19835 | 8, 2 => -81127

private def hi19_80 (i : Fin 9) (k : Fin 3) : ℤ :=
  match i, k with
  | 0, 0 => 0 | 0, 1 => -85000 | 0, 2 => 64421
  | 1, 0 => 0 | 1, 1 => 85000 | 1, 2 => 64421
  | 2, 0 => -55000 | 2, 1 => 0 | 2, 2 => 0
  | 3, 0 => 55000 | 3, 1 => 0 | 3, 2 => 0
  | 4, 0 => -21725 | 4, 1 => 8487 | 4, 2 => 36344
  | 5, 0 => 62212 | 5, 1 => -49202 | 5, 2 => -5208
  | 6, 0 => -73853 | 6, 1 => 45221 | 6, 2 => 9985
  | 7, 0 => 19228 | 7, 1 => -8279 | 7, 2 => 33938
  | 8, 0 => 0 | 8, 1 => 19836 | 8, 2 => -81126

private lemma arcsin_19_80_mem_Icc :
    Real.arcsin (19 / 80) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  refine ⟨?_, ?_⟩
  · have h0 : 0 ≤ Real.arcsin (19 / 80 : ℝ) := Real.arcsin_nonneg.mpr (by norm_num)
    linarith
  · rw [Real.arcsin_le_iff_le_sin (by norm_num) ⟨by linarith [Real.two_le_pi],
      by linarith [Real.two_le_pi]⟩]
    have h1 := Real.sin_gt_sub_cube (x := 1 / 2) (by norm_num)
    linarith

private lemma steffenFlexVertex_19_80_scaled_bounds (i : Fin 9) (k : Fin 3) :
    (lo19_80 i k : ℝ) ≤ 10000 * steffenFlexVertex (Real.arcsin (19 / 80)) i k ∧
      10000 * steffenFlexVertex (Real.arcsin (19 / 80)) i k ≤ (hi19_80 i k : ℝ) := by
  set t := Real.arcsin (19 / 80)
  have hsin : Real.sin t = 19 / 80 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos_eq : Real.cos t = Real.sqrt (6039 / 6400) := by
    rw [Real.cos_arcsin]; norm_num
  have hcos_b : (77711 / 80000 : ℝ) ≤ Real.cos t ∧
      Real.cos t ≤ (2428469 / 2500000 : ℝ) := by
    rw [hcos_eq]
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 77711 / 80000)]
      exact Real.sqrt_le_sqrt (by norm_num)
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2428469 / 2500000)]
      exact Real.sqrt_le_sqrt (by norm_num)
  have hb_pos :
      ((box19_80Pos.v5_0_lo : ℝ) ≤ steffenFlexV5 t 0 ∧
        steffenFlexV5 t 0 ≤ box19_80Pos.v5_0_hi) ∧
      ((box19_80Pos.v5_1_lo : ℝ) ≤ steffenFlexV5 t 1 ∧
        steffenFlexV5 t 1 ≤ box19_80Pos.v5_1_hi) ∧
      ((box19_80Pos.v5_2_lo : ℝ) ≤ steffenFlexV5 t 2 ∧
        steffenFlexV5 t 2 ≤ box19_80Pos.v5_2_hi) ∧
      ((box19_80Pos.v6_0_lo : ℝ) ≤ steffenFlexV6 t 0 ∧
        steffenFlexV6 t 0 ≤ box19_80Pos.v6_0_hi) ∧
      ((box19_80Pos.v6_1_lo : ℝ) ≤ steffenFlexV6 t 1 ∧
        steffenFlexV6 t 1 ≤ box19_80Pos.v6_1_hi) ∧
      ((box19_80Pos.v6_2_lo : ℝ) ≤ steffenFlexV6 t 2 ∧
        steffenFlexV6 t 2 ≤ box19_80Pos.v6_2_hi) := by
    apply flexBranchBox_sound box19_80Pos t
    · dsimp only [box19_80Pos]; norm_num [hsin]
    · dsimp only [box19_80Pos]; norm_num; exact hcos_b
    all_goals (dsimp only [box19_80Pos]; norm_num [max_def, min_def])
  have hb_neg :
      ((box19_80Neg.v5_0_lo : ℝ) ≤ steffenFlexV5 (-t) 0 ∧
        steffenFlexV5 (-t) 0 ≤ box19_80Neg.v5_0_hi) ∧
      ((box19_80Neg.v5_1_lo : ℝ) ≤ steffenFlexV5 (-t) 1 ∧
        steffenFlexV5 (-t) 1 ≤ box19_80Neg.v5_1_hi) ∧
      ((box19_80Neg.v5_2_lo : ℝ) ≤ steffenFlexV5 (-t) 2 ∧
        steffenFlexV5 (-t) 2 ≤ box19_80Neg.v5_2_hi) ∧
      ((box19_80Neg.v6_0_lo : ℝ) ≤ steffenFlexV6 (-t) 0 ∧
        steffenFlexV6 (-t) 0 ≤ box19_80Neg.v6_0_hi) ∧
      ((box19_80Neg.v6_1_lo : ℝ) ≤ steffenFlexV6 (-t) 1 ∧
        steffenFlexV6 (-t) 1 ≤ box19_80Neg.v6_1_hi) ∧
      ((box19_80Neg.v6_2_lo : ℝ) ≤ steffenFlexV6 (-t) 2 ∧
        steffenFlexV6 (-t) 2 ≤ box19_80Neg.v6_2_hi) := by
    apply flexBranchBox_sound box19_80Neg (-t)
    · dsimp only [box19_80Neg]; norm_num [Real.sin_neg, hsin]
    · dsimp only [box19_80Neg]; norm_num; exact hcos_b
    all_goals (dsimp only [box19_80Neg]; norm_num [max_def, min_def])
  obtain ⟨s31_l, s31_u⟩ := sqrt_31_rat_bounds
  obtain ⟨s166_l, s166_u⟩ := sqrt_166_rat_bounds
  have hs31_cos_lo : 81126 ≤ 10000 * (3 * Real.sqrt 31 / 2 * Real.cos t) := by
    have : (5567764 / 1000000 : ℝ) * (77711 / 80000) ≤ Real.sqrt 31 * Real.cos t :=
      mul_le_mul s31_l hcos_b.1 (by norm_num) (by positivity)
    linarith
  have hs31_cos_hi : 10000 * (3 * Real.sqrt 31 / 2 * Real.cos t) ≤ 81127 := by
    have : Real.sqrt 31 * Real.cos t ≤ (5567765 / 1000000 : ℝ) * (2428469 / 2500000) :=
      mul_le_mul s31_u hcos_b.2 (by linarith [hcos_b.1]) (by norm_num)
    linarith
  rcases hb_pos with ⟨hp50, hp51, hp52, hp60, hp61, hp62⟩
  rcases hb_neg with ⟨hn50, hn51, hn52, hn60, hn61, hn62⟩
  dsimp only [box19_80Pos, box19_80Neg] at hp50 hp51 hp52 hp60 hp61 hp62
  dsimp only [box19_80Pos, box19_80Neg] at hn50 hn51 hn52 hn60 hn61 hn62
  fin_cases i <;> fin_cases k <;>
    (dsimp only [lo19_80, hi19_80];
      simp only [steffenFlexVertex_def, steffenVertex_zero, steffenVertex_one,
        steffenVertex_two, steffenVertex_three, WithLp.ofLp_toLp];
      norm_num [hsin];
      first | done | exact ⟨by linarith, by linarith⟩)

/-- At $t = \arcsin(19/80)$, the edge $\{v_2(t), v_3(t)\}$ (`{1, 2}`) intersects the face
$\{v_7(t), v_8(t), v_9(t)\}$ (`{6, 7, 8}`). -/
theorem steffenFlex_intersectBeta_edge12_tri678 :
    (steffenFlex (Real.arcsin (19 / 80)) '' steffenComplex.simplexSet {1, 2} ∩
      steffenFlex (Real.arcsin (19 / 80)) ''
        steffenComplex.simplexSet {6, 7, 8}).Nonempty := by
  rw [steffenFlex_def]
  exact (nonempty_inter_of_iv_intersectBeta (by norm_num : (0 : ℝ) < 10000) lo19_80 hi19_80
    (by rw [← steffenFlex_def]; exact steffenFlex_isPolyhedron arcsin_19_80_mem_Icc)
    steffenFlexVertex_19_80_scaled_bounds (δ := (1, 2)) (Δ := (6, 7, 8))
    (by decide) (by decide) (by decide)).1

/-- At $t = \arcsin(19/80)$, the edge $\{v_7(t), v_8(t)\}$ (`{6, 7}`) intersects the face
$\{v_1(t), v_2(t), v_3(t)\}$ (`{0, 1, 2}`). -/
theorem steffenFlex_intersectBeta_edge67_tri012 :
    (steffenFlex (Real.arcsin (19 / 80)) '' steffenComplex.simplexSet {6, 7} ∩
      steffenFlex (Real.arcsin (19 / 80)) ''
        steffenComplex.simplexSet {0, 1, 2}).Nonempty := by
  rw [steffenFlex_def]
  exact (nonempty_inter_of_iv_intersectBeta (by norm_num : (0 : ℝ) < 10000) lo19_80 hi19_80
    (by rw [← steffenFlex_def]; exact steffenFlex_isPolyhedron arcsin_19_80_mem_Icc)
    steffenFlexVertex_19_80_scaled_bounds (δ := (6, 7)) (Δ := (0, 1, 2))
    (by decide) (by decide) (by decide)).1

/-- **Section 5 Self-Intersection at $t = \arcsin(19/80)$**: Steffen's flexed polyhedron
`steffenFlex (Real.arcsin (19 / 80))` is not embedded in $\mathbb{R}^3$. -/
theorem steffenFlex_not_isEmbedded_at_arcsin_19_80 :
    ¬ steffenComplex.IsEmbeddedPolyhedron (steffenFlex (Real.arcsin (19 / 80))) := by
  rw [steffenFlex_def]
  exact (nonempty_inter_of_iv_intersectBeta (by norm_num : (0 : ℝ) < 10000) lo19_80 hi19_80
    (by rw [← steffenFlex_def]; exact steffenFlex_isPolyhedron arcsin_19_80_mem_Icc)
    steffenFlexVertex_19_80_scaled_bounds (δ := (1, 2)) (Δ := (6, 7, 8))
    (by decide) (by decide) (by decide)).2

end

end SteffenPolyhedron
