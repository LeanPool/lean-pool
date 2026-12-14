/-
Copyright (c) 2026 Toru Tanaka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toru Tanaka, The-Anh Vu-Le
-/

/-
Modified from Toru Tanaka's MIT-licensed planar-opaque-set-bounds,
commit e8b63244eae652bdfc34d297c5c00a1f73c2118e.
The original copyright and permission notice follows.

MIT License

Copyright (c) 2026 Toru Tanaka

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module


public import LeanPool.OpaqueSets.External.Tanaka.TardosReduction
public import LeanPool.OpaqueSets.External.Tanaka.CrossingLemma

/-!
# An opaque set lower bound for the unit equilateral triangle

This module proves an improved lower bound for rectifiable opaque sets (barriers) of the unit
equilateral triangle `unitEquilateralTriangle = convexHull ℝ {(0, 0), (1, 0), (1/2, √3/2)}`
(side length `1`, perimeter `3`, Jones bound `3/2`):

* **Unrestricted barriers (`equilateralTriangle_opaque_lower_bound`)**:
  Every rectifiable barrier `B` for `unitEquilateralTriangle` satisfies
  `B.length ≥ ENNReal.ofReal (3 / 2 + 166 / 10 ^ 6)` (`3/2 + 1.66 × 10⁻⁴`),
  The excess above the Jones bound is `3.32 × 10⁸` times the excess in Izumi's
  bound `3/2 + 5 × 10⁻¹³` (arXiv:1509.03846).

## Proof summary

1. **Exact projection width**: For every angle `α`, the projection width of the triangle is
   `(|cos α| + |cos(α - π/3)| + |cos(α - 2π/3)|) / 2`, so its Crofton integral over `[0, π]`
   is `3` immediately from `lintegral_abs_cos_sub`.
2. **Steinerberger 3-angle identity**: `|cos θ| + |cos(θ - π/3)| + |cos(θ - 2π/3)| = 2 cos(phiTri
  θ)`,
   yielding `sumWeight penTri F ≤ totalLen F - 3/2 + (3/2) η`.
3. **3-disk viewing-angle hull (`ζ = 19 / 100`)**: Every point outside the intersection of the
   three edge disks sees `unitEquilateralTriangle` within an open missing arc of length `ζ`
   (by 120° rotation symmetry around the centroid `(1/2, √3/6)` and `missing_arc_of_cone_pair`).
4. **Diameter upper bound `D ≤ 2 / √3` and Pythagorean tangent duals**: Every point in the 3-disk
   intersection lies within `1 / √3` of the centroid (giving pairwise distance upper bound `2 /
     √3`),
   and four Pythagorean tangent-dual inequalities (using three rational unit vectors) certify
   `gap ≥ 2715 / 10 ^ 5` between the vertex-tip region `X_1` near `(1, 0)` and the left-edge
   region `X_2` near `(0, 0)` on `[π/2 - 0.6, π/2 + 0.6]`.
5. **Derivative-free 1D trigonometric Lagrange bounds & reflection symmetry**: All three
   trigonometric bounds `I1`, `I2a`, `I2b` close by 1-line Cauchy–Schwarz (`A² + B² ≤ C²`) or
   monotone box bounds; reflection across the altitude through `(1, 0)` reduces the `w_B` branch
   directly to the `w_A` branch, and the final bound in `Bout` closes globally via a single linear
   lower bound plus a negative-discriminant quadratic.
-/


open MeasureTheory Set
open scoped ENNReal


@[expose] public section

namespace PlanarOpaqueSets

/-! ## Triangle vertices, centroid, algebraic characterization, and compactness -/

private noncomputable def triA : E2 := mkE2 0 0
private noncomputable def triB : E2 := mkE2 1 0
private noncomputable def triC : E2 := mkE2 (1 / 2) (Real.sqrt 3 / 2)
/-- The centroid of the unit equilateral triangle. -/
noncomputable def triCentroid : E2 := mkE2 (1 / 2) (Real.sqrt 3 / 6)

private lemma triA_mem : triA ∈ unitEquilateralTriangle :=
  subset_convexHull ℝ _ (by simp [triA])

private lemma triB_mem : triB ∈ unitEquilateralTriangle :=
  subset_convexHull ℝ _ (by simp [triB])

private lemma triC_mem : triC ∈ unitEquilateralTriangle :=
  subset_convexHull ℝ _ (by simp [triC])

private lemma convex_unitEquilateralTriangle : Convex ℝ unitEquilateralTriangle :=
  convex_convexHull ℝ _

/-- Exact halfplane characterization of `unitEquilateralTriangle`:
`p ∈ T ↔ 0 ≤ p 1 ∧ √3 * p 0 + p 1 ≤ √3 ∧ 0 ≤ √3 * p 0 - p 1`. -/
lemma mem_unitEquilateralTriangle_iff (p : E2) :
    p ∈ unitEquilateralTriangle ↔
      0 ≤ p 1 ∧ Real.sqrt 3 * p 0 + p 1 ≤ Real.sqrt 3 ∧ 0 ≤ Real.sqrt 3 * p 0 - p 1 := by
  have hsq3_pos : 0 < Real.sqrt 3 := by positivity
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · intro hp
    let H : Set E2 := {q | 0 ≤ q 1 ∧ Real.sqrt 3 * q 0 + q 1 ≤ Real.sqrt 3 ∧ 0 ≤ Real.sqrt 3 * q 0
      - q 1}
    have hH_conv : Convex ℝ H := fun x hx y hy a b ha hb hab => by
      refine ⟨?_, ?_, ?_⟩
      · change 0 ≤ a * x 1 + b * y 1; nlinarith [hx.1, hy.1]
      · change Real.sqrt 3 * (a * x 0 + b * y 0) + (a * x 1 + b * y 1) ≤ Real.sqrt 3
        have : Real.sqrt 3 * (a * x 0 + b * y 0) + (a * x 1 + b * y 1) =
            a * (Real.sqrt 3 * x 0 + x 1) + b * (Real.sqrt 3 * y 0 + y 1) := by ring
        nlinarith [hx.2.1, hy.2.1]
      · change 0 ≤ Real.sqrt 3 * (a * x 0 + b * y 0) - (a * x 1 + b * y 1)
        have : Real.sqrt 3 * (a * x 0 + b * y 0) - (a * x 1 + b * y 1) =
            a * (Real.sqrt 3 * x 0 - x 1) + b * (Real.sqrt 3 * y 0 - y 1) := by ring
        nlinarith [hx.2.2, hy.2.2]
    have hsub : ({mkE2 0 0, mkE2 1 0, mkE2 (1 / 2) (Real.sqrt 3 / 2)} : Set E2) ⊆ H := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by simp, by simp, by simp⟩
      · exact ⟨by simp, by simp, by simp⟩
      · refine ⟨by simp only [Fin.isValue, one_div, mkE2_one]; positivity, ?_, ?_⟩
        · simp only [mkE2_zero, mkE2_one]; linarith
        · simp only [mkE2_zero, mkE2_one]; linarith
    exact convexHull_min hsub hH_conv hp
  · rintro ⟨hy0, hright, hleft⟩
    let c : ℝ := 2 * p 1 / Real.sqrt 3
    let b : ℝ := (Real.sqrt 3 * p 0 - p 1) / Real.sqrt 3
    let a : ℝ := (Real.sqrt 3 - Real.sqrt 3 * p 0 - p 1) / Real.sqrt 3
    have ha0 : 0 ≤ a := div_nonneg (by linarith) hsq3_pos.le
    have hb0 : 0 ≤ b := div_nonneg hleft hsq3_pos.le
    have hc0 : 0 ≤ c := div_nonneg (by linarith) hsq3_pos.le
    have habc : a + b + c = 1 := by
      dsimp only [a, b, c]; field_simp [hsq3_pos.ne']; ring
    have hp_eq : p = a • triA + b • triB + c • triC := by
      ext i; fin_cases i
      · change p 0 = a * 0 + b * 1 + c * (1 / 2)
        dsimp only [a, b, c]; field_simp [hsq3_pos.ne']; ring
      · change p 1 = a * 0 + b * 0 + c * (Real.sqrt 3 / 2)
        dsimp only [a, b, c]; field_simp [hsq3_pos.ne']; ring
    rw [hp_eq]
    by_cases hbc : b + c = 0
    · have hb_z : b = 0 := by linarith
      have hc_z : c = 0 := by linarith
      have ha_one : a = 1 := by linarith
      rw [ha_one, hb_z, hc_z]; simp [triA_mem]
    · have hbc_pos : 0 < b + c := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
      let q : E2 := (b / (b + c)) • triB + (c / (b + c)) • triC
      have hq_mem : q ∈ unitEquilateralTriangle :=
        convex_unitEquilateralTriangle triB_mem triC_mem
          (div_nonneg hb0 hbc_pos.le) (div_nonneg hc0 hbc_pos.le)
          (by field_simp [hbc_pos.ne'])
      have hcomb : a • triA + b • triB + c • triC = a • triA + (b + c) • q := by
        dsimp only [q]; rw [smul_add, smul_smul, smul_smul]
        rw [mul_div_cancel₀ _ hbc_pos.ne', mul_div_cancel₀ _ hbc_pos.ne', add_assoc]
      rw [hcomb]
      exact convex_unitEquilateralTriangle triA_mem hq_mem ha0 hbc_pos.le (by linarith)

lemma isCompact_unitEquilateralTriangle : IsCompact unitEquilateralTriangle := by
  have hclosed : IsClosed unitEquilateralTriangle := by
    have heq : unitEquilateralTriangle =
        {p : E2 | 0 ≤ p 1} ∩ {p : E2 | Real.sqrt 3 * p 0 + p 1 ≤ Real.sqrt 3} ∩
          {p : E2 | 0 ≤ Real.sqrt 3 * p 0 - p 1} := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_unitEquilateralTriangle_iff,
        and_assoc]
    rw [heq]
    have hc0 : Continuous (fun p : E2 => p 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have hc1 : Continuous (fun p : E2 => p 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact ((isClosed_le continuous_const hc1).inter
      (isClosed_le ((continuous_const.mul hc0).add hc1) continuous_const)).inter
      (isClosed_le continuous_const ((continuous_const.mul hc0).sub hc1))
  have hsub : unitEquilateralTriangle ⊆ Metric.closedBall (0 : E2) 1 := by
    refine convexHull_min ?_ (convex_closedBall (0 : E2) 1)
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rcases hq with rfl | rfl | rfl
    · have h0 : ‖mkE2 0 0‖ ^ 2 = 0 := by rw [norm_sq_eq]; simp
      nlinarith [norm_nonneg (mkE2 0 0)]
    · have h1 : ‖mkE2 1 0‖ ^ 2 = 1 := by rw [norm_sq_eq]; simp
      nlinarith [norm_nonneg (mkE2 1 0)]
    · have h2 : ‖mkE2 (1 / 2) (Real.sqrt 3 / 2)‖ ^ 2 = 1 := by
        rw [norm_sq_eq]; simp only [mkE2_zero, mkE2_one]; nlinarith
      nlinarith [norm_nonneg (mkE2 (1 / 2) (Real.sqrt 3 / 2))]
  exact (isCompact_closedBall (0 : E2) 1).of_isClosed_subset hclosed hsub

/-! ## Exact projection image and Crofton integral (`∫₀^π width(T, α) dα = 3`) -/

private lemma proj_triA (α : ℝ) : proj α triA = 0 := by simp [proj, triA]
private lemma proj_triB (α : ℝ) : proj α triB = Real.cos α := by simp [proj, triB]
private lemma proj_triC (α : ℝ) : proj α triC = Real.cos (α - Real.pi / 3) := by
  simp only [proj, triC, mkE2_zero, mkE2_one, Real.cos_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  ring

/-- For any `α`, the projection of `unitEquilateralTriangle` onto direction `α` is the closed
interval spanned by its three vertices. -/
lemma proj_image_unitEquilateralTriangle (α : ℝ) :
    proj α '' unitEquilateralTriangle =
      Set.Icc (min 0 (min (Real.cos α) (Real.cos (α - Real.pi / 3))))
              (max 0 (max (Real.cos α) (Real.cos (α - Real.pi / 3)))) := by
  set lo := min 0 (min (Real.cos α) (Real.cos (α - Real.pi / 3)))
  set hi := max 0 (max (Real.cos α) (Real.cos (α - Real.pi / 3)))
  have hsq3_pos : 0 < Real.sqrt 3 := by positivity
  ext t
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hy0, hright, hleft⟩ := (mem_unitEquilateralTriangle_iff p).mp hp
    let c : ℝ := 2 * p 1 / Real.sqrt 3
    let b : ℝ := (Real.sqrt 3 * p 0 - p 1) / Real.sqrt 3
    let a : ℝ := (Real.sqrt 3 - Real.sqrt 3 * p 0 - p 1) / Real.sqrt 3
    have ha0 : 0 ≤ a := div_nonneg (by linarith) hsq3_pos.le
    have hb0 : 0 ≤ b := div_nonneg hleft hsq3_pos.le
    have hc0 : 0 ≤ c := div_nonneg (by linarith) hsq3_pos.le
    have habc : a + b + c = 1 := by dsimp only [a, b, c]; field_simp [hsq3_pos.ne']; ring
    have hcomb : proj α p = a * 0 + b * Real.cos α + c * Real.cos (α - Real.pi / 3) := by
      have hp_eq : p = a • triA + b • triB + c • triC := by
        ext i; fin_cases i
        · change p 0 = a * 0 + b * 1 + c * (1 / 2)
          dsimp only [a, b, c]; field_simp [hsq3_pos.ne']; ring
        · change p 1 = a * 0 + b * 0 + c * (Real.sqrt 3 / 2)
          dsimp only [a, b, c]; field_simp [hsq3_pos.ne']; ring
      rw [hp_eq, proj_add, proj_add, proj_smul, proj_smul, proj_smul, proj_triA, proj_triB,
        proj_triC]
    have hloA : lo ≤ 0 := min_le_left _ _
    have hloB : lo ≤ Real.cos α := (min_le_right _ _).trans (min_le_left _ _)
    have hloC : lo ≤ Real.cos (α - Real.pi / 3) := (min_le_right _ _).trans (min_le_right _ _)
    have hhiA : 0 ≤ hi := le_max_left _ _
    have hhiB : Real.cos α ≤ hi := (le_max_left _ _).trans (le_max_right _ _)
    have hhiC : Real.cos (α - Real.pi / 3) ≤ hi := (le_max_right _ _).trans (le_max_right _ _)
    rw [hcomb]
    exact ⟨by nlinarith, by nlinarith⟩
  · intro ht
    have hex_lo : ∃ u ∈ unitEquilateralTriangle, proj α u = lo := by
      rcases min_cases (0 : ℝ) (min (Real.cos α) (Real.cos (α - Real.pi / 3))) with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨triA, triA_mem, by rw [proj_triA]; exact h.symm⟩
      · rcases min_cases (Real.cos α) (Real.cos (α - Real.pi / 3)) with ⟨h2, _⟩ | ⟨h2, _⟩
        · exact ⟨triB, triB_mem, by rw [proj_triB, ← h2]; exact h.symm⟩
        · exact ⟨triC, triC_mem, by rw [proj_triC, ← h2]; exact h.symm⟩
    have hex_hi : ∃ v ∈ unitEquilateralTriangle, proj α v = hi := by
      rcases max_cases (0 : ℝ) (max (Real.cos α) (Real.cos (α - Real.pi / 3))) with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨triA, triA_mem, by rw [proj_triA]; exact h.symm⟩
      · rcases max_cases (Real.cos α) (Real.cos (α - Real.pi / 3)) with ⟨h2, _⟩ | ⟨h2, _⟩
        · exact ⟨triB, triB_mem, by rw [proj_triB, ← h2]; exact h.symm⟩
        · exact ⟨triC, triC_mem, by rw [proj_triC, ← h2]; exact h.symm⟩
    obtain ⟨u, hu, hpu⟩ := hex_lo
    obtain ⟨v, hv, hpv⟩ := hex_hi
    by_cases hEq : lo = hi
    · exact ⟨u, hu, by linarith [ht.1, ht.2, hpu, hEq]⟩
    · have hlt : lo < hi := lt_of_le_of_ne (le_trans ht.1 ht.2) hEq
      let s := (t - lo) / (hi - lo)
      refine ⟨(1 - s) • u + s • v,
        convex_unitEquilateralTriangle hu hv
          (sub_nonneg.mpr ((div_le_one (sub_pos.mpr hlt)).mpr (by linarith [ht.2])))
          (div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hlt.le)) (by ring), ?_⟩
      rw [proj_add, proj_smul, proj_smul, hpu, hpv]
      dsimp only [s]; field_simp [(sub_pos.mpr hlt).ne']; ring

private lemma proj_image_tri_zero :
    proj 0 '' unitEquilateralTriangle = Set.Icc (0 : ℝ) 1 := by
  rw [proj_image_unitEquilateralTriangle 0]
  have h1 : Real.cos (0 - Real.pi / 3) = 1 / 2 := by rw [zero_sub, Real.cos_neg,
    Real.cos_pi_div_three]
  rw [Real.cos_zero, h1]
  congr 1 <;> norm_num

private lemma proj_image_tri_pi_div_three :
    proj (Real.pi / 3) '' unitEquilateralTriangle = Set.Icc (0 : ℝ) 1 := by
  rw [proj_image_unitEquilateralTriangle (Real.pi / 3), sub_self, Real.cos_zero,
    Real.cos_pi_div_three]
  congr 1 <;> norm_num

private lemma proj_image_tri_two_pi_div_three :
    proj (2 * Real.pi / 3) '' unitEquilateralTriangle = Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  rw [proj_image_unitEquilateralTriangle (2 * Real.pi / 3)]
  have h1 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have h2 : Real.cos (2 * Real.pi / 3 - Real.pi / 3) = 1 / 2 := by
    rw [show (2 : ℝ) * Real.pi / 3 - Real.pi / 3 = Real.pi / 3 by ring, Real.cos_pi_div_three]
  rw [h1, h2]
  congr 1 <;> norm_num

private lemma proj_image_tri_pi_div_two :
    proj (Real.pi / 2) '' unitEquilateralTriangle = Set.Icc (0 : ℝ) (Real.sqrt 3 / 2) := by
  rw [proj_image_unitEquilateralTriangle (Real.pi / 2), Real.cos_pi_div_two]
  have h1 : Real.cos (Real.pi / 2 - Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show Real.pi / 2 - Real.pi / 3 = Real.pi / 6 by ring, Real.cos_pi_div_six]
  rw [h1]
  have hpos : 0 ≤ Real.sqrt 3 / 2 := by positivity
  rw [min_eq_left hpos, min_self, max_eq_right hpos, max_eq_right hpos]

private lemma proj_image_tri_five_pi_div_six :
    proj (5 * Real.pi / 6) '' unitEquilateralTriangle = Set.Icc (-(Real.sqrt 3 / 2)) 0 := by
  rw [proj_image_unitEquilateralTriangle (5 * Real.pi / 6)]
  have h1 : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
    rw [show (5 : ℝ) * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_six]
  have h2 : Real.cos (5 * Real.pi / 6 - Real.pi / 3) = 0 := by
    rw [show (5 : ℝ) * Real.pi / 6 - Real.pi / 3 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  rw [h1, h2]
  have hle : -(Real.sqrt 3 / 2) ≤ 0 := by linarith [show (0 : ℝ) ≤ Real.sqrt 3 / 2 by positivity]
  rw [min_eq_left hle, min_eq_right hle, max_eq_right hle, max_self]

private lemma max_sub_min_three (a b c : ℝ) :
    max a (max b c) - min a (min b c) = (|a - b| + |b - c| + |c - a|) / 2 := by
  rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc <;>
      rcases le_total a c with hac | hac
  · rw [max_eq_right hbc, max_eq_right hac, min_eq_left hbc, min_eq_left hab,
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
  · have h1 : a = b := by linarith
    have h2 : b = c := by linarith
    subst h1; subst h2; simp
  · rw [max_eq_left hbc, max_eq_right hab, min_eq_right hbc, min_eq_left hac,
      abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  · rw [max_eq_left hbc, max_eq_right hab, min_eq_right hbc, min_eq_right hac,
      abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_right hbc, max_eq_right hac, min_eq_left hbc, min_eq_right hab,
      abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
  · rw [max_eq_right hbc, max_eq_left hac, min_eq_left hbc, min_eq_right hab,
      abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  · have h1 : a = b := by linarith
    have h2 : b = c := by linarith
    subst h1; subst h2; simp
  · rw [max_eq_left hbc, max_eq_left hab, min_eq_right hbc, min_eq_right hac,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring

/-- Exact Crofton integral of `unitEquilateralTriangle`: perimeter `3`. -/
lemma lintegral_volume_proj_unitEquilateralTriangle :
    ∫⁻ α in Set.Icc (0 : ℝ) Real.pi, MeasureTheory.volume (proj α '' unitEquilateralTriangle) =
      ENNReal.ofReal 3 := by
  have hpt : ∀ α : ℝ, MeasureTheory.volume (proj α '' unitEquilateralTriangle) =
      ENNReal.ofReal (|Real.cos (α - 0)| / 2) +
      ENNReal.ofReal (|Real.cos (α - Real.pi / 3)| / 2) +
      ENNReal.ofReal (|Real.cos (α - 2 * Real.pi / 3)| / 2) := fun α => by
    rw [proj_image_unitEquilateralTriangle α, Real.volume_Icc]
    have hdiff : Real.cos (α - Real.pi / 3) - Real.cos α = Real.cos (α - 2 * Real.pi / 3) := by
      have hc2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
        rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
      have hs2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
        rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
          Real.sin_pi_div_three]
      rw [Real.cos_sub, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three, hc2, hs2]; ring
    have hw : max 0 (max (Real.cos α) (Real.cos (α - Real.pi / 3))) -
        min 0 (min (Real.cos α) (Real.cos (α - Real.pi / 3))) =
        |Real.cos (α - 0)| / 2 + |Real.cos (α - Real.pi / 3)| / 2 +
          |Real.cos (α - 2 * Real.pi / 3)| / 2 := by
      rw [max_sub_min_three, zero_sub, abs_neg, sub_zero, sub_zero,
        show Real.cos α - Real.cos (α - Real.pi / 3) = -(Real.cos (α - Real.pi / 3) - Real.cos α)
          by ring,
        abs_neg, hdiff]
      ring
    rw [hw, ENNReal.ofReal_add (add_nonneg (by positivity) (by positivity)) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  simp_rw [hpt]
  have hm : ∀ β : ℝ, Measurable (fun α : ℝ => ENNReal.ofReal (|Real.cos (α - β)| / 2)) := fun β =>
    ENNReal.measurable_ofReal.comp ((continuous_abs.comp (Real.continuous_cos.comp
      (continuous_id.sub continuous_const))).div_const 2).measurable
  have hm01 : Measurable (fun α : ℝ =>
      ENNReal.ofReal (|Real.cos (α - 0)| / 2) + ENNReal.ofReal (|Real.cos (α - Real.pi / 3)| / 2))
        :=
    (hm 0).add (hm (Real.pi / 3))
  rw [lintegral_add_left hm01, lintegral_add_left (hm 0)]
  have hhalf : ∀ β : ℝ, ∫⁻ α in Set.Icc (0 : ℝ) Real.pi, ENNReal.ofReal (|Real.cos (α - β)| / 2) =
      ENNReal.ofReal 1 := fun β => by
    have hmul : ∀ α : ℝ, ENNReal.ofReal (|Real.cos (α - β)| / 2) =
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal |Real.cos (α - β)| := fun α => by
      rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    simp_rw [hmul]
    have hm' : Measurable (fun α : ℝ => ENNReal.ofReal |Real.cos (α - β)|) :=
      ENNReal.measurable_ofReal.comp
        (continuous_abs.comp (Real.continuous_cos.comp (continuous_id.sub
          continuous_const))).measurable
    rw [lintegral_const_mul _ hm', lintegral_abs_cos_sub β, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [hhalf 0, hhalf (Real.pi / 3), hhalf (2 * Real.pi / 3),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-! ## Steinerberger 3-angle penalty `penTri` and penalty budget -/

/-- Angular distance from `θ` to the nearest triangle edge direction `{0, π/3, 2π/3}` modulo `π`. -/
noncomputable def phiTri (θ : ℝ) : ℝ :=
  min (angDistModPi θ 0) (min (angDistModPi θ (Real.pi / 3)) (angDistModPi θ (2 * Real.pi / 3)))

/-- Triangle orientation penalty `1 - cos (phiTri θ) ≥ 0`, vanishing iff `θ ∈ {0, π/3, 2π/3} (mod
π)`. -/
noncomputable def penTri (θ : ℝ) : ℝ :=
  1 - Real.cos (phiTri θ)

lemma penTri_nonneg (θ : ℝ) : 0 ≤ penTri θ := by
  unfold penTri; linarith [Real.cos_le_one (phiTri θ)]

private lemma cos_phiTri_on_Icc {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    (|Real.cos θ| + |Real.cos (θ - Real.pi / 3)| + |Real.cos (θ - 2 * Real.pi / 3)|) / 2 =
      Real.cos (phiTri θ) ∧
    (θ ≤ Real.pi / 6 → Real.cos (phiTri θ) = Real.cos θ) ∧
    (Real.pi / 6 ≤ θ → θ ≤ Real.pi / 2 → Real.cos (phiTri θ) = Real.cos (θ - Real.pi / 3)) ∧
    (Real.pi / 2 ≤ θ → θ ≤ 5 * Real.pi / 6 → Real.cos (phiTri θ) = Real.cos (θ - 2 * Real.pi / 3)) ∧
    (5 * Real.pi / 6 ≤ θ → Real.cos (phiTri θ) = -Real.cos θ) := by
  have hc2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hcos_p3 : Real.cos (θ - Real.pi / 3) = (1 / 2) * Real.cos θ + (Real.sqrt 3 / 2) * Real.sin
    θ := by
    rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have hcos_2p3 : Real.cos (θ - 2 * Real.pi / 3) = -(1 / 2) * Real.cos θ + (Real.sqrt 3 / 2) *
    Real.sin θ := by
    rw [Real.cos_sub, hc2, hs2]; ring
  have hphi_max : Real.cos (phiTri θ) =
      max |Real.cos θ| (max |Real.cos (θ - Real.pi / 3)| |Real.cos (θ - 2 * Real.pi / 3)|) := by
    have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ Real.pi / 2 → 0 ≤ b → b ≤ Real.pi / 2 →
        Real.cos (min a b) = max (Real.cos a) (Real.cos b) := fun a b ha0 ha2 hb0 hb2 => by
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab, max_eq_left (Real.strictAntiOn_cos.antitoneOn
          ⟨ha0, ha2.trans (by linarith [Real.pi_pos])⟩ ⟨hb0, hb2.trans
            (by linarith [Real.pi_pos])⟩ hab)]
      · rw [min_eq_right hba, max_eq_right (Real.strictAntiOn_cos.antitoneOn
          ⟨hb0, hb2.trans (by linarith [Real.pi_pos])⟩ ⟨ha0, ha2.trans
            (by linarith [Real.pi_pos])⟩ hba)]
    unfold phiTri
    rw [hmono _ _ (angDistModPi_nonneg _ _) (angDistModPi_le_pi_div_two _ _)
        (le_min (angDistModPi_nonneg _ _) (angDistModPi_nonneg _ _))
        ((min_le_left _ _).trans (angDistModPi_le_pi_div_two _ _)),
      hmono _ _ (angDistModPi_nonneg _ _) (angDistModPi_le_pi_div_two _ _)
        (angDistModPi_nonneg _ _) (angDistModPi_le_pi_div_two _ _),
      cos_angDistModPi, cos_angDistModPi, cos_angDistModPi, sub_zero]
  have hcos_nn : ∀ x : ℝ, -(Real.pi / 2) ≤ x → x ≤ Real.pi / 2 → 0 ≤ Real.cos x :=
    fun x h1 h2 => Real.cos_nonneg_of_mem_Icc ⟨h1, h2⟩
  have hcos_np : ∀ x : ℝ, Real.pi / 2 ≤ x → x ≤ 3 * Real.pi / 2 → Real.cos x ≤ 0 := fun x h1 h2 =>
    by
    have h := Real.cos_nonneg_of_mem_Icc (x := x - Real.pi) ⟨by linarith, by linarith⟩
    rw [Real.cos_sub_pi] at h; linarith
  have hcos_np_neg : ∀ x : ℝ, -(3 * Real.pi / 2) ≤ x → x ≤ -(Real.pi / 2) → Real.cos x ≤ 0 :=
    fun x h1 h2 => by
    have h := hcos_np (-x) (by linarith) (by linarith); rwa [Real.cos_neg] at h
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  have hsum_id : (|Real.cos θ| + |Real.cos (θ - Real.pi / 3)| + |Real.cos (θ - 2 * Real.pi / 3)|)
    / 2 =
      max |Real.cos θ| (max |Real.cos (θ - Real.pi / 3)| |Real.cos (θ - 2 * Real.pi / 3)|) := by
    by_cases h1 : θ ≤ Real.pi / 6
    · have hc0 := hcos_nn θ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hc1 := hcos_nn (θ - Real.pi / 3) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hc2' := hcos_np_neg (θ - 2 * Real.pi / 3) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
      rw [abs_of_nonneg hc0, abs_of_nonneg hc1, abs_of_nonpos hc2']
      have hsum : (Real.cos θ + Real.cos (θ - Real.pi / 3) + -Real.cos (θ - 2 * Real.pi / 3)) / 2
        = Real.cos θ := by
        rw [hcos_p3, hcos_2p3]; ring
      have hge1 : Real.cos (θ - Real.pi / 3) ≤ Real.cos θ := by linarith [hsum, hc2']
      have hge2 : -Real.cos (θ - 2 * Real.pi / 3) ≤ Real.cos θ := by linarith [hsum, hc1]
      rw [hsum, max_eq_left (max_le hge1 hge2)]
    · push Not at h1
      by_cases h2 : θ ≤ Real.pi / 2
      · have hc0 := hcos_nn θ (by linarith [Real.pi_pos]) h2
        have hc1 := hcos_nn (θ - Real.pi / 3) (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])
        have hc2' := hcos_nn (θ - 2 * Real.pi / 3) (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])
        rw [abs_of_nonneg hc0, abs_of_nonneg hc1, abs_of_nonneg hc2']
        have hsum : (Real.cos θ + Real.cos (θ - Real.pi / 3) + Real.cos (θ - 2 * Real.pi / 3)) / 2 =
            Real.cos (θ - Real.pi / 3) := by rw [hcos_p3, hcos_2p3]; ring
        have hge0 : Real.cos θ ≤ Real.cos (θ - Real.pi / 3) := by linarith [hsum, hc2']
        have hge2 : Real.cos (θ - 2 * Real.pi / 3) ≤ Real.cos (θ - Real.pi / 3) :=
          by linarith [hsum, hc0]
        rw [hsum, max_eq_left hge2, max_eq_right hge0]
      · push Not at h2
        by_cases h3 : θ ≤ 5 * Real.pi / 6
        · have hc0 := hcos_np θ h2.le (by linarith [Real.pi_pos])
          have hc1 := hcos_nn (θ - Real.pi / 3) (by linarith [Real.pi_pos])
            (by linarith [Real.pi_pos])
          have hc2' := hcos_nn (θ - 2 * Real.pi / 3) (by linarith [Real.pi_pos])
            (by linarith [Real.pi_pos])
          rw [abs_of_nonpos hc0, abs_of_nonneg hc1, abs_of_nonneg hc2']
          have hsum : (-Real.cos θ + Real.cos (θ - Real.pi / 3) + Real.cos (θ - 2 * Real.pi / 3))
            / 2 =
              Real.cos (θ - 2 * Real.pi / 3) := by rw [hcos_p3, hcos_2p3]; ring
          have hge0 : -Real.cos θ ≤ Real.cos (θ - 2 * Real.pi / 3) := by linarith [hsum, hc1]
          have hge1 : Real.cos (θ - Real.pi / 3) ≤ Real.cos (θ - 2 * Real.pi / 3) :=
            by linarith [hsum, hc0]
          rw [hsum, max_eq_right hge1, max_eq_right hge0]
        · push Not at h3
          have hc0 := hcos_np θ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
          have hc1 := hcos_np (θ - Real.pi / 3) (by linarith [Real.pi_pos])
            (by linarith [Real.pi_pos])
          have hc2' := hcos_nn (θ - 2 * Real.pi / 3) (by linarith [Real.pi_pos])
            (by linarith [Real.pi_pos])
          rw [abs_of_nonpos hc0, abs_of_nonpos hc1, abs_of_nonneg hc2']
          have hsum : (-Real.cos θ + -Real.cos (θ - Real.pi / 3) + Real.cos (θ - 2 * Real.pi / 3))
            / 2 =
              -Real.cos θ := by rw [hcos_p3, hcos_2p3]; ring
          have hge1 : -Real.cos (θ - Real.pi / 3) ≤ -Real.cos θ := by linarith [hsum, hc2']
          have hge2 : Real.cos (θ - 2 * Real.pi / 3) ≤ -Real.cos θ := by linarith [hsum, hc1]
          rw [hsum, max_eq_left (max_le hge1 hge2)]
  refine ⟨by rw [hphi_max, hsum_id], ?_, ?_, ?_, ?_⟩
  · intro h1
    have hc0 := hcos_nn θ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hc1 := hcos_nn (θ - Real.pi / 3) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hc2' := hcos_np_neg (θ - 2 * Real.pi / 3) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
    rw [hphi_max, ← hsum_id, abs_of_nonneg hc0, abs_of_nonneg hc1, abs_of_nonpos hc2', hcos_p3,
      hcos_2p3]; ring
  · intro h1 h2
    have hc0 := hcos_nn θ (by linarith [Real.pi_pos]) h2
    have hc1 := hcos_nn (θ - Real.pi / 3) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hc2' := hcos_nn (θ - 2 * Real.pi / 3) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
    rw [hphi_max, ← hsum_id, abs_of_nonneg hc0, abs_of_nonneg hc1, abs_of_nonneg hc2', hcos_p3,
      hcos_2p3]; ring
  · intro h2 h3
    have hc0 := hcos_np θ h2 (by linarith [Real.pi_pos])
    have hc1 := hcos_nn (θ - Real.pi / 3) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hc2' := hcos_nn (θ - 2 * Real.pi / 3) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
    rw [hphi_max, ← hsum_id, abs_of_nonpos hc0, abs_of_nonneg hc1, abs_of_nonneg hc2', hcos_p3,
      hcos_2p3]; ring
  · intro h3
    have hc0 := hcos_np θ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hc1 := hcos_np (θ - Real.pi / 3) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hc2' := hcos_nn (θ - 2 * Real.pi / 3) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
    rw [hphi_max, ← hsum_id, abs_of_nonpos hc0, abs_of_nonpos hc1, abs_of_nonneg hc2', hcos_p3,
      hcos_2p3]; ring

private lemma angDistModPi_add_int_mul_pi (θ α : ℝ) (k : ℤ) :
    angDistModPi (θ + (k : ℝ) * Real.pi) α = angDistModPi θ α := by
  unfold angDistModPi
  rw [show θ + (k : ℝ) * Real.pi - α = (θ - α) + (k : ℝ) * Real.pi by ring,
    Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

private lemma cos_phiTri_eq_half_sum (θ : ℝ) :
    (|Real.cos θ| + |Real.cos (θ - Real.pi / 3)| + |Real.cos (θ - 2 * Real.pi / 3)|) / 2 =
      Real.cos (phiTri θ) := by
  let k : ℤ := ⌊θ / Real.pi⌋
  let t : ℝ := θ - (k : ℝ) * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht0 : 0 ≤ t := by
    have hfl := Int.floor_le (θ / Real.pi)
    have : (k : ℝ) * Real.pi ≤ θ := by rwa [le_div_iff₀ hpi] at hfl
    dsimp only [t]; linarith
  have htpi : t ≤ Real.pi := by
    have hfl := Int.lt_floor_add_one (θ / Real.pi)
    have : θ < ((k : ℝ) + 1) * Real.pi := by rwa [div_lt_iff₀ hpi] at hfl
    dsimp only [t]; linarith
  have hθ : θ = t + (k : ℝ) * Real.pi := by dsimp only [t]; ring
  have hshift : ∀ β : ℝ, |Real.cos (θ - β)| = |Real.cos (t - β)| := fun β => by
    rw [hθ, show t + (k : ℝ) * Real.pi - β = (t - β) + (k : ℝ) * Real.pi by ring,
      Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hphi : phiTri θ = phiTri t := by
    rw [hθ]; unfold phiTri
    rw [angDistModPi_add_int_mul_pi, angDistModPi_add_int_mul_pi, angDistModPi_add_int_mul_pi]
  rw [show |Real.cos θ| = |Real.cos (θ - 0)| by rw [sub_zero], hshift 0, sub_zero,
    hshift (Real.pi / 3), hshift (2 * Real.pi / 3), hphi]
  exact (cos_phiTri_on_Icc ht0 htpi).1

private lemma tri_proj_cover_Icc {F : List Seg} {η α u v : ℝ}
    (hop : AlmostOpaque unitEquilateralTriangle F η) (hη : 0 ≤ η) (huv : u ≤ v)
    (hIcc : proj α '' unitEquilateralTriangle = Set.Icc u v) :
    v - u - η ≤ sumWeight (fun θ => |Real.cos (θ - α)|) F := by
  have h1 := strip_cover_of_almostOpaque (K := unitEquilateralTriangle) (F := F)
    (F_reg := F) (F_out := []) (F_rest := []) (u := u) (v := v) hop hη huv
    (by rw [hIcc]) (by simp [unionProj]) (by simp)
  simp only [totalLen, List.map_nil, List.sum_nil, add_zero] at h1
  have heq : (F.map fun s => s.projLen α).sum = sumWeight (fun θ => |Real.cos (θ - α)|) F := by
    rw [sumWeight_projLen]; congr 1; ext θ; rw [← Real.cos_neg (α - θ), neg_sub]
  linarith only [h1, heq]

/-- Penalty budget for `unitEquilateralTriangle`: every `AlmostOpaque` segment list `F` satisfies
`sumWeight penTri F ≤ totalLen F - 3 / 2 + (3 / 2) * η`. -/
lemma sumWeight_penTri_le {F : List Seg} {η : ℝ}
    (hop : AlmostOpaque unitEquilateralTriangle F η) (hη : 0 ≤ η) :
    sumWeight penTri F ≤ totalLen F - 3 / 2 + 3 / 2 * η := by
  have h0 : 1 - η ≤ sumWeight (fun θ => |Real.cos (θ - 0)|) F := by
    have h := tri_proj_cover_Icc hop hη (by norm_num) proj_image_tri_zero; linarith only [h]
  have h1 : 1 - η ≤ sumWeight (fun θ => |Real.cos (θ - Real.pi / 3)|) F := by
    have h := tri_proj_cover_Icc hop hη (by norm_num) proj_image_tri_pi_div_three; linarith only [h]
  have h2 : 1 - η ≤ sumWeight (fun θ => |Real.cos (θ - 2 * Real.pi / 3)|) F := by
    have h := tri_proj_cover_Icc hop hη (by norm_num) proj_image_tri_two_pi_div_three; linarith
      only [h]
  have hpen : sumWeight penTri F =
      totalLen F - (sumWeight (fun θ => |Real.cos (θ - 0)|) F +
        sumWeight (fun θ => |Real.cos (θ - Real.pi / 3)|) F +
        sumWeight (fun θ => |Real.cos (θ - 2 * Real.pi / 3)|) F) / 2 := by
    rw [← sumWeight_one F, ← sumWeight_add, ← sumWeight_add]
    have hsplit : ∀ L : List Seg, sumWeight (fun _ => (1 : ℝ)) L -
        sumWeight (fun θ => |Real.cos (θ - 0)| + |Real.cos (θ - Real.pi / 3)| +
          |Real.cos (θ - 2 * Real.pi / 3)|) L / 2 =
        sumWeight (fun θ => 1 - (|Real.cos (θ - 0)| + |Real.cos (θ - Real.pi / 3)| +
          |Real.cos (θ - 2 * Real.pi / 3)|) / 2) L := fun L => by
      induction L with
      | nil => simp [sumWeight]
      | cons s tl ih => simp only [sumWeight_cons] at ih ⊢; rw [← ih]; ring
    rw [hsplit F]
    congr 1; ext θ
    unfold penTri
    rw [sub_zero, cos_phiTri_eq_half_sum]
  linarith

/-! ## 120° rotation symmetry and 3-disk viewing-angle hull `triangleDisks` -/

/-- Counterclockwise 120° rotation around `triCentroid = (1/2, √3/6)`.
Maps `triA ↦ triB ↦ triC ↦ triA` and preserves `unitEquilateralTriangle`. -/
noncomputable def rot120 (p : E2) : E2 :=
  mkE2 (1 / 2 - (p 0 - 1 / 2) / 2 - (p 1 - Real.sqrt 3 / 6) * Real.sqrt 3 / 2)
       (Real.sqrt 3 / 6 + (p 0 - 1 / 2) * Real.sqrt 3 / 2 - (p 1 - Real.sqrt 3 / 6) / 2)

private lemma rot120_mem_tri {p : E2} (hp : p ∈ unitEquilateralTriangle) :
    rot120 p ∈ unitEquilateralTriangle := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [mem_unitEquilateralTriangle_iff] at hp ⊢
  simp only [rot120, mkE2_zero, mkE2_one]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Real.sqrt 3 / 6 + (p 0 - 1 / 2) * Real.sqrt 3 / 2 - (p 1 - Real.sqrt 3 / 6) / 2 =
        (Real.sqrt 3 * p 0 - p 1) / 2 := by ring
    linarith [hp.2.2]
  · have h1 : Real.sqrt 3 * (1 / 2 - (p 0 - 1 / 2) / 2 - (p 1 - Real.sqrt 3 / 6) * Real.sqrt 3 /
    2) +
        (Real.sqrt 3 / 6 + (p 0 - 1 / 2) * Real.sqrt 3 / 2 - (p 1 - Real.sqrt 3 / 6) / 2) =
        Real.sqrt 3 - 2 * p 1 := by
      have hexp : (p 1 - Real.sqrt 3 / 6) * Real.sqrt 3 * Real.sqrt 3 =
          (p 1 - Real.sqrt 3 / 6) * Real.sqrt 3 ^ 2 := by ring
      nlinarith
    linarith [hp.1]
  · have h1 : Real.sqrt 3 * (1 / 2 - (p 0 - 1 / 2) / 2 - (p 1 - Real.sqrt 3 / 6) * Real.sqrt 3 /
    2) -
        (Real.sqrt 3 / 6 + (p 0 - 1 / 2) * Real.sqrt 3 / 2 - (p 1 - Real.sqrt 3 / 6) / 2) =
        Real.sqrt 3 - Real.sqrt 3 * p 0 - p 1 := by
      have hexp : (p 1 - Real.sqrt 3 / 6) * Real.sqrt 3 * Real.sqrt 3 =
          (p 1 - Real.sqrt 3 / 6) * Real.sqrt 3 ^ 2 := by ring
      nlinarith
    linarith [hp.2.1]

private lemma proj_rot120_sub (α : ℝ) (p q : E2) :
    proj (α + 2 * Real.pi / 3) (rot120 p) - proj (α + 2 * Real.pi / 3) (rot120 q) =
      proj α p - proj α q := by
  have hc2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [proj, rot120, mkE2_zero, mkE2_one, Real.cos_add, Real.sin_add, hc2, hs2]
  ring_nf; rw [hsq3]; ring

private lemma missing_arc_rot120 {p : E2} {ζ : ℝ}
    (h : ∃ α₀ : ℝ, ∀ α ∈ Set.Ioo (α₀ - ζ / 2) (α₀ + ζ / 2),
      proj α (rot120 p) ∉ proj α '' unitEquilateralTriangle) :
    ∃ α₀ : ℝ, ∀ α ∈ Set.Ioo (α₀ - ζ / 2) (α₀ + ζ / 2),
      proj α p ∉ proj α '' unitEquilateralTriangle := by
  obtain ⟨α₀, hα₀⟩ := h
  refine ⟨α₀ - 2 * Real.pi / 3, fun α hα ⟨q, hq, hqeq⟩ => ?_⟩
  have hα' : α + 2 * Real.pi / 3 ∈ Set.Ioo (α₀ - ζ / 2) (α₀ + ζ / 2) :=
    ⟨by linarith [hα.1], by linarith [hα.2]⟩
  refine hα₀ (α + 2 * Real.pi / 3) hα' ⟨rot120 q, rot120_mem_tri hq, ?_⟩
  have hsub := proj_rot120_sub α q p
  linarith

private lemma dist_rot120 (p q : E2) : dist (rot120 p) (rot120 q) = dist p q := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : dist (rot120 p) (rot120 q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq]; simp only [rot120, mkE2_zero, mkE2_one]
    have h1 : Real.sqrt 3 * Real.sqrt 3 = 3 := by rw [← sq, hsq3]
    set dx := p 0 - q 0
    set dy := p 1 - q 1
    have hx : (1 / 2 - (p 0 - 1 / 2) / 2 - (p 1 - Real.sqrt 3 / 6) * Real.sqrt 3 / 2) -
        (1 / 2 - (q 0 - 1 / 2) / 2 - (q 1 - Real.sqrt 3 / 6) * Real.sqrt 3 / 2) =
        -(dx / 2) - dy * Real.sqrt 3 / 2 := by dsimp only [dx, dy]; ring
    have hy : (Real.sqrt 3 / 6 + (p 0 - 1 / 2) * Real.sqrt 3 / 2 - (p 1 - Real.sqrt 3 / 6) / 2) -
        (Real.sqrt 3 / 6 + (q 0 - 1 / 2) * Real.sqrt 3 / 2 - (q 1 - Real.sqrt 3 / 6) / 2) =
        dx * Real.sqrt 3 / 2 - dy / 2 := by dsimp only [dx, dy]; ring
    rw [hx, hy]
    have hexp : (-(dx / 2) - dy * Real.sqrt 3 / 2) ^ 2 + (dx * Real.sqrt 3 / 2 - dy / 2) ^ 2 =
        (dx ^ 2 + dy ^ 2) * (1 / 4 + Real.sqrt 3 ^ 2 / 4) := by ring
    rw [hexp, hsq3]; ring
  nlinarith [dist_nonneg (x := rot120 p) (y := rot120 q), dist_nonneg (x := p) (y := q)]

private lemma rot120_cube (p : E2) : rot120 (rot120 (rot120 p)) = p := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq3]
  have h4 : Real.sqrt 3 ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hsq3]; norm_num
  ext i; fin_cases i
  · change (rot120 (rot120 (rot120 p))) 0 = p 0
    simp only [rot120, mkE2_zero, mkE2_one]; ring_nf; simp only [hsq3, h3, h4]; ring
  · change (rot120 (rot120 (rot120 p))) 1 = p 1
    simp only [rot120, mkE2_zero, mkE2_one]; ring_nf; simp only [hsq3, h3]; ring

/-- The three edge viewing-angle disks `D_1, D_2, D_3` of radius `1 / (2 sin ζ)` for
`unitEquilateralTriangle`, generated by `120°` rotation of the bottom-edge disk centered at
`(1/2, cot ζ / 2)`. -/
noncomputable def triangleDisks (ζ : ℝ) : List (E2 × ℝ) :=
  let hc := Real.cos ζ / (2 * Real.sin ζ)
  let r := 1 / (2 * Real.sin ζ)
  let c1 := mkE2 (1 / 2) hc
  [(c1, r), (rot120 c1, r), (rot120 (rot120 c1), r)]

private lemma rot120_c1_coords (ζ : ℝ) :
    let hc := Real.cos ζ / (2 * Real.sin ζ)
    rot120 (mkE2 (1 / 2) hc) =
      mkE2 (3 / 4 - hc * Real.sqrt 3 / 2) (Real.sqrt 3 / 4 - hc / 2) := by
  intro hc
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i
  · change (rot120 (mkE2 (1 / 2) hc)) 0 = (mkE2 (3 / 4 - hc * Real.sqrt 3 / 2) (Real.sqrt 3 / 4 -
    hc / 2)) 0
    simp only [rot120, mkE2_zero, mkE2_one]; ring_nf; rw [hsq3]; ring
  · change (rot120 (mkE2 (1 / 2) hc)) 1 = (mkE2 (3 / 4 - hc * Real.sqrt 3 / 2) (Real.sqrt 3 / 4 -
    hc / 2)) 1
    simp only [rot120, mkE2_zero, mkE2_one]; ring

private lemma rot120_c2_coords (ζ : ℝ) :
    let hc := Real.cos ζ / (2 * Real.sin ζ)
    rot120 (rot120 (mkE2 (1 / 2) hc)) =
      mkE2 (1 / 4 + hc * Real.sqrt 3 / 2) (Real.sqrt 3 / 4 - hc / 2) := by
  intro hc
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [rot120_c1_coords]
  ext i; fin_cases i
  · change (rot120 (mkE2 (3 / 4 - hc * Real.sqrt 3 / 2) (Real.sqrt 3 / 4 - hc / 2))) 0 =
        (mkE2 (1 / 4 + hc * Real.sqrt 3 / 2) (Real.sqrt 3 / 4 - hc / 2)) 0
    simp only [rot120, mkE2_zero, mkE2_one]; ring_nf; rw [hsq3]; ring
  · change (rot120 (mkE2 (3 / 4 - hc * Real.sqrt 3 / 2) (Real.sqrt 3 / 4 - hc / 2))) 1 =
        (mkE2 (1 / 4 + hc * Real.sqrt 3 / 2) (Real.sqrt 3 / 4 - hc / 2)) 1
    simp only [rot120, mkE2_zero, mkE2_one]; ring_nf; rw [hsq3]; ring

/-- Vertex-wedge viewing angle (below-left of `triA = (0, 0)`): if `p 1 < 0` and
`√3 * p 0 - p 1 < 0`, then `unitEquilateralTriangle - p` lies strictly inside the constant 60° cone
spanned by `(1, 0)` and `(1/2, √3/2)`, giving a missing arc of length `ζ` for any `ζ ∈ (0, π/2)`. -/
private lemma missing_arc_vertex_wedge_A {p : E2} {ζ : ℝ} (hζ0 : 0 < ζ) (hζ2 : ζ < Real.pi / 2)
    (hy : p 1 < 0) (hleft : Real.sqrt 3 * p 0 - p 1 < 0) :
    ∃ α₀ : ℝ, ∀ α ∈ Set.Ioo (α₀ - ζ / 2) (α₀ + ζ / 2),
      proj α p ∉ proj α '' unitEquilateralTriangle := by
  have hsin_pos : 0 < Real.sin ζ := Real.sin_pos_of_pos_of_lt_pi hζ0 (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos ζ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hζ2⟩
  have hsq3_pos : 0 < Real.sqrt 3 := by positivity
  let u₁ : E2 := mkE2 1 0
  let u₂ : E2 := mkE2 (1 / 2) (Real.sqrt 3 / 2)
  have hdet : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = Real.sqrt 3 / 2 := by
    simp only [u₁, u₂, mkE2_zero, mkE2_one]; ring
  have hinner : inner ℝ u₁ u₂ = 1 / 2 := by
    rw [inner_eq]; simp only [u₁, u₂, mkE2_zero, mkE2_one]; ring
  refine missing_arc_of_cone_pair hζ0 (by linarith [Real.pi_pos]) (by rw [hdet]; positivity)
    (by rw [hinner, hdet]; positivity) ?_
  intro q hq
  obtain ⟨hqy, _, hqleft⟩ := (mem_unitEquilateralTriangle_iff q).mp hq
  let c₁ : ℝ := (Real.sqrt 3 * (q 0 - p 0) - (q 1 - p 1)) / Real.sqrt 3
  let c₂ : ℝ := 2 * (q 1 - p 1) / Real.sqrt 3
  have hc1_pos : 0 < c₁ := div_pos (by linarith) hsq3_pos
  have hc2_pos : 0 < c₂ := div_pos (by linarith) hsq3_pos
  refine ⟨c₁, c₂, hc1_pos.le, hc2_pos.le, by linarith, ?_⟩
  ext i; fin_cases i
  · change (q - p) 0 = (c₁ • u₁ + c₂ • u₂) 0
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u₁, u₂, mkE2_zero]
    dsimp only [c₁, c₂]; field_simp [hsq3_pos.ne']; ring
  · change (q - p) 1 = (c₁ • u₁ + c₂ • u₂) 1
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u₁, u₂, mkE2_one]
    dsimp only [c₁, c₂]; field_simp [hsq3_pos.ne']; ring

/-- Bottom-edge strip viewing angle: if `p 1 < 0`, `0 ≤ √3 * p 0 - p 1`,
`√3 * p 0 + p 1 ≤ √3`, and `p` lies strictly outside the bottom edge disk centered at `(1/2, hc)`,
then `p` admits an open missing arc of length `ζ`. -/
private lemma missing_arc_bottom_strip {p : E2} {ζ : ℝ} (hζ0 : 0 < ζ) (hζ3 : ζ < Real.pi / 3)
    (hy : p 1 < 0) (hleft : 0 ≤ Real.sqrt 3 * p 0 - p 1)
    (hright : Real.sqrt 3 * p 0 + p 1 ≤ Real.sqrt 3)
    (hout : 1 / (2 * Real.sin ζ) < dist p (mkE2 (1 / 2) (Real.cos ζ / (2 * Real.sin ζ)))) :
    ∃ α₀ : ℝ, ∀ α ∈ Set.Ioo (α₀ - ζ / 2) (α₀ + ζ / 2),
      proj α p ∉ proj α '' unitEquilateralTriangle := by
  have hsin_pos : 0 < Real.sin ζ := Real.sin_pos_of_pos_of_lt_pi hζ0 (by linarith [Real.pi_pos])
  have hsq3_pos : 0 < Real.sqrt 3 := by positivity
  set hc := Real.cos ζ / (2 * Real.sin ζ)
  set r := 1 / (2 * Real.sin ζ)
  have hdist_sq : r ^ 2 < (p 0 - 1 / 2) ^ 2 + (p 1 - hc) ^ 2 := by
    have h1 : r ^ 2 < dist p (mkE2 (1 / 2) hc) ^ 2 := by nlinarith [show 0 < r by positivity]
    rwa [dist_sq_eq, mkE2_zero, mkE2_one] at h1
  let u₁ : E2 := mkE2 (1 - p 0) (-p 1)
  let u₂ : E2 := mkE2 (-p 0) (-p 1)
  have hdet : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = -p 1 := by
    simp only [u₁, u₂, mkE2_zero, mkE2_one]; ring
  have hinner : inner ℝ u₁ u₂ = (p 0 - 1 / 2) ^ 2 + p 1 ^ 2 - 1 / 4 := by
    rw [inner_eq]; simp only [u₁, u₂, mkE2_zero, mkE2_one]; ring
  have hang : 0 < inner ℝ u₁ u₂ * Real.sin ζ + (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * Real.cos ζ := by
    rw [hinner, hdet]
    have hident : ((p 0 - 1 / 2) ^ 2 + p 1 ^ 2 - 1 / 4) * Real.sin ζ + (-p 1) * Real.cos ζ =
        Real.sin ζ * ((p 0 - 1 / 2) ^ 2 + (p 1 - hc) ^ 2 - r ^ 2) := by
      have hcs := Real.sin_sq_add_cos_sq ζ
      dsimp only [hc, r]; field_simp [hsin_pos.ne']; nlinarith
    rw [hident]; exact mul_pos hsin_pos (by linarith)
  refine missing_arc_of_cone_pair hζ0 (by linarith [Real.pi_pos]) (by rw [hdet]; linarith) hang ?_
  intro q hq
  obtain ⟨hqy, hqright, hqleft⟩ := (mem_unitEquilateralTriangle_iff q).mp hq
  have hden : 0 < -p 1 := by linarith
  -- Express q - p = c1 • (triB - p) + c2 • (triA - p) using barycentric coordinates of q
  let c : ℝ := 2 * q 1 / Real.sqrt 3
  let b : ℝ := (Real.sqrt 3 * q 0 - q 1) / Real.sqrt 3
  let a : ℝ := (Real.sqrt 3 - Real.sqrt 3 * q 0 - q 1) / Real.sqrt 3
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hsq3_pos.le
  have hb0 : 0 ≤ b := div_nonneg hqleft hsq3_pos.le
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hsq3_pos.le
  have habc : a + b + c = 1 := by dsimp only [a, b, c]; field_simp [hsq3_pos.ne']; ring
  let αc : ℝ := (Real.sqrt 3 * p 0 - p 1) / (-2 * p 1)
  let βc : ℝ := (Real.sqrt 3 - Real.sqrt 3 * p 0 - p 1) / (-2 * p 1)
  have hα0 : 0 ≤ αc := div_nonneg hleft (by linarith)
  have hβ0 : 0 ≤ βc := div_nonneg (by linarith) (by linarith)
  let c₁ : ℝ := b + c * αc
  let c₂ : ℝ := a + c * βc
  have hc1_nn : 0 ≤ c₁ := add_nonneg hb0 (mul_nonneg hc0 hα0)
  have hc2_nn : 0 ≤ c₂ := add_nonneg ha0 (mul_nonneg hc0 hβ0)
  have hp1_ne : p 1 ≠ 0 := by linarith
  have hsum_pos : 0 < c₁ + c₂ := by
    have hαβ : αc + βc = 1 + Real.sqrt 3 / (-2 * p 1) := by
      dsimp only [αc, βc]; field_simp [hp1_ne]; ring
    have hsum : c₁ + c₂ = 1 + c * (Real.sqrt 3 / (-2 * p 1)) := by
      dsimp only [c₁, c₂]
      have : b + c * αc + (a + c * βc) = (a + b) + c * (αc + βc) := by ring
      rw [this, hαβ]
      have h2 : a + b + c * (1 + Real.sqrt 3 / (-2 * p 1)) =
          (a + b + c) + c * (Real.sqrt 3 / (-2 * p 1)) := by ring
      rw [h2, habc]
    rw [hsum]
    have : 0 ≤ c * (Real.sqrt 3 / (-2 * p 1)) := mul_nonneg hc0 (div_nonneg hsq3_pos.le
      (by linarith))
    linarith
  refine ⟨c₁, c₂, hc1_nn, hc2_nn, hsum_pos, ?_⟩
  have hC0 : αc * (1 - p 0) + βc * (-p 0) = 1 / 2 - p 0 := by
    dsimp only [αc, βc]; field_simp [hp1_ne]; ring
  have hC1 : αc * (-p 1) + βc * (-p 1) = Real.sqrt 3 / 2 - p 1 := by
    dsimp only [αc, βc]; field_simp [hp1_ne]; ring
  have hq0_eq : q 0 = b + c * (1 / 2) := by dsimp only [b, c]; field_simp [hsq3_pos.ne']; ring
  have hq1_eq : q 1 = c * (Real.sqrt 3 / 2) := by dsimp only [c]; field_simp [hsq3_pos.ne']
  ext i; fin_cases i
  · change q 0 - p 0 = c₁ * (1 - p 0) + c₂ * (-p 0)
    dsimp only [c₁, c₂]
    have hexp : (b + c * αc) * (1 - p 0) + (a + c * βc) * (-p 0) =
        b - (a + b) * p 0 + c * (αc * (1 - p 0) + βc * (-p 0)) := by ring
    rw [hexp, hC0, hq0_eq]
    have h2 : b - (a + b) * p 0 + c * (1 / 2 - p 0) = b + c * (1 / 2) - (a + b + c) * p 0 := by ring
    rw [h2, habc]; ring
  · change q 1 - p 1 = c₁ * (-p 1) + c₂ * (-p 1)
    dsimp only [c₁, c₂]
    have hexp : (b + c * αc) * (-p 1) + (a + c * βc) * (-p 1) =
        (a + b) * (-p 1) + c * (αc * (-p 1) + βc * (-p 1)) := by ring
    rw [hexp, hC1, hq1_eq]
    have h2 : (a + b) * (-p 1) + c * (Real.sqrt 3 / 2 - p 1) =
        c * (Real.sqrt 3 / 2) - (a + b + c) * p 1 := by ring
    rw [h2, habc]; ring

/-- In the bottom edge strip (`p 1 < 0`, `√3 p 0 - p 1 ≥ 0`, `√3 p 0 + p 1 ≤ √3`), the bottom
disk center `c1` is strictly farthest among `{c1, c2, c3}` whenever `hc > √3 / 6`. -/
private lemma triangle_strip_max_disk {p : E2} {ζ : ℝ} (hζ0 : 0 < ζ) (hζ3 : ζ < Real.pi / 3)
    (hy : p 1 < 0) (hleft : 0 ≤ Real.sqrt 3 * p 0 - p 1)
    (hright : Real.sqrt 3 * p 0 + p 1 ≤ Real.sqrt 3) :
    let hc := Real.cos ζ / (2 * Real.sin ζ)
    let c1 := mkE2 (1 / 2) hc
    dist p (rot120 c1) ≤ dist p c1 ∧ dist p (rot120 (rot120 c1)) ≤ dist p c1 := by
  intro hc c1
  have hsin_pos : 0 < Real.sin ζ := Real.sin_pos_of_pos_of_lt_pi hζ0 (by linarith [Real.pi_pos])
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_pos : 0 < Real.sqrt 3 := by positivity
  have hhc_gt : Real.sqrt 3 / 6 < hc := by
    have hcos_gt : Real.cos (Real.pi / 3) < Real.cos ζ :=
      Real.strictAntiOn_cos ⟨hζ0.le, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hζ3
    have hsin_lt : Real.sin ζ < Real.sin (Real.pi / 3) :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hζ3
    rw [Real.cos_pi_div_three] at hcos_gt
    rw [Real.sin_pi_div_three] at hsin_lt
    dsimp only [hc]
    rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.sin ζ)]
    nlinarith [show Real.sqrt 3 * Real.sqrt 3 = 3 by rw [← sq, hsq3]]
  set d := hc - Real.sqrt 3 / 6
  have hd_pos : 0 < d := by dsimp only [d]; linarith
  have hc2 := rot120_c1_coords ζ
  have hc3 := rot120_c2_coords ζ
  constructor
  · have hsq : dist p (rot120 c1) ^ 2 ≤ dist p c1 ^ 2 := by
      rw [dist_sq_eq, dist_sq_eq, hc2]; simp only [c1, mkE2_zero, mkE2_one]
      have hdiff : ((p 0 - 1 / 2) ^ 2 + (p 1 - hc) ^ 2) -
          ((p 0 - (3 / 4 - hc * Real.sqrt 3 / 2)) ^ 2 + (p 1 - (Real.sqrt 3 / 4 - hc / 2)) ^ 2) =
          d * (Real.sqrt 3 - Real.sqrt 3 * p 0 - 3 * p 1) := by
        dsimp only [d]; ring_nf; rw [hsq3]; ring
      have hnonneg : 0 ≤ d * (Real.sqrt 3 - Real.sqrt 3 * p 0 - 3 * p 1) :=
        mul_nonneg hd_pos.le (by linarith)
      linarith
    nlinarith [dist_nonneg (x := p) (y := rot120 c1), dist_nonneg (x := p) (y := c1)]
  · have hsq : dist p (rot120 (rot120 c1)) ^ 2 ≤ dist p c1 ^ 2 := by
      rw [dist_sq_eq, dist_sq_eq, hc3]; simp only [c1, mkE2_zero, mkE2_one]
      have hdiff : ((p 0 - 1 / 2) ^ 2 + (p 1 - hc) ^ 2) -
          ((p 0 - (1 / 4 + hc * Real.sqrt 3 / 2)) ^ 2 + (p 1 - (Real.sqrt 3 / 4 - hc / 2)) ^ 2) =
          d * (Real.sqrt 3 * p 0 - 3 * p 1) := by
        dsimp only [d]; ring_nf; rw [hsq3]; ring
      have hnonneg : 0 ≤ d * (Real.sqrt 3 * p 0 - 3 * p 1) :=
        mul_nonneg hd_pos.le (by linarith)
      linarith
    nlinarith [dist_nonneg (x := p) (y := rot120 (rot120 c1)), dist_nonneg (x := p) (y := c1)]

private lemma tri_mem_all_triangleDisks {p : E2} {ζ : ℝ} (hζ0 : 0 < ζ) (hζ3 : ζ < Real.pi / 3)
    (hp : p ∈ unitEquilateralTriangle) :
    ∀ d ∈ triangleDisks ζ, dist p d.1 ≤ d.2 := by
  have hsin_pos : 0 < Real.sin ζ := Real.sin_pos_of_pos_of_lt_pi hζ0 (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos ζ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩
  have hbot : ∀ q ∈ unitEquilateralTriangle,
      dist q (mkE2 (1 / 2) (Real.cos ζ / (2 * Real.sin ζ))) ≤ 1 / (2 * Real.sin ζ) := fun q hq => by
    obtain ⟨hqy, hqright, hqleft⟩ := (mem_unitEquilateralTriangle_iff q).mp hq
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq3_pos : 0 < Real.sqrt 3 := by positivity
    set hc := Real.cos ζ / (2 * Real.sin ζ)
    set r := 1 / (2 * Real.sin ζ)
    have hrc : r ^ 2 - hc ^ 2 = 1 / 4 := by
      have hcs := Real.sin_sq_add_cos_sq ζ
      dsimp only [r, hc]; field_simp [hsin_pos.ne']; nlinarith
    have hhc_ge : Real.sqrt 3 / 6 < hc := by
      have hcos_gt : Real.cos (Real.pi / 3) < Real.cos ζ :=
        Real.strictAntiOn_cos ⟨hζ0.le, by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hζ3
      have hsin_lt : Real.sin ζ < Real.sin (Real.pi / 3) :=
        Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hζ3
      rw [Real.cos_pi_div_three] at hcos_gt; rw [Real.sin_pi_div_three] at hsin_lt
      dsimp only [hc]; rw [lt_div_iff₀ (by positivity)]
      nlinarith [show Real.sqrt 3 * Real.sqrt 3 = 3 by rw [← sq, hsq3]]
    have hqy_le : q 1 ≤ Real.sqrt 3 / 2 := by nlinarith
    have hq_abs : |q 0 - 1 / 2| ≤ 1 / 2 - q 1 / Real.sqrt 3 := by
      rw [abs_le]
      constructor
      · have : q 1 / Real.sqrt 3 ≤ q 0 := (div_le_iff₀ hsq3_pos).mpr (by linarith)
        linarith
      · have : q 0 + q 1 / Real.sqrt 3 ≤ 1 := by
          have := (div_le_iff₀ hsq3_pos).mpr (by linarith : Real.sqrt 3 * q 0 + q 1
            ≤ 1 * Real.sqrt 3)
          have h1 : (Real.sqrt 3 * q 0 + q 1) / Real.sqrt 3 = q 0 + q 1 / Real.sqrt 3 := by
            field_simp [hsq3_pos.ne']
          linarith
        linarith
    have hq0_sq : (q 0 - 1 / 2) ^ 2 ≤ (1 / 2 - q 1 / Real.sqrt 3) ^ 2 := by
      have hnn : 0 ≤ 1 / 2 - q 1 / Real.sqrt 3 := by
        have : q 1 / Real.sqrt 3 ≤ 1 / 2 := (div_le_iff₀ hsq3_pos).mpr (by linarith)
        linarith
      nlinarith [abs_le.mp hq_abs]
    have hsq : dist q (mkE2 (1 / 2) hc) ^ 2 ≤ r ^ 2 := by
      rw [dist_sq_eq, mkE2_zero, mkE2_one]
      have h1 : (1 / 2 - q 1 / Real.sqrt 3) ^ 2 + (q 1 - hc) ^ 2 - r ^ 2 =
          (4 / 3) * q 1 ^ 2 - (2 * hc + 1 / Real.sqrt 3) * q 1 := by
        have hq1_div : (q 1 / Real.sqrt 3) ^ 2 = q 1 ^ 2 / 3 := by rw [div_pow, hsq3]
        have hexp : (1 / 2 - q 1 / Real.sqrt 3) ^ 2 = 1 / 4 - q 1 / Real.sqrt 3 +
          (q 1 / Real.sqrt 3) ^ 2 := by ring
        have hr2 : r ^ 2 = hc ^ 2 + 1 / 4 := by linarith only [hrc]
        rw [hexp, hq1_div, hr2]; ring
      have h2 : (4 / 3) * q 1 ≤ 2 * hc + 1 / Real.sqrt 3 := by
        have h3 : 1 / Real.sqrt 3 = Real.sqrt 3 / 3 := by
          field_simp [hsq3_pos.ne']; linarith [show Real.sqrt 3 * Real.sqrt 3 = 3 by rw [← sq,
            hsq3]]
        linarith
      have h3 : (4 / 3) * q 1 ^ 2 - (2 * hc + 1 / Real.sqrt 3) * q 1 ≤ 0 := by nlinarith
      linarith
    nlinarith [dist_nonneg (x := q) (y := mkE2 (1 / 2) hc), show 0 < r by positivity]
  intro d hd
  simp only [triangleDisks, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact hbot p hp
  · have h1 := hbot (rot120 (rot120 p)) (rot120_mem_tri (rot120_mem_tri hp))
    rwa [← dist_rot120, rot120_cube] at h1
  · have h1 := hbot (rot120 p) (rot120_mem_tri hp)
    rwa [← dist_rot120, ← dist_rot120, rot120_cube] at h1

/-- Any point `p` strictly outside at least one disk of `triangleDisks ζ` (`0 < ζ < π/3`) admits
an open missing arc of length `ζ` avoiding `unitEquilateralTriangle`. -/
lemma missing_arc_outside_triangleDisks {p : E2} {ζ : ℝ} (hζ0 : 0 < ζ) (hζ3 : ζ < Real.pi / 3)
    (hout : ∃ d ∈ triangleDisks ζ, d.2 < dist p d.1) :
    ∃ α₀ : ℝ, ∀ α ∈ Set.Ioo (α₀ - ζ / 2) (α₀ + ζ / 2),
      proj α p ∉ proj α '' unitEquilateralTriangle := by
  have hnot_in : p ∉ unitEquilateralTriangle := fun hp => by
    obtain ⟨d, hd, hgt⟩ := hout
    linarith [tri_mem_all_triangleDisks hζ0 hζ3 hp d hd]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : Real.sqrt 3 * Real.sqrt 3 = 3 := by rw [← sq, hsq3]
  set hc := Real.cos ζ / (2 * Real.sin ζ)
  set r := 1 / (2 * Real.sin ζ)
  set c1 := mkE2 (1 / 2) hc
  have hout3 : r < dist p c1 ∨ r < dist p (rot120 c1) ∨ r < dist p (rot120 (rot120 c1)) := by
    obtain ⟨d, hd, hgt⟩ := hout
    simp only [triangleDisks, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact Or.inl hgt
    · exact Or.inr (Or.inl hgt)
    · exact Or.inr (Or.inr hgt)
  -- Helper: coordinates of rot120 p relative to the 3 halfplanes
  have hrot_s1 : ∀ q : E2, (rot120 q) 1 = (Real.sqrt 3 * q 0 - q 1) / 2 := fun q => by
    simp only [rot120, mkE2_one]; ring
  have h3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq3]
  have hrot_s2 : ∀ q : E2, Real.sqrt 3 - Real.sqrt 3 * (rot120 q) 0 - (rot120 q) 1 = 2 * q 1 :=
    fun q => by
    simp only [rot120, mkE2_zero, mkE2_one]; ring_nf; simp only [hsq3, h3]; ring
  have hrot_s3 : ∀ q : E2, Real.sqrt 3 * (rot120 q) 0 - (rot120 q) 1 =
      Real.sqrt 3 - Real.sqrt 3 * q 0 - q 1 := fun q => by
    simp only [rot120, mkE2_zero, mkE2_one]; ring_nf; simp only [hsq3, h3]; ring
  -- Case split on the signs of the 3 edge functionals s1 = y, s2 = √3 - √3 x - y, s3 = √3 x - y
  by_cases hs1 : p 1 < 0
  · by_cases hs3 : Real.sqrt 3 * p 0 - p 1 < 0
    · exact missing_arc_vertex_wedge_A hζ0 (by linarith [Real.pi_pos]) hs1 hs3
    · push Not at hs3
      by_cases hs2 : Real.sqrt 3 < Real.sqrt 3 * p 0 + p 1
      · -- Vertex wedge near B: apply rot120² (which maps B → A, s2 → s1, s1 → s3!)
        refine missing_arc_rot120 (missing_arc_rot120
          (missing_arc_vertex_wedge_A hζ0 (by linarith [Real.pi_pos]) ?_ ?_))
        · rw [hrot_s1, hrot_s3]; linarith
        · rw [hrot_s3, hrot_s2]; linarith
      · push Not at hs2
        have hmax := triangle_strip_max_disk hζ0 hζ3 hs1 hs3 hs2
        have hgt1 : r < dist p c1 := by rcases hout3 with h | h | h <;> linarith [hmax.1, hmax.2]
        exact missing_arc_bottom_strip hζ0 hζ3 hs1 hs3 hs2 hgt1
  · push Not at hs1
    by_cases hs3 : Real.sqrt 3 * p 0 - p 1 < 0
    · by_cases hs2 : Real.sqrt 3 < Real.sqrt 3 * p 0 + p 1
      · -- Vertex wedge near C: apply rot120 (maps C → A, s3 → s1, s2 → s3!)
        refine missing_arc_rot120 (missing_arc_vertex_wedge_A hζ0 (by linarith [Real.pi_pos]) ?_ ?_)
        · rw [hrot_s1]; linarith
        · rw [hrot_s3]; linarith
      · push Not at hs2
        -- Left edge strip (s3 < 0, s1 ≥ 0, s2 ≥ 0): apply rot120 (maps CA → AB!)
        have hy' : (rot120 p) 1 < 0 := by rw [hrot_s1]; linarith
        have hleft' : 0 ≤ Real.sqrt 3 * (rot120 p) 0 - (rot120 p) 1 := by rw [hrot_s3]; linarith
        have hright' : Real.sqrt 3 * (rot120 p) 0 + (rot120 p) 1 ≤ Real.sqrt 3 := by
          linarith [hrot_s2 p, hs1]
        have hmax := triangle_strip_max_disk hζ0 hζ3 hy' hleft' hright'
        have hout' : r < dist (rot120 p) c1 ∨ r < dist (rot120 p) (rot120 c1) ∨
            r < dist (rot120 p) (rot120 (rot120 c1)) := by
          rcases hout3 with h | h | h
          · right; left; rwa [dist_rot120]
          · right; right; rwa [dist_rot120]
          · left; have := dist_rot120 p (rot120 (rot120 c1)); rw [rot120_cube] at this; linarith
        have hgt1 : r < dist (rot120 p) c1 := by rcases hout' with h | h | h <;> linarith [hmax.1,
          hmax.2]
        exact missing_arc_rot120 (missing_arc_bottom_strip hζ0 hζ3 hy' hleft' hright' hgt1)
    · push Not at hs3
      have hs2 : Real.sqrt 3 < Real.sqrt 3 * p 0 + p 1 := by
        by_contra hle; push Not at hle
        exact hnot_in ((mem_unitEquilateralTriangle_iff p).mpr ⟨hs1, hle, hs3⟩)
      -- Right edge strip (s2 < 0, s1 ≥ 0, s3 ≥ 0): apply rot120² (maps BC → AB!)
      have hy' : (rot120 (rot120 p)) 1 < 0 := by rw [hrot_s1, hrot_s3]; linarith
      have hleft' : 0 ≤ Real.sqrt 3 * (rot120 (rot120 p)) 0 - (rot120 (rot120 p)) 1 := by
        rw [hrot_s3, hrot_s2]; linarith
      have hright' : Real.sqrt 3 * (rot120 (rot120 p)) 0 + (rot120 (rot120 p)) 1 ≤ Real.sqrt 3 := by
        linarith [hrot_s2 (rot120 p), hrot_s1 p, hs3]
      have hmax := triangle_strip_max_disk hζ0 hζ3 hy' hleft' hright'
      have hout' : r < dist (rot120 (rot120 p)) c1 ∨ r < dist (rot120 (rot120 p)) (rot120 c1) ∨
          r < dist (rot120 (rot120 p)) (rot120 (rot120 c1)) := by
        rcases hout3 with h | h | h
        · right; right; rwa [dist_rot120, dist_rot120]
        · left; have := dist_rot120 (rot120 p) (rot120 (rot120 c1))
          rw [rot120_cube, dist_rot120] at this; linarith
        · right; left; have := dist_rot120 (rot120 p) (rot120 (rot120 (rot120 c1)))
          rw [rot120_cube, rot120_cube] at this
          have h2 := dist_rot120 p (rot120 (rot120 c1))
          rw [rot120_cube] at h2; linarith [dist_rot120 (rot120 p) c1]
      have hgt1 : r < dist (rot120 (rot120 p)) c1 := by
        rcases hout' with h | h | h <;> linarith [hmax.1, hmax.2]
      exact missing_arc_rot120 (missing_arc_rot120 (missing_arc_bottom_strip hζ0 hζ3 hy' hleft'
        hright' hgt1))

/-! ## Diameter upper bound `D ≤ 2 / √3` of the 3-disk intersection -/

/-- **Circumradius bound**: every point inside all 3 disks of `triangleDisks ζ`
(`0 < ζ < π/3`) satisfies `dist p triCentroid ≤ 1 / √3`. -/
lemma dist_centroid_le_inv_sqrt_three {p : E2} {ζ : ℝ} (hζ0 : 0 < ζ) (hζ3 : ζ < Real.pi / 3)
    (hin : ∀ d ∈ triangleDisks ζ, dist p d.1 ≤ d.2) :
    dist p triCentroid ≤ 1 / Real.sqrt 3 := by
  have hsin_pos : 0 < Real.sin ζ := Real.sin_pos_of_pos_of_lt_pi hζ0 (by linarith [Real.pi_pos])
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_pos : 0 < Real.sqrt 3 := by positivity
  set hc := Real.cos ζ / (2 * Real.sin ζ)
  set r := 1 / (2 * Real.sin ζ)
  set d := hc - Real.sqrt 3 / 6
  have hd_pos : 0 < d := by
    have hcos_gt : Real.cos (Real.pi / 3) < Real.cos ζ :=
      Real.strictAntiOn_cos ⟨hζ0.le, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hζ3
    have hsin_lt : Real.sin ζ < Real.sin (Real.pi / 3) :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hζ3
    rw [Real.cos_pi_div_three] at hcos_gt; rw [Real.sin_pi_div_three] at hsin_lt
    dsimp only [d, hc]
    have hlt : Real.sqrt 3 / 6 < Real.cos ζ / (2 * Real.sin ζ) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [show Real.sqrt 3 * Real.sqrt 3 = 3 by rw [← sq, hsq3]]
    linarith
  have hrc : r ^ 2 - d ^ 2 = 1 / 3 + d / Real.sqrt 3 := by
    have hcs := Real.sin_sq_add_cos_sq ζ
    have h1 : r ^ 2 - hc ^ 2 = 1 / 4 := by dsimp only [r, hc]; field_simp [hsin_pos.ne']; nlinarith
    dsimp only [d]
    have h3 : (hc - Real.sqrt 3 / 6) / Real.sqrt 3 = hc / Real.sqrt 3 - 1 / 6 := by
      field_simp [hsq3_pos.ne']
    have h4 : hc * (Real.sqrt 3 / 3) = hc / Real.sqrt 3 := by
      field_simp [hsq3_pos.ne']; rw [hsq3]
    have hhexp : r ^ 2 - (hc - Real.sqrt 3 / 6) ^ 2 =
        (r ^ 2 - hc ^ 2) + hc * (Real.sqrt 3 / 3) - Real.sqrt 3 ^ 2 / 36 := by ring
    rw [hhexp, h1, h4, hsq3, h3]; ring
  set u0 : ℝ := p 0 - 1 / 2
  set u1 : ℝ := p 1 - Real.sqrt 3 / 6
  set ρ : ℝ := dist p triCentroid
  have hρ_nn : 0 ≤ ρ := dist_nonneg
  have hρ_sq : ρ ^ 2 = u0 ^ 2 + u1 ^ 2 := by
    dsimp only [ρ, u0, u1, triCentroid]; rw [dist_sq_eq, mkE2_zero, mkE2_one]
  have hd1 : ρ ^ 2 + 2 * d * (-u1) ≤ 1 / 3 + d / Real.sqrt 3 := by
    have h := hin (mkE2 (1 / 2) hc, r) (by simp [triangleDisks, hc, r])
    have hsq : dist p (mkE2 (1 / 2) hc) ^ 2 ≤ r ^ 2 := by
      nlinarith only [h, dist_nonneg (x := p) (y := mkE2 (1 / 2) hc)]
    rw [dist_sq_eq, mkE2_zero, mkE2_one] at hsq
    have hexp : (p 0 - 1 / 2) ^ 2 + (p 1 - hc) ^ 2 = u0 ^ 2 + (u1 - d) ^ 2 := by
      dsimp only [u0, u1, d]; ring
    rw [hexp] at hsq
    linarith only [hsq, hρ_sq, hrc, show u0 ^ 2 + (u1 - d) ^ 2 = u0 ^ 2 + u1 ^ 2 + 2 * d *
      (-u1) + d ^ 2 by ring]
  have hd2 : ρ ^ 2 + 2 * d * ((Real.sqrt 3 / 2) * u0 + (1 / 2) * u1) ≤ 1 / 3 + d / Real.sqrt 3 := by
    have h := hin (rot120 (mkE2 (1 / 2) hc), r) (by simp [triangleDisks, hc, r])
    have hsq : dist p (rot120 (mkE2 (1 / 2) hc)) ^ 2 ≤ r ^ 2 := by
      nlinarith only [h, dist_nonneg (x := p) (y := rot120 (mkE2 (1 / 2) hc))]
    rw [rot120_c1_coords, dist_sq_eq, mkE2_zero, mkE2_one] at hsq
    have hexp : (p 0 - (3 / 4 - hc * Real.sqrt 3 / 2)) ^ 2 + (p 1 - (Real.sqrt 3 / 4 - hc / 2)) ^
      2 =
        u0 ^ 2 + u1 ^ 2 + 2 * d * ((Real.sqrt 3 / 2) * u0 + (1 / 2) * u1) + d ^ 2 := by
      dsimp only [u0, u1, d]; ring_nf; rw [hsq3]; ring
    rw [hexp] at hsq; linarith only [hsq, hρ_sq, hrc]
  have hd3 : ρ ^ 2 + 2 * d * (-(Real.sqrt 3 / 2) * u0 + (1 / 2) * u1) ≤ 1 / 3 + d / Real.sqrt 3 :=
    by
    have h := hin (rot120 (rot120 (mkE2 (1 / 2) hc)), r) (by simp [triangleDisks, hc, r])
    have hsq : dist p (rot120 (rot120 (mkE2 (1 / 2) hc))) ^ 2 ≤ r ^ 2 := by
      nlinarith only [h, dist_nonneg (x := p) (y := rot120 (rot120 (mkE2 (1 / 2) hc)))]
    rw [rot120_c2_coords, dist_sq_eq, mkE2_zero, mkE2_one] at hsq
    have hexp : (p 0 - (1 / 4 + hc * Real.sqrt 3 / 2)) ^ 2 + (p 1 - (Real.sqrt 3 / 4 - hc / 2)) ^
      2 =
        u0 ^ 2 + u1 ^ 2 + 2 * d * (-(Real.sqrt 3 / 2) * u0 + (1 / 2) * u1) + d ^ 2 := by
      dsimp only [u0, u1, d]; ring_nf; rw [hsq3]; ring
    rw [hexp] at hsq; linarith only [hsq, hρ_sq, hrc]
  -- At least one of {-u1, ±(√3/2)u0 + (1/2)u1} is ≥ ρ/2
  have hmax_proj : ρ / 2 ≤ -u1 ∨ ρ / 2 ≤ (Real.sqrt 3 / 2) * u0 + (1 / 2) * u1 ∨
      ρ / 2 ≤ -(Real.sqrt 3 / 2) * u0 + (1 / 2) * u1 := by
    by_cases h1 : ρ / 2 ≤ -u1
    · exact Or.inl h1
    · push Not at h1
      have hdiff_nn : 0 ≤ ρ - u1 := by nlinarith only [hρ_sq, hρ_nn, sq_nonneg u0]
      have hsum_pos : 0 < ρ + 2 * u1 := by linarith only [h1]
      have h3u0 : (ρ - u1) ^ 2 ≤ 3 * u0 ^ 2 := by
        have hfact : 3 * u0 ^ 2 - (ρ - u1) ^ 2 = 2 * (ρ - u1) * (ρ + 2 * u1) := by
          linarith only [hρ_sq, show (ρ - u1) ^ 2 = ρ ^ 2 - 2 * ρ * u1 + u1 ^ 2 by ring,
            show 2 * (ρ - u1) * (ρ + 2 * u1) = 2 * ρ ^ 2 + 2 * ρ * u1 - 4 * u1 ^ 2 by ring]
        nlinarith only [hfact, hdiff_nn, hsum_pos]
      have hsq_abs : (ρ - u1) ^ 2 ≤ (Real.sqrt 3 * |u0|) ^ 2 := by
        rw [mul_pow, hsq3, sq_abs]; exact h3u0
      have habs : ρ - u1 ≤ Real.sqrt 3 * |u0| := by
        nlinarith only [hsq_abs, hdiff_nn, mul_nonneg hsq3_pos.le (abs_nonneg u0)]
      rcases le_total 0 u0 with hu0 | hu0
      · rw [abs_of_nonneg hu0] at habs; right; left; linarith only [habs]
      · rw [abs_of_nonpos hu0] at habs; right; right; linarith only [habs]
  have hquad : ρ ^ 2 + d * ρ ≤ (1 / Real.sqrt 3) ^ 2 + d * (1 / Real.sqrt 3) := by
    have h13 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, hsq3]
    rw [h13, mul_one_div]
    rcases hmax_proj with h | h | h
    · nlinarith only [hd1, h, hd_pos]
    · nlinarith only [hd2, h, hd_pos]
    · nlinarith only [hd3, h, hd_pos]
  have hfac : (ρ - 1 / Real.sqrt 3) * (ρ + 1 / Real.sqrt 3 + d) ≤ 0 := by
    have hid : (ρ - 1 / Real.sqrt 3) * (ρ + 1 / Real.sqrt 3 + d) =
        (ρ ^ 2 + d * ρ) - ((1 / Real.sqrt 3) ^ 2 + d * (1 / Real.sqrt 3)) := by ring
    linarith only [hquad, hid]
  have hpos_fac : 0 < ρ + 1 / Real.sqrt 3 + d := by positivity
  nlinarith only [hfac, hpos_fac]

lemma dist_le_two_div_sqrt_three {p q : E2} {ζ : ℝ} (hζ0 : 0 < ζ) (hζ3 : ζ < Real.pi / 3)
    (hp : ∀ d ∈ triangleDisks ζ, dist p d.1 ≤ d.2)
    (hq : ∀ d ∈ triangleDisks ζ, dist q d.1 ≤ d.2) :
    dist p q ≤ 2 / Real.sqrt 3 := by
  calc
    dist p q ≤ dist p triCentroid + dist triCentroid q := dist_triangle p triCentroid q
    _ = dist p triCentroid + dist q triCentroid := by rw [dist_comm triCentroid q]
    _ ≤ 1 / Real.sqrt 3 + 1 / Real.sqrt 3 :=
      add_le_add (dist_centroid_le_inv_sqrt_three hζ0 hζ3 hp) (dist_centroid_le_inv_sqrt_three hζ0
        hζ3 hq)
    _ = 2 / Real.sqrt 3 := by ring

/-! ## Rational trigonometric enclosures and Pythagorean tangent duals (`gap ≥ 2715 / 10^5`) -/

private lemma tri_trig_enclosures :
    (1888588 : ℝ) / 10 ^ 7 < Real.sin (19 / 100) ∧
    Real.sin (19 / 100) < (1888590 : ℝ) / 10 ^ 7 ∧
    (9820042 : ℝ) / 10 ^ 7 < Real.cos (19 / 100) ∧
    Real.cos (19 / 100) < (9820043 : ℝ) / 10 ^ 7 ∧
    Real.cos ((19 / 100 : ℝ) / 2) < (9954910 : ℝ) / 10 ^ 7 ∧
    (5646424 : ℝ) / 10 ^ 7 < Real.sin (60 / 100) ∧
    Real.sin (60 / 100) < (5646481 : ℝ) / 10 ^ 7 ∧
    (8253351 : ℝ) / 10 ^ 7 < Real.cos (60 / 100) ∧
    Real.cos (60 / 100) < (8253357 : ℝ) / 10 ^ 7 := by
  have h1 : (1888588 : ℝ) / 10 ^ 7 < Real.sin (19 / 100) := by
    have := sin_ge_poly7 (x := (19 : ℝ) / 100) (by norm_num); norm_num at this; linarith
  have h2 : Real.sin (19 / 100) < (1888590 : ℝ) / 10 ^ 7 := by
    have := sin_le_poly5 (x := (19 : ℝ) / 100) (by norm_num); norm_num at this; linarith
  have h3 : (9820042 : ℝ) / 10 ^ 7 < Real.cos (19 / 100) := by
    have := cos_ge_poly6 (x := (19 : ℝ) / 100); norm_num at this; linarith
  have h4 : Real.cos (19 / 100) < (9820043 : ℝ) / 10 ^ 7 := by
    have := cos_le_poly8 (x := (19 : ℝ) / 100); norm_num at this; linarith
  have h5 : Real.cos ((19 / 100 : ℝ) / 2) < (9954910 : ℝ) / 10 ^ 7 := by
    have := cos_le_poly8 (x := (19 : ℝ) / 200); norm_num at this ⊢; linarith
  have h6 : (5646424 : ℝ) / 10 ^ 7 < Real.sin (60 / 100) := by
    have := sin_ge_poly7 (x := (60 : ℝ) / 100) (by norm_num); norm_num at this; linarith
  have h7 : Real.sin (60 / 100) < (5646481 : ℝ) / 10 ^ 7 := by
    have := sin_le_poly5 (x := (60 : ℝ) / 100) (by norm_num); norm_num at this; linarith
  have h8 : (8253351 : ℝ) / 10 ^ 7 < Real.cos (60 / 100) := by
    have := cos_ge_poly6 (x := (60 : ℝ) / 100); norm_num at this; linarith
  have h9 : Real.cos (60 / 100) < (8253357 : ℝ) / 10 ^ 7 := by
    have := cos_le_poly8 (x := (60 : ℝ) / 100); norm_num at this; linarith
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Zero-sqrt Pythagorean tangent-dual inequality for any Euclidean disk:
if `ux² + uy² = 1` and `dist p c ≤ r`, then `ux * (p 0 - c 0) + uy * (p 1 - c 1) ≤ r`. -/
private lemma disk_linear_le_of_pyth {p c : E2} {r ux uy : ℝ}
    (hr : 0 ≤ r) (hunit : ux ^ 2 + uy ^ 2 = 1) (hdist : dist p c ≤ r) :
    ux * (p 0 - c 0) + uy * (p 1 - c 1) ≤ r := by
  have hdsq : (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 ≤ r ^ 2 := by
    rw [← dist_sq_eq]; nlinarith [dist_nonneg (x := p) (y := c)]
  have hcs : (ux * (p 0 - c 0) + uy * (p 1 - c 1)) ^ 2 ≤ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 := by
    have hid : (ux ^ 2 + uy ^ 2) * ((p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2) -
        (ux * (p 0 - c 0) + uy * (p 1 - c 1)) ^ 2 =
        (ux * (p 1 - c 1) - uy * (p 0 - c 0)) ^ 2 := by ring
    rw [hunit, one_mul] at hid
    linarith [sq_nonneg (ux * (p 1 - c 1) - uy * (p 0 - c 0))]
  nlinarith

/-- Crossing regions `X_1` (tip near `triB = (1, 0)`) and `X_2` (left-edge strip near `triA = (0,
0)`). -/
private def triX1 : Set E2 :=
  {p | (∀ d ∈ triangleDisks (19 / 100), dist p d.1 ≤ d.2) ∧
    (1 - 8 / 100) * Real.sqrt 3 / 2 ≤ (Real.sqrt 3 / 2) * p 0 - (1 / 2) * p 1}

private def triX2 : Set E2 :=
  {p | (∀ d ∈ triangleDisks (19 / 100), dist p d.1 ≤ d.2) ∧
    proj (Real.pi / 3) p ≤ 34 / 100}

private lemma triX1_proj_R_ge {p : E2} (hp : p ∈ triX1) :
    (477013 / 10 ^ 6 : ℝ) ≤ p 0 * Real.sin (60 / 100) - p 1 * Real.cos (60 / 100) := by
  obtain ⟨hsz_lo, hsz_hi, hcz_lo, hcz_hi, _, hsk_lo, hsk_hi, hck_lo, hck_hi⟩ := tri_trig_enclosures
  have hsq3_lo := sqrt_three_gt
  have hsq3_hi := sqrt_three_lt
  set ux : ℝ := 2419 / 2581
  set uy : ℝ := 900 / 2581
  set sz := Real.sin (19 / 100)
  set cz := Real.cos (19 / 100)
  set sk := Real.sin (60 / 100)
  set ck := Real.cos (60 / 100)
  have hsz_pos : 0 < sz := by linarith only [hsz_lo]
  have hD2 : ux * p 0 + uy * p 1 ≤
      ux * (3 / 4) + uy * (Real.sqrt 3 / 4) + (1 - (ux * Real.sqrt 3 / 2 + uy / 2) * cz) /
        (2 * sz) := by
    have hd := hp.1 (rot120 (mkE2 (1 / 2) (cz / (2 * sz))), 1 / (2 * sz))
      (by simp [triangleDisks, sz, cz])
    have hlin := disk_linear_le_of_pyth (ux := ux) (uy := uy) (by positivity)
      (by dsimp only [ux, uy]; norm_num) hd
    rw [rot120_c1_coords] at hlin
    simp only [mkE2_zero, mkE2_one] at hlin
    have heq : ux * (3 / 4 - cz / (2 * sz) * Real.sqrt 3 / 2) +
        uy * (Real.sqrt 3 / 4 - cz / (2 * sz) / 2) + 1 / (2 * sz) =
        ux * (3 / 4) + uy * (Real.sqrt 3 / 4) + (1 - (ux * Real.sqrt 3 / 2 + uy / 2) * cz) /
          (2 * sz) := by
      field_simp [hsz_pos.ne']; ring
    linarith only [hlin, heq]
  have hrD2_ub : ux * (3 / 4) + uy * (Real.sqrt 3 / 4) +
      (1 - (ux * Real.sqrt 3 / 2 + uy / 2) * cz) / (2 * sz) ≤ 937910 / 10 ^ 6 := by
    have hnum_le : 1 - (ux * Real.sqrt 3 / 2 + uy / 2) * cz ≤
        1 - (ux * (17320508 / 10 ^ 7) / 2 + uy / 2) * (9820042 / 10 ^ 7) := by
      dsimp only [ux, uy]; nlinarith [hsq3_lo, hcz_lo]
    have hdiv_le : (1 - (ux * Real.sqrt 3 / 2 + uy / 2) * cz) / (2 * sz) ≤
        (1 - (ux * (17320508 / 10 ^ 7) / 2 + uy / 2) * (9820042 / 10 ^ 7)) / (2 *
          (1888588 / 10 ^ 7)) := by
      have h1 := div_le_div_of_nonneg_right hnum_le (by positivity : (0 : ℝ) ≤ 2 * sz)
      have ha_nn : 0 ≤ 1 - (ux * (17320508 / 10 ^ 7) / 2 + uy / 2) * (9820042 / 10 ^ 7) := by
        dsimp only [ux, uy]; norm_num
      have h2 := div_le_div_of_nonneg_left ha_nn
        (by norm_num : (0 : ℝ) < 2 * (1888588 / 10 ^ 7)) (by linarith only [hsz_lo] : 2 *
          (1888588 / 10 ^ 7) ≤ 2 * sz)
      linarith only [h1, h2]
    dsimp only [ux, uy] at hdiv_le ⊢
    linarith only [hdiv_le, hsq3_hi]
  set det : ℝ := -(Real.sqrt 3 / 2) * uy - (1 / 2) * ux
  have hdet_lt : det < -(7706016 / 10 ^ 7) := by dsimp only [det, ux, uy]; linarith only [hsq3_lo]
  have hdet_gt : -(7706017 / 10 ^ 7) < det := by dsimp only [det, ux, uy]; linarith only [hsq3_hi]
  have hdet_neg : det < 0 := by linarith only [hdet_lt]
  set l1 : ℝ := (-uy * sk - ux * ck) / det
  set l2 : ℝ := ((1 / 2) * sk - (Real.sqrt 3 / 2) * ck) / det
  have hl1_lo : (1259306 / 10 ^ 6 : ℝ) < l1 := by
    dsimp only [l1]; rw [lt_div_iff_of_neg hdet_neg]
    dsimp only [ux, uy]; nlinarith [hdet_gt, hsk_lo, hck_lo]
  have hl2_pos : 0 < l2 := by
    dsimp only [l2]; exact div_pos_of_neg_of_neg (by nlinarith [hsk_hi, hck_lo, hsq3_lo]) hdet_neg
  have hl2_hi : l2 < (561173 / 10 ^ 6 : ℝ) := by
    dsimp only [l2]; rw [div_lt_iff_of_neg hdet_neg]
    nlinarith [hdet_lt, hsk_lo, hck_hi, hsq3_hi]
  have hid : p 0 * sk - p 1 * ck =
      l1 * ((Real.sqrt 3 / 2) * p 0 - (1 / 2) * p 1) - l2 * (ux * p 0 + uy * p 1) := by
    dsimp only [l1, l2]; field_simp [hdet_neg.ne]; dsimp only [det]; ring
  have hterm1 : (1259306 / 10 ^ 6 : ℝ) * ((1 - 8 / 100) * (17320508 / 10 ^ 7) / 2) ≤
      l1 * ((Real.sqrt 3 / 2) * p 0 - (1 / 2) * p 1) := by
    have hge : (1 - 8 / 100) * (17320508 / 10 ^ 7) / 2 ≤ (Real.sqrt 3 / 2) * p 0 -
      (1 / 2) * p 1 := by
      linarith only [hp.2, hsq3_lo]
    exact mul_le_mul hl1_lo.le hge (by norm_num) (by linarith only [hl1_lo])
  have hterm2 : l2 * (ux * p 0 + uy * p 1) ≤ (561173 / 10 ^ 6 : ℝ) * (937910 / 10 ^ 6) := by
    have h1 := mul_le_mul_of_nonneg_left (hD2.trans hrD2_ub) hl2_pos.le
    have h2 := mul_le_mul_of_nonneg_right hl2_hi.le (by norm_num : (0 : ℝ) ≤ 937910 / 10 ^ 6)
    linarith only [h1, h2]
  have hnum : (477013 / 10 ^ 6 : ℝ) ≤
      (1259306 / 10 ^ 6 : ℝ) * ((1 - 8 / 100) * (17320508 / 10 ^ 7) / 2) -
        (561173 / 10 ^ 6 : ℝ) * (937910 / 10 ^ 6) := by norm_num
  linarith only [hid, hterm1, hterm2, hnum]

private lemma triX2_proj_R_le {q : E2} (hq : q ∈ triX2) :
    q 0 * Real.sin (60 / 100) - q 1 * Real.cos (60 / 100) ≤ (449862 / 10 ^ 6 : ℝ) := by
  obtain ⟨hsz_lo, hsz_hi, hcz_lo, hcz_hi, _, hsk_lo, hsk_hi, hck_lo, hck_hi⟩ := tri_trig_enclosures
  have hsq3_lo := sqrt_three_gt
  have hsq3_hi := sqrt_three_lt
  set ux : ℝ := 48 / 577
  set uy : ℝ := -(575 / 577)
  set sz := Real.sin (19 / 100)
  set cz := Real.cos (19 / 100)
  set sk := Real.sin (60 / 100)
  set ck := Real.cos (60 / 100)
  have hsz_pos : 0 < sz := by linarith only [hsz_lo]
  have hD1 : ux * q 0 + uy * q 1 ≤ ux * (1 / 2) + (1 + uy * cz) / (2 * sz) := by
    have hd := hq.1 (mkE2 (1 / 2) (cz / (2 * sz)), 1 / (2 * sz))
      (by simp [triangleDisks, sz, cz])
    have hlin := disk_linear_le_of_pyth (ux := ux) (uy := uy) (by positivity)
      (by dsimp only [ux, uy]; norm_num) hd
    simp only [mkE2_zero, mkE2_one] at hlin
    have heq : ux * (1 / 2) + uy * (cz / (2 * sz)) + 1 / (2 * sz) =
        ux * (1 / 2) + (1 + uy * cz) / (2 * sz) := by field_simp [hsz_pos.ne']; ring
    linarith only [hlin, heq]
  have hrD1_ub : ux * (1 / 2) + (1 + uy * cz) / (2 * sz) ≤ 98250 / 10 ^ 6 := by
    have hnum_le : 1 + uy * cz ≤ 1 + uy * (9820042 / 10 ^ 7) := by dsimp only [uy]; linarith only
      [hcz_lo]
    have hdiv_le : (1 + uy * cz) / (2 * sz) ≤ (1 + uy * (9820042 / 10 ^ 7)) / (2 *
      (1888588 / 10 ^ 7)) := by
      have h1 := div_le_div_of_nonneg_right hnum_le (by positivity : (0 : ℝ) ≤ 2 * sz)
      have ha_nn : 0 ≤ 1 + uy * (9820042 / 10 ^ 7) := by dsimp only [uy]; norm_num
      have h2 := div_le_div_of_nonneg_left ha_nn
        (by norm_num : (0 : ℝ) < 2 * (1888588 / 10 ^ 7)) (by linarith only [hsz_lo] : 2 *
          (1888588 / 10 ^ 7) ≤ 2 * sz)
      linarith only [h1, h2]
    dsimp only [ux, uy] at hdiv_le ⊢
    linarith only [hdiv_le]
  set det : ℝ := (1 / 2) * uy - (Real.sqrt 3 / 2) * ux
  have hdet_lt : det < -(5703106 / 10 ^ 7) := by dsimp only [det, ux, uy]; linarith only [hsq3_lo]
  have hdet_neg : det < 0 := by linarith only [hdet_lt]
  set l1 : ℝ := (uy * sk + ux * ck) / det
  set l2 : ℝ := (-(1 / 2) * ck - (Real.sqrt 3 / 2) * sk) / det
  have hl1_pos : 0 < l1 := by
    dsimp only [l1]; exact div_pos_of_neg_of_neg (by dsimp only [ux, uy]; nlinarith [hsk_lo,
      hck_hi]) hdet_neg
  have hl1_hi : l1 < (866252 / 10 ^ 6 : ℝ) := by
    dsimp only [l1]; rw [div_lt_iff_of_neg hdet_neg]
    dsimp only [ux, uy]; nlinarith [hdet_lt, hsk_hi, hck_lo]
  have hl2_pos : 0 < l2 := by
    dsimp only [l2]; exact div_pos_of_neg_of_neg (by nlinarith [hsk_lo, hck_lo, hsq3_lo]) hdet_neg
  have hl2_hi : l2 < (1581012 / 10 ^ 6 : ℝ) := by
    dsimp only [l2]; rw [div_lt_iff_of_neg hdet_neg]
    nlinarith [hdet_lt, hsk_hi, hck_hi, hsq3_hi]
  have hL_le : (1 / 2) * q 0 + (Real.sqrt 3 / 2) * q 1 ≤ 34 / 100 := by
    have hq2 := hq.2
    simp only [proj, Real.cos_pi_div_three, Real.sin_pi_div_three] at hq2
    linarith only [hq2]
  have hid : q 0 * sk - q 1 * ck =
      l1 * ((1 / 2) * q 0 + (Real.sqrt 3 / 2) * q 1) + l2 * (ux * q 0 + uy * q 1) := by
    dsimp only [l1, l2]; field_simp [hdet_neg.ne]; dsimp only [det]; ring
  have hterm1 : l1 * ((1 / 2) * q 0 + (Real.sqrt 3 / 2) * q 1) ≤ (866252 / 10 ^ 6 : ℝ) *
    (34 / 100) := by
    have h1 := mul_le_mul_of_nonneg_left hL_le hl1_pos.le
    have h2 := mul_le_mul_of_nonneg_right hl1_hi.le (by norm_num : (0 : ℝ) ≤ 34 / 100)
    linarith only [h1, h2]
  have hterm2 : l2 * (ux * q 0 + uy * q 1) ≤ (1581012 / 10 ^ 6 : ℝ) * (98250 / 10 ^ 6) := by
    have h1 := mul_le_mul_of_nonneg_left (hD1.trans hrD1_ub) hl2_pos.le
    have h2 := mul_le_mul_of_nonneg_right hl2_hi.le (by norm_num : (0 : ℝ) ≤ 98250 / 10 ^ 6)
    linarith only [h1, h2]
  have hnum : (866252 / 10 ^ 6 : ℝ) * (34 / 100) + (1581012 / 10 ^ 6 : ℝ) * (98250 / 10 ^ 6) ≤
      449862 / 10 ^ 6 := by norm_num
  linarith only [hid, hterm1, hterm2, hnum]

private lemma triX1_proj_L_ge {p : E2} (hp : p ∈ triX1) :
    (501518 / 10 ^ 6 : ℝ) ≤ p 0 * Real.sin (60 / 100) + p 1 * Real.cos (60 / 100) := by
  obtain ⟨hsz_lo, hsz_hi, hcz_lo, hcz_hi, _, hsk_lo, hsk_hi, hck_lo, hck_hi⟩ := tri_trig_enclosures
  have hsq3_lo := sqrt_three_gt
  have hsq3_hi := sqrt_three_lt
  set ux : ℝ := 651 / 4349
  set uy : ℝ := -(4300 / 4349)
  set sz := Real.sin (19 / 100)
  set cz := Real.cos (19 / 100)
  set sk := Real.sin (60 / 100)
  set ck := Real.cos (60 / 100)
  have hsz_pos : 0 < sz := by linarith only [hsz_lo]
  have hD1 : ux * p 0 + uy * p 1 ≤ ux * (1 / 2) + (1 + uy * cz) / (2 * sz) := by
    have hd := hp.1 (mkE2 (1 / 2) (cz / (2 * sz)), 1 / (2 * sz))
      (by simp [triangleDisks, sz, cz])
    have hlin := disk_linear_le_of_pyth (ux := ux) (uy := uy) (by positivity)
      (by dsimp only [ux, uy]; norm_num) hd
    simp only [mkE2_zero, mkE2_one] at hlin
    have heq : ux * (1 / 2) + uy * (cz / (2 * sz)) + 1 / (2 * sz) =
        ux * (1 / 2) + (1 + uy * cz) / (2 * sz) := by field_simp [hsz_pos.ne']; ring
    linarith only [hlin, heq]
  have hrD1_ub : ux * (1 / 2) + (1 + uy * cz) / (2 * sz) ≤ 151782 / 10 ^ 6 := by
    have hnum_le : 1 + uy * cz ≤ 1 + uy * (9820042 / 10 ^ 7) := by dsimp only [uy]; linarith only
      [hcz_lo]
    have hdiv_le : (1 + uy * cz) / (2 * sz) ≤ (1 + uy * (9820042 / 10 ^ 7)) / (2 *
      (1888588 / 10 ^ 7)) := by
      have h1 := div_le_div_of_nonneg_right hnum_le (by positivity : (0 : ℝ) ≤ 2 * sz)
      have ha_nn : 0 ≤ 1 + uy * (9820042 / 10 ^ 7) := by dsimp only [uy]; norm_num
      have h2 := div_le_div_of_nonneg_left ha_nn
        (by norm_num : (0 : ℝ) < 2 * (1888588 / 10 ^ 7)) (by linarith only [hsz_lo] : 2 *
          (1888588 / 10 ^ 7) ≤ 2 * sz)
      linarith only [h1, h2]
    dsimp only [ux, uy] at hdiv_le ⊢
    linarith only [hdiv_le]
  set det : ℝ := -(Real.sqrt 3 / 2) * uy - (1 / 2) * ux
  have hdet_gt : (7814231 / 10 ^ 7 : ℝ) < det := by dsimp only [det, ux, uy]; linarith only
    [hsq3_lo]
  have hdet_lt : det < (7814232 / 10 ^ 7 : ℝ) := by dsimp only [det, ux, uy]; linarith only
    [hsq3_hi]
  have hdet_pos : 0 < det := by linarith only [hdet_gt]
  set l1 : ℝ := (-uy * sk + ux * ck) / det
  set l2 : ℝ := ((1 / 2) * sk + (Real.sqrt 3 / 2) * ck) / det
  have hl1_lo : (872540 / 10 ^ 6 : ℝ) < l1 := by
    dsimp only [l1]; rw [lt_div_iff₀ hdet_pos]
    dsimp only [ux, uy]; nlinarith [hdet_lt, hsk_lo, hck_lo]
  have hl2_pos : 0 < l2 := by
    dsimp only [l2]; exact div_pos (by nlinarith [hsk_lo, hck_lo, hsq3_lo]) hdet_pos
  have hl2_hi : l2 < (1275990 / 10 ^ 6 : ℝ) := by
    dsimp only [l2]; rw [div_lt_iff₀ hdet_pos]
    nlinarith [hdet_gt, hsk_hi, hck_hi, hsq3_hi]
  have hid : p 0 * sk + p 1 * ck =
      l1 * ((Real.sqrt 3 / 2) * p 0 - (1 / 2) * p 1) - l2 * (ux * p 0 + uy * p 1) := by
    dsimp only [l1, l2]; field_simp [hdet_pos.ne']; dsimp only [det]; ring
  have hterm1 : (872540 / 10 ^ 6 : ℝ) * ((1 - 8 / 100) * (17320508 / 10 ^ 7) / 2) ≤
      l1 * ((Real.sqrt 3 / 2) * p 0 - (1 / 2) * p 1) := by
    have hge : (1 - 8 / 100) * (17320508 / 10 ^ 7) / 2 ≤ (Real.sqrt 3 / 2) * p 0 -
      (1 / 2) * p 1 := by
      linarith only [hp.2, hsq3_lo]
    exact mul_le_mul hl1_lo.le hge (by norm_num) (by linarith only [hl1_lo])
  have hterm2 : l2 * (ux * p 0 + uy * p 1) ≤ (1275990 / 10 ^ 6 : ℝ) * (151782 / 10 ^ 6) := by
    have h1 := mul_le_mul_of_nonneg_left (hD1.trans hrD1_ub) hl2_pos.le
    have h2 := mul_le_mul_of_nonneg_right hl2_hi.le (by norm_num : (0 : ℝ) ≤ 151782 / 10 ^ 6)
    linarith only [h1, h2]
  have hnum : (501518 / 10 ^ 6 : ℝ) ≤
      (872540 / 10 ^ 6 : ℝ) * ((1 - 8 / 100) * (17320508 / 10 ^ 7) / 2) -
        (1275990 / 10 ^ 6 : ℝ) * (151782 / 10 ^ 6) := by norm_num
  linarith only [hid, hterm1, hterm2, hnum]

private lemma triX2_proj_L_le {q : E2} (hq : q ∈ triX2) :
    q 0 * Real.sin (60 / 100) + q 1 * Real.cos (60 / 100) ≤ (390105 / 10 ^ 6 : ℝ) := by
  obtain ⟨hsz_lo, hsz_hi, hcz_lo, hcz_hi, _, hsk_lo, hsk_hi, hck_lo, hck_hi⟩ := tri_trig_enclosures
  have hsq3_lo := sqrt_three_gt
  have hsq3_hi := sqrt_three_lt
  set ux : ℝ := 48 / 577
  set uy : ℝ := -(575 / 577)
  set sz := Real.sin (19 / 100)
  set cz := Real.cos (19 / 100)
  set sk := Real.sin (60 / 100)
  set ck := Real.cos (60 / 100)
  have hsz_pos : 0 < sz := by linarith only [hsz_lo]
  have hD1 : ux * q 0 + uy * q 1 ≤ ux * (1 / 2) + (1 + uy * cz) / (2 * sz) := by
    have hd := hq.1 (mkE2 (1 / 2) (cz / (2 * sz)), 1 / (2 * sz))
      (by simp [triangleDisks, sz, cz])
    have hlin := disk_linear_le_of_pyth (ux := ux) (uy := uy) (by positivity)
      (by dsimp only [ux, uy]; norm_num) hd
    simp only [mkE2_zero, mkE2_one] at hlin
    have heq : ux * (1 / 2) + uy * (cz / (2 * sz)) + 1 / (2 * sz) =
        ux * (1 / 2) + (1 + uy * cz) / (2 * sz) := by field_simp [hsz_pos.ne']; ring
    linarith only [hlin, heq]
  have hrD1_ub : ux * (1 / 2) + (1 + uy * cz) / (2 * sz) ≤ 98250 / 10 ^ 6 := by
    have hnum_le : 1 + uy * cz ≤ 1 + uy * (9820042 / 10 ^ 7) := by dsimp only [uy]; linarith only
      [hcz_lo]
    have hdiv_le : (1 + uy * cz) / (2 * sz) ≤ (1 + uy * (9820042 / 10 ^ 7)) / (2 *
      (1888588 / 10 ^ 7)) := by
      have h1 := div_le_div_of_nonneg_right hnum_le (by positivity : (0 : ℝ) ≤ 2 * sz)
      have ha_nn : 0 ≤ 1 + uy * (9820042 / 10 ^ 7) := by dsimp only [uy]; norm_num
      have h2 := div_le_div_of_nonneg_left ha_nn
        (by norm_num : (0 : ℝ) < 2 * (1888588 / 10 ^ 7)) (by linarith only [hsz_lo] : 2 *
          (1888588 / 10 ^ 7) ≤ 2 * sz)
      linarith only [h1, h2]
    dsimp only [ux, uy] at hdiv_le ⊢
    linarith only [hdiv_le]
  set det : ℝ := (1 / 2) * uy - (Real.sqrt 3 / 2) * ux
  have hdet_lt : det < -(5703106 / 10 ^ 7) := by dsimp only [det, ux, uy]; linarith only [hsq3_lo]
  have hdet_neg : det < 0 := by linarith only [hdet_lt]
  set l1 : ℝ := (uy * sk - ux * ck) / det
  set l2 : ℝ := ((1 / 2) * ck - (Real.sqrt 3 / 2) * sk) / det
  have hl1_pos : 0 < l1 := by
    dsimp only [l1]; exact div_pos_of_neg_of_neg (by dsimp only [ux, uy]; nlinarith [hsk_lo,
      hck_lo]) hdet_neg
  have hl1_hi : l1 < (1108500 / 10 ^ 6 : ℝ) := by
    dsimp only [l1]; rw [div_lt_iff_of_neg hdet_neg]
    dsimp only [ux, uy]; nlinarith [hdet_lt, hsk_hi, hck_hi]
  have hl2_pos : 0 < l2 := by
    dsimp only [l2]; exact div_pos_of_neg_of_neg (by nlinarith [hsk_lo, hck_hi, hsq3_lo]) hdet_neg
  have hl2_hi : l2 < (134500 / 10 ^ 6 : ℝ) := by
    dsimp only [l2]; rw [div_lt_iff_of_neg hdet_neg]
    nlinarith [hdet_lt, hsk_hi, hck_lo, hsq3_hi]
  have hL_le : (1 / 2) * q 0 + (Real.sqrt 3 / 2) * q 1 ≤ 34 / 100 := by
    have hq2 := hq.2
    simp only [proj, Real.cos_pi_div_three, Real.sin_pi_div_three] at hq2
    linarith only [hq2]
  have hid : q 0 * sk + q 1 * ck =
      l1 * ((1 / 2) * q 0 + (Real.sqrt 3 / 2) * q 1) + l2 * (ux * q 0 + uy * q 1) := by
    dsimp only [l1, l2]; field_simp [hdet_neg.ne]; dsimp only [det]; ring
  have hterm1 : l1 * ((1 / 2) * q 0 + (Real.sqrt 3 / 2) * q 1) ≤ (1108500 / 10 ^ 6 : ℝ) *
    (34 / 100) := by
    have h1 := mul_le_mul_of_nonneg_left hL_le hl1_pos.le
    have h2 := mul_le_mul_of_nonneg_right hl1_hi.le (by norm_num : (0 : ℝ) ≤ 34 / 100)
    linarith only [h1, h2]
  have hterm2 : l2 * (ux * q 0 + uy * q 1) ≤ (134500 / 10 ^ 6 : ℝ) * (98250 / 10 ^ 6) := by
    have h1 := mul_le_mul_of_nonneg_left (hD1.trans hrD1_ub) hl2_pos.le
    have h2 := mul_le_mul_of_nonneg_right hl2_hi.le (by norm_num : (0 : ℝ) ≤ 98250 / 10 ^ 6)
    linarith only [h1, h2]
  have hnum : (1108500 / 10 ^ 6 : ℝ) * (34 / 100) + (134500 / 10 ^ 6 : ℝ) * (98250 / 10 ^ 6) ≤
      390105 / 10 ^ 6 := by norm_num
  linarith only [hid, hterm1, hterm2, hnum]

/-- Endpoint crossing separation between `triX1` and `triX2` on `[π/2 - 0.6, π/2 + 0.6]`
with `gap = 2715 / 10 ^ 5`. -/
private lemma tri_crossing_gaps {p q : E2} (hp : p ∈ triX1) (hq : q ∈ triX2) :
    proj (Real.pi / 2 - 60 / 100) q + 2715 / 10 ^ 5 ≤ proj (Real.pi / 2 - 60 / 100) p ∧
    proj (Real.pi / 2 + 60 / 100) p + 2715 / 10 ^ 5 ≤ proj (Real.pi / 2 + 60 / 100) q := by
  have hL : ∀ z : E2, proj (Real.pi / 2 - 60 / 100) z =
      z 0 * Real.sin (60 / 100) + z 1 * Real.cos (60 / 100) := fun z => by
    simp only [proj, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have hR : ∀ z : E2, proj (Real.pi / 2 + 60 / 100) z =
      -(z 0 * Real.sin (60 / 100) - z 1 * Real.cos (60 / 100)) := fun z => by
    simp only [proj, show Real.pi / 2 + (60 : ℝ) / 100 = 60 / 100 + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring
  constructor
  · rw [hL q, hL p]; linarith only [triX1_proj_L_ge hp, triX2_proj_L_le hq]
  · rw [hR p, hR q]; linarith only [triX1_proj_R_ge hp, triX2_proj_R_le hq]

/-- `triX1` and `triX2` are disjoint (immediate from `tri_crossing_gaps`). -/
private lemma triX1_disjoint_triX2 {p : E2} (h1 : p ∈ triX1) (h2 : p ∈ triX2) : False := by
  linarith only [(tri_crossing_gaps h1 h2).1]

/-! ## Derivative-free 1D trigonometric Lagrange bounds (`I1`, `I2a`, `I2b`) -/

private lemma cs_trig_le {A B C θ : ℝ} (hC : 0 ≤ C) (hsq : A ^ 2 + B ^ 2 ≤ C ^ 2) :
    A * Real.cos θ + B * Real.sin θ ≤ C := by
  have hcs : (A * Real.cos θ + B * Real.sin θ) ^ 2 ≤ A ^ 2 + B ^ 2 := by
    have hid : (A ^ 2 + B ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) -
        (A * Real.cos θ + B * Real.sin θ) ^ 2 = (A * Real.sin θ - B * Real.cos θ) ^ 2 := by ring
    rw [Real.cos_sq_add_sin_sq, mul_one] at hid
    linarith [sq_nonneg (A * Real.sin θ - B * Real.cos θ)]
  nlinarith

private lemma angDistModPi_eq_on_Icc {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ Real.pi / 2) :
    angDistModPi x 0 = x := by
  unfold angDistModPi
  rw [sub_zero, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h2⟩),
    Real.arccos_cos h0 (by linarith [Real.pi_pos])]

private lemma angDistModPi_zero_of_Icc_pi {x : ℝ} (h2 : Real.pi / 2 ≤ x) (hpi : x ≤ Real.pi) :
    angDistModPi x 0 = Real.pi - x := by
  unfold angDistModPi
  have hc : Real.cos x ≤ 0 := by
    have h := Real.cos_nonneg_of_mem_Icc (x := Real.pi - x) ⟨by linarith, by linarith⟩
    rw [Real.cos_pi_sub] at h; linarith
  rw [sub_zero, abs_of_nonpos hc, ← Real.cos_pi_sub, Real.arccos_cos (by linarith)
    (by linarith [Real.pi_pos])]

private lemma angDistModPi_shift_eq (a b : ℝ) : angDistModPi a b = angDistModPi (a - b) 0 := by
  unfold angDistModPi; rw [sub_zero]

/-- Lagrange bound `I2a`: `0.2486 * |cos (θ - π/2)| ≤ 18 * penTri θ + 0.2158` for all `θ : ℝ`. -/
private lemma tri_lagrange_I2a (θ : ℝ) :
    (2486 / 10000 : ℝ) * |Real.cos (θ - Real.pi / 2)| ≤ 18 * penTri θ + 2158 / 10000 := by
  -- Reduce to t ∈ [0, π]
  let k : ℤ := ⌊θ / Real.pi⌋
  let t : ℝ := θ - (k : ℝ) * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht0 : 0 ≤ t := by
    have := (le_div_iff₀ hpi).mp (Int.floor_le (θ / Real.pi)); dsimp only [t]; linarith
  have htpi : t ≤ Real.pi := by
    have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one (θ / Real.pi)); dsimp only [t]; linarith
  have hθ : θ = t + (k : ℝ) * Real.pi := by dsimp only [t]; ring
  have hcos_eq : |Real.cos (θ - Real.pi / 2)| = Real.sin t := by
    rw [hθ, show t + (k : ℝ) * Real.pi - Real.pi / 2 = (t - Real.pi / 2) + (k : ℝ) * Real.pi by
      ring,
      Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      Real.cos_sub_pi_div_two, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htpi)]
  have hpen_eq : penTri θ = penTri t := by
    rw [hθ]; unfold penTri phiTri
    rw [angDistModPi_add_int_mul_pi, angDistModPi_add_int_mul_pi, angDistModPi_add_int_mul_pi]
  rw [hcos_eq, hpen_eq]; unfold penTri
  -- Reduce to u ∈ [0, π/2] via symmetry t ↦ π - t
  suffices hhalf : ∀ u : ℝ, 0 ≤ u → u ≤ Real.pi / 2 →
      18 * Real.cos (phiTri u) + (2486 / 10000 : ℝ) * Real.sin u ≤ 18 + 2158 / 10000 by
    rcases le_total t (Real.pi / 2) with hle | hge
    · linarith only [hhalf t ht0 hle]
    · have hu := hhalf (Real.pi - t) (by linarith) (by linarith)
      have hphi_sym : phiTri (Real.pi - t) = phiTri t := by
        unfold phiTri
        have h0 : angDistModPi (Real.pi - t) 0 = angDistModPi t 0 := by
          unfold angDistModPi; simp [Real.cos_pi_sub]
        have h1 : angDistModPi (Real.pi - t) (Real.pi / 3) = angDistModPi t (2 * Real.pi / 3) := by
          unfold angDistModPi
          rw [show Real.pi - t - Real.pi / 3 = -(t - 2 * Real.pi / 3) by ring, Real.cos_neg]
        have h2 : angDistModPi (Real.pi - t) (2 * Real.pi / 3) = angDistModPi t (Real.pi / 3) := by
          unfold angDistModPi
          rw [show Real.pi - t - 2 * Real.pi / 3 = -(t - Real.pi / 3) by ring, Real.cos_neg]
        rw [h0, h1, h2, min_comm (angDistModPi t (2 * Real.pi / 3))]
      rw [hphi_sym, Real.sin_pi_sub] at hu
      linarith only [hu]
  intro u hu0 hu2
  have hsq3_hi := sqrt_three_lt
  have hIcc := cos_phiTri_on_Icc hu0 (by linarith [Real.pi_pos])
  by_cases h1 : u ≤ Real.pi / 6
  · rw [hIcc.2.1 h1]
    exact cs_trig_le (by norm_num) (by norm_num)
  · push Not at h1
    rw [hIcc.2.2.1 h1.le hu2, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hrearr : 18 * (Real.cos u * (1 / 2) + Real.sin u * (Real.sqrt 3 / 2)) + 2486 / 10000 *
      Real.sin u =
        9 * Real.cos u + (9 * Real.sqrt 3 + 2486 / 10000) * Real.sin u := by ring
    rw [hrearr]
    refine cs_trig_le (by norm_num) ?_
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1 : (9 * Real.sqrt 3 + 2486 / 10000 : ℝ) ^ 2 =
        81 * Real.sqrt 3 ^ 2 + 18 * (2486 / 10000) * Real.sqrt 3 + (2486 / 10000) ^ 2 := by ring
    rw [h1, hsq3]; linarith only [hsq3_hi]

private lemma trig_periodic_representative (θ : ℝ) :
    ∃ t ∈ Icc (0 : ℝ) Real.pi,
      (∀ β : ℝ, |Real.cos (θ - β)| = |Real.cos (t - β)|) ∧
      angDistModPi θ 0 = angDistModPi t 0 ∧ penTri θ = penTri t := by
  let k : ℤ := ⌊θ / Real.pi⌋
  let t : ℝ := θ - (k : ℝ) * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht0 : 0 ≤ t := by
    have := (le_div_iff₀ hpi).mp (Int.floor_le (θ / Real.pi)); dsimp only [t]; linarith
  have htpi : t ≤ Real.pi := by
    have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one (θ / Real.pi)); dsimp only [t]; linarith
  have hθ : θ = t + (k : ℝ) * Real.pi := by dsimp only [t]; ring
  have hshift : ∀ β : ℝ, |Real.cos (θ - β)| = |Real.cos (t - β)| := fun β => by
    rw [hθ, show t + (k : ℝ) * Real.pi - β = (t - β) + (k : ℝ) * Real.pi by ring,
      Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hd0 : angDistModPi θ 0 = angDistModPi t 0 := by rw [hθ, angDistModPi_add_int_mul_pi]
  have hpen_eq : penTri θ = penTri t := by
    rw [hθ]; unfold penTri phiTri
    rw [angDistModPi_add_int_mul_pi, angDistModPi_add_int_mul_pi, angDistModPi_add_int_mul_pi]
  exact ⟨t, ⟨ht0, htpi⟩, hshift, hd0, hpen_eq⟩

/-- Lagrange bound `I2b`:
`0.4110 * |cos(θ - π/3)| + 0.2486 * |cos(θ - π/2)| ≤ max 0 (sin(angDistModPi θ 0 - 0.6)) + 18 *
  penTri θ + 0.2158`. -/
private lemma tri_lagrange_I2b (θ : ℝ) :
    (4110 / 10000 : ℝ) * |Real.cos (θ - Real.pi / 3)| +
        (2486 / 10000 : ℝ) * |Real.cos (θ - Real.pi / 2)| ≤
      max 0 (Real.sin (angDistModPi θ 0 - 60 / 100)) + 18 * penTri θ + 2158 / 10000 := by
  obtain ⟨_, _, _, _, _, hsk_lo, hsk_hi, hck_lo, hck_hi⟩ := tri_trig_enclosures
  have hsq3_lo := sqrt_three_gt
  have hsq3_hi := sqrt_three_lt
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpi_lo : (3141592 : ℝ) / 10 ^ 6 < Real.pi := by
    have h := Real.pi_gt_d6
    norm_num at h ⊢
    exact h
  have hpi_hi : Real.pi < (3141593 : ℝ) / 10 ^ 6 := by
    have h := Real.pi_lt_d6
    norm_num at h ⊢
    exact h
  obtain ⟨t, ⟨ht0, htpi⟩, hshift, hd0, hpen_eq⟩ := trig_periodic_representative θ
  rw [hshift (Real.pi / 3), hshift (Real.pi / 2), hd0, hpen_eq]
  rw [Real.cos_sub_pi_div_two, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htpi)]
  unfold penTri
  have hIcc := cos_phiTri_on_Icc ht0 htpi
  have hw0_nn : 0 ≤ max 0 (Real.sin (angDistModPi t 0 - 60 / 100)) := le_max_left _ _
  have hcos_p3 : Real.cos (t - Real.pi / 3) = (1 / 2) * Real.cos t + (Real.sqrt 3 / 2) * Real.sin
    t := by
    rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  set sk := Real.sin (60 / 100)
  set ck := Real.cos (60 / 100)
  -- 6 pieces on [0, π]: [0, π/6], [π/6, 0.6], [0.6, π/2], [π/2, π-0.6], [π-0.6, 5π/6], [5π/6, π]
  by_cases h1 : t ≤ Real.pi / 6
  · have hc_p3_nn : 0 ≤ Real.cos (t - Real.pi / 3) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg hc_p3_nn, hIcc.2.1 h1, hcos_p3]
    have hcs : (18 + 4110 / 20000 : ℝ) * Real.cos t +
        (4110 / 10000 * (Real.sqrt 3 / 2) + 2486 / 10000) * Real.sin t ≤ 18 + 2158 / 10000 := by
      refine cs_trig_le (by norm_num) ?_
      have hexp : (4110 / 10000 * (Real.sqrt 3 / 2) + 2486 / 10000 : ℝ) ^ 2 =
          (4110 / 20000) ^ 2 * Real.sqrt 3 ^ 2 + 2 * (4110 / 20000) * (2486 / 10000) * Real.sqrt 3 +
            (2486 / 10000) ^ 2 := by ring
      rw [hexp, hsq3]; linarith only [hsq3_hi]
    linarith only [hcs, hw0_nn]
  · push Not at h1
    by_cases h2 : t ≤ 60 / 100
    · have hc_p3_nn : 0 ≤ Real.cos (t - Real.pi / 3) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      rw [abs_of_nonneg hc_p3_nn, hIcc.2.2.1 h1.le (by linarith), hcos_p3]
      have hcost_le : Real.cos t ≤ Real.sqrt 3 / 2 := by
        rw [← Real.cos_pi_div_six]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨ht0, htpi⟩ h1.le
      have hsint_le : Real.sin t ≤ sk :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h2
      have hbox : ((18 + 4110 / 10000) / 2 : ℝ) * Real.cos t +
          ((18 + 4110 / 10000) * (Real.sqrt 3 / 2) + 2486 / 10000) * Real.sin t
            ≤ 18 + 2158 / 10000 := by
        have ht1 : ((18 + 4110 / 10000) / 2 : ℝ) * Real.cos t ≤ ((18 + 4110 / 10000) / 2) *
          (17320509 / 10 ^ 7 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith only [hcost_le, hsq3_hi]) (by norm_num)
        have ht2 : ((18 + 4110 / 10000) * (Real.sqrt 3 / 2) + 2486 / 10000) * Real.sin t ≤
            ((18 + 4110 / 10000) * (17320509 / 10 ^ 7 / 2) + 2486 / 10000) * (5646481 / 10 ^ 7) :=
          mul_le_mul (by linarith only [hsq3_hi]) (by linarith only [hsint_le, hsk_hi])
            (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htpi) (by norm_num)
        linarith only [ht1, ht2]
      linarith only [hbox, hw0_nn]
    · push Not at h2
      by_cases h3 : t ≤ Real.pi / 2
      · have hc_p3_nn : 0 ≤ Real.cos (t - Real.pi / 3) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
        have hw_ge : Real.sin (t - 60 / 100) ≤ max 0 (Real.sin (angDistModPi t 0 - 60 / 100)) := by
          rw [angDistModPi_eq_on_Icc ht0 h3]; exact le_max_right _ _
        have hsin_sub : Real.sin (t - 60 / 100) = Real.sin t * ck - Real.cos t * sk :=
          Real.sin_sub t (60 / 100)
        rw [abs_of_nonneg hc_p3_nn, hIcc.2.2.1 h1.le h3, hcos_p3]
        set A : ℝ := (18 + 4110 / 10000) / 2 + sk
        set B : ℝ := (18 + 4110 / 10000) * (Real.sqrt 3 / 2) + 2486 / 10000 - ck
        have hA_le : A ≤ (18 + 4110 / 10000) / 2 + 5646481 / 10 ^ 7 := by dsimp only [A]; linarith
          only [hsk_hi]
        have hA_nn : 0 ≤ A := by dsimp only [A]; linarith only [hsk_lo]
        have hB_le : B ≤ (18 + 4110 / 10000) * (17320509 / 10 ^ 7 / 2) + 2486 / 10000 - 8253351 /
          10 ^ 7 := by
          dsimp only [B]; linarith only [hsq3_hi, hck_lo]
        have hB_nn : 0 ≤ B := by dsimp only [B]; linarith only [hsq3_lo, hck_hi]
        have hcs : A * Real.cos t + B * Real.sin t ≤ 18 + 2158 / 10000 := by
          refine cs_trig_le (by norm_num) ?_
          have hA2 : A ^ 2 ≤ ((18 + 4110 / 10000) / 2 + 5646481 / 10 ^ 7) ^ 2 := by nlinarith only
            [hA_nn, hA_le]
          have hB2 : B ^ 2 ≤ ((18 + 4110 / 10000) * (17320509 / 10 ^ 7 / 2) + 2486 / 10000 -
            8253351 / 10 ^ 7) ^ 2 := by
            nlinarith only [hB_nn, hB_le]
          have hnum : ((18 + 4110 / 10000) / 2 + 5646481 / 10 ^ 7 : ℝ) ^ 2 +
              ((18 + 4110 / 10000) * (17320509 / 10 ^ 7 / 2) + 2486 / 10000 - 8253351 / 10 ^ 7) ^
                2 ≤
              (18 + 2158 / 10000) ^ 2 := by norm_num
          linarith only [hA2, hB2, hnum]
        dsimp only [A, B] at hcs
        linarith only [hcs, hw_ge, hsin_sub]
      · push Not at h3
        by_cases h4 : t ≤ Real.pi - 60 / 100
        · have hc_p3_nn : 0 ≤ Real.cos (t - Real.pi / 3) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
          have hw_ge : Real.sin (Real.pi - t - 60 / 100) ≤ max 0 (Real.sin (angDistModPi t 0 - 60
            / 100)) := by
            rw [angDistModPi_zero_of_Icc_pi h3.le htpi]; exact le_max_right _ _
          have hsin_pi : Real.sin (Real.pi - t - 60 / 100) = Real.sin t * ck + Real.cos t * sk := by
            rw [Real.sin_sub, Real.sin_pi_sub, Real.cos_pi_sub]; ring
          have hc2 : Real.cos (t - 2 * Real.pi / 3) = -(1 / 2) * Real.cos t + (Real.sqrt 3 / 2) *
            Real.sin t := by
            have hc2' : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
              rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
                Real.cos_pi_div_three]
            have hs2' : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
              rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
                Real.sin_pi_div_three]
            rw [Real.cos_sub, hc2', hs2']; ring
          rw [abs_of_nonneg hc_p3_nn, hIcc.2.2.2.1 h3.le (by linarith), hc2, hcos_p3]
          set A : ℝ := (-18 + 4110 / 10000) / 2 - sk
          set B : ℝ := (18 + 4110 / 10000) * (Real.sqrt 3 / 2) + 2486 / 10000 - ck
          have hA_ge : (-18 + 4110 / 10000) / 2 - 5646481 / 10 ^ 7 ≤ A := by
            dsimp only [A]
            linarith only [hsk_hi]
          have hA_np : A ≤ 0 := by dsimp only [A]; linarith only [hsk_lo]
          have hB_le : B ≤ (18 + 4110 / 10000) * (17320509 / 10 ^ 7 / 2) + 2486 / 10000 - 8253351
            / 10 ^ 7 := by
            dsimp only [B]; linarith only [hsq3_hi, hck_lo]
          have hB_nn : 0 ≤ B := by dsimp only [B]; linarith only [hsq3_lo, hck_hi]
          have hcs : A * Real.cos t + B * Real.sin t ≤ 18 + 2158 / 10000 := by
            refine cs_trig_le (by norm_num) ?_
            have hA2 : A ^ 2 ≤ ((-18 + 4110 / 10000) / 2 - 5646481 / 10 ^ 7) ^ 2 :=
              by nlinarith only [hA_np, hA_ge]
            have hB2 : B ^ 2 ≤ ((18 + 4110 / 10000) * (17320509 / 10 ^ 7 / 2) + 2486 / 10000 -
              8253351 / 10 ^ 7) ^ 2 := by
              nlinarith only [hB_nn, hB_le]
            have hnum : ((-18 + 4110 / 10000) / 2 - 5646481 / 10 ^ 7 : ℝ) ^ 2 +
                ((18 + 4110 / 10000) * (17320509 / 10 ^ 7 / 2) + 2486 / 10000 - 8253351 / 10 ^ 7)
                  ^ 2 ≤
                (18 + 2158 / 10000) ^ 2 := by norm_num
            linarith only [hA2, hB2, hnum]
          dsimp only [A, B] at hcs
          linarith only [hcs, hw_ge, hsin_pi]
        · push Not at h4
          by_cases h5 : t ≤ 5 * Real.pi / 6
          · have hc_p3_nn : 0 ≤ Real.cos (t - Real.pi / 3) :=
              Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
            have hc2 : Real.cos (t - 2 * Real.pi / 3) = -(1 / 2) * Real.cos t + (Real.sqrt 3 / 2)
              * Real.sin t := by
              have hc2' : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
                rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
                  Real.cos_pi_div_three]
              have hs2' : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
                rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
                  Real.sin_pi_div_three]
              rw [Real.cos_sub, hc2', hs2']; ring
            rw [abs_of_nonneg hc_p3_nn, hIcc.2.2.2.1 h3.le h5, hc2, hcos_p3]
            have hcost_ge : -(Real.sqrt 3 / 2) ≤ Real.cos t := by
              have hle : Real.cos (5 * Real.pi / 6) ≤ Real.cos t :=
                Real.strictAntiOn_cos.antitoneOn ⟨ht0, htpi⟩ ⟨by linarith, by linarith⟩ h5
              rwa [show (5 : ℝ) * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
                Real.cos_pi_div_six] at hle
            have hsint_le : Real.sin t ≤ sk := by
              have h := Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (show Real.pi - t
                  ≤ 60 / 100 by linarith)
              rwa [Real.sin_pi_sub] at h
            have hbox : ((-18 + 4110 / 10000) / 2 : ℝ) * Real.cos t +
                ((18 + 4110 / 10000) * (Real.sqrt 3 / 2) + 2486 / 10000) * Real.sin t
                  ≤ 18 + 2158 / 10000 := by
              have ht1 : ((-18 + 4110 / 10000) / 2 : ℝ) * Real.cos t ≤
                  ((-18 + 4110 / 10000) / 2) * (-(17320509 / 10 ^ 7 / 2)) := by
                have hge : -(17320509 / 10 ^ 7 / 2 : ℝ) ≤ Real.cos t :=
                  by linarith only [hcost_ge, hsq3_hi]
                nlinarith only [hge]
              have ht2 : ((18 + 4110 / 10000) * (Real.sqrt 3 / 2) + 2486 / 10000) * Real.sin t ≤
                  ((18 + 4110 / 10000) * (17320509 / 10 ^ 7 / 2) + 2486 / 10000) *
                    (5646481 / 10 ^ 7) :=
                mul_le_mul (by linarith only [hsq3_hi]) (by linarith only [hsint_le, hsk_hi])
                  (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htpi) (by norm_num)
              linarith only [ht1, ht2]
            linarith only [hbox, hw0_nn]
          · push Not at h5
            have hc_p3_np : Real.cos (t - Real.pi / 3) ≤ 0 := by
              have h := Real.cos_nonneg_of_mem_Icc (x := Real.pi - (t - Real.pi / 3))
                ⟨by linarith, by linarith⟩
              rw [Real.cos_pi_sub] at h; linarith
            rw [abs_of_nonpos hc_p3_np, hIcc.2.2.2.2 h5.le, hcos_p3]
            set A : ℝ := -(18 + 4110 / 20000)
            set B : ℝ := 2486 / 10000 - 4110 / 10000 * (Real.sqrt 3 / 2)
            have hB_ge : 2486 / 10000 - 4110 / 10000 * (17320509 / 10 ^ 7 / 2) ≤ B := by
              dsimp only [B]; linarith only [hsq3_hi]
            have hB_np : B ≤ 0 := by dsimp only [B]; linarith only [hsq3_lo]
            have hcs : A * Real.cos t + B * Real.sin t ≤ 18 + 2158 / 10000 := by
              refine cs_trig_le (by norm_num) ?_
              have hB2 : B ^ 2 ≤ (2486 / 10000 - 4110 / 10000 * (17320509 / 10 ^ 7 / 2)) ^ 2 := by
                nlinarith only [hB_np, hB_ge]
              dsimp only [A]
              have hnum : (-(18 + 4110 / 20000) : ℝ) ^ 2 +
                  (2486 / 10000 - 4110 / 10000 * (17320509 / 10 ^ 7 / 2)) ^ 2 ≤
                  (18 + 2158 / 10000) ^ 2 := by norm_num
              linarith only [hB2, hnum]
            dsimp only [A, B] at hcs
            linarith only [hcs, hw0_nn]

/-- Helper for `I1`, Piece 1: `[0, π/6]`. -/
private lemma tri_lagrange_I1_piece1 {t : ℝ} (ht0 : 0 ≤ t) (h1 : t ≤ Real.pi / 6) :
    (4580 / 10000 : ℝ) * |Real.cos (t - 5 * Real.pi / 6)| ≤
      max 0 (Real.sin (angDistModPi t 0 - 60 / 100)) +
      max 0 (Real.sin (angDistModPi t (2 * Real.pi / 3) - 60 / 100)) +
      18 * penTri t := by
  obtain ⟨_, _, _, _, _, hsk_lo, hsk_hi, hck_lo, hck_hi⟩ := tri_trig_enclosures
  have hsq3_lo := sqrt_three_gt
  have hsq3_hi := sqrt_three_lt
  have htpi : t ≤ Real.pi := by linarith [Real.pi_pos]
  have hIcc := cos_phiTri_on_Icc ht0 htpi
  have hwA_nn : 0 ≤ max 0 (Real.sin (angDistModPi t 0 - 60 / 100)) := le_max_left _ _
  have hc56 : Real.cos (t - 5 * Real.pi / 6) = -(Real.sqrt 3 / 2) * Real.cos t +
    (1 / 2) * Real.sin t := by
    have hc : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
      rw [show (5 : ℝ) * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_six]
    have hs : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
      rw [show (5 : ℝ) * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_six]
    rw [Real.cos_sub, hc, hs]; ring
  set sk := Real.sin (60 / 100)
  set ck := Real.cos (60 / 100)
  unfold penTri
  have hc56_np : Real.cos (t - 5 * Real.pi / 6) ≤ 0 := by
    have h := Real.cos_nonneg_of_mem_Icc (x := t - 5 * Real.pi / 6 + Real.pi) ⟨by linarith,
      by linarith⟩
    rw [Real.cos_add_pi] at h; linarith
  rw [abs_of_nonpos hc56_np, hc56, hIcc.2.1 h1]
  have hdB : angDistModPi t (2 * Real.pi / 3) = Real.pi / 3 + t := by
    rw [angDistModPi_shift_eq, show t - 2 * Real.pi / 3 = (Real.pi / 3 + t) + (-1 : ℤ) * Real.pi
      by push_cast; ring,
      angDistModPi_add_int_mul_pi, angDistModPi_eq_on_Icc (by linarith [Real.pi_pos]) (by linarith)]
  have hwB_ge : Real.sin (Real.pi / 3 + t - 60 / 100) ≤
      max 0 (Real.sin (angDistModPi t (2 * Real.pi / 3) - 60 / 100)) := by
    rw [hdB]; exact le_max_right _ _
  have hsinB : Real.sin (Real.pi / 3 + t - 60 / 100) =
      ((Real.sqrt 3 / 2) * ck - (1 / 2) * sk) * Real.cos t +
      ((1 / 2) * ck + (Real.sqrt 3 / 2) * sk) * Real.sin t := by
    rw [show Real.pi / 3 + t - 60 / 100 = t + (Real.pi / 3 - 60 / 100) by ring,
      Real.sin_add, Real.sin_sub, Real.cos_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]; ring
  set A : ℝ := 18 + 4580 / 10000 * (Real.sqrt 3 / 2) - ((Real.sqrt 3 / 2) * ck - (1 / 2) * sk)
  set B : ℝ := -(4580 / 20000) - ((1 / 2) * ck + (Real.sqrt 3 / 2) * sk)
  have hA_le : A ≤ 18 + 4580 / 10000 * (17320509 / 10 ^ 7 / 2) -
      ((17320508 / 10 ^ 7 / 2) * (8253351 / 10 ^ 7) - (1 / 2) * (5646481 / 10 ^ 7)) := by
    dsimp only [A]; nlinarith only [hsq3_lo, hsq3_hi, hck_lo, hsk_hi]
  have hA_nn : 0 ≤ A := by dsimp only [A]; nlinarith only [hsq3_lo, hsq3_hi, hck_hi, hsk_lo]
  have hB_ge : -(4580 / 20000) - ((1 / 2) * (8253357 / 10 ^ 7) + (17320509 / 10 ^ 7 / 2) *
    (5646481 / 10 ^ 7)) ≤ B := by
    dsimp only [B]; nlinarith only [hsq3_lo, hsq3_hi, hck_hi, hsk_lo, hsk_hi]
  have hB_np : B ≤ 0 := by dsimp only [B]; nlinarith only [hsq3_lo, hck_lo, hsk_lo]
  have hcs : A * Real.cos t + B * Real.sin t ≤ 18 := by
    refine cs_trig_le (by norm_num) ?_
    have hA2 : A ^ 2 ≤ (18 + 4580 / 10000 * (17320509 / 10 ^ 7 / 2) -
        ((17320508 / 10 ^ 7 / 2) * (8253351 / 10 ^ 7) - (1 / 2) * (5646481 / 10 ^ 7))) ^ 2 := by
      nlinarith only [hA_nn, hA_le]
    have hB2 : B ^ 2 ≤ (-(4580 / 20000) - ((1 / 2) * (8253357 / 10 ^ 7) +
        (17320509 / 10 ^ 7 / 2) * (5646481 / 10 ^ 7))) ^ 2 := by
      nlinarith only [hB_np, hB_ge]
    have hnum : (18 + 4580 / 10000 * (17320509 / 10 ^ 7 / 2) -
        ((17320508 / 10 ^ 7 / 2) * (8253351 / 10 ^ 7) - (1 / 2) * (5646481 / 10 ^ 7)) : ℝ) ^ 2 +
        (-(4580 / 20000) - ((1 / 2) * (8253357 / 10 ^ 7) +
          (17320509 / 10 ^ 7 / 2) * (5646481 / 10 ^ 7))) ^ 2 ≤ 18 ^ 2 := by norm_num
    linarith only [hA2, hB2, hnum]
  dsimp only [A, B] at hcs
  linarith only [hcs, hwA_nn, hwB_ge, hsinB]

/-- Helper for `I1`, Piece 2: `[π/6, π/3]`. -/
private lemma tri_lagrange_I1_piece2 {t : ℝ} (h1 : Real.pi / 6 ≤ t) (ht3 : t ≤ Real.pi / 3) :
    (4580 / 10000 : ℝ) * |Real.cos (t - 5 * Real.pi / 6)| ≤
      max 0 (Real.sin (angDistModPi t 0 - 60 / 100)) +
      max 0 (Real.sin (angDistModPi t (2 * Real.pi / 3) - 60 / 100)) +
      18 * penTri t := by
  obtain ⟨_, _, _, _, _, hsk_lo, hsk_hi, hck_lo, hck_hi⟩ := tri_trig_enclosures
  have hsq3_lo := sqrt_three_gt
  have hsq3_hi := sqrt_three_lt
  have ht0 : 0 ≤ t := by linarith [Real.pi_pos]
  have htpi : t ≤ Real.pi := by linarith [Real.pi_pos]
  have hIcc := cos_phiTri_on_Icc ht0 htpi
  have hwA_nn : 0 ≤ max 0 (Real.sin (angDistModPi t 0 - 60 / 100)) := le_max_left _ _
  have hc56 : Real.cos (t - 5 * Real.pi / 6) = -(Real.sqrt 3 / 2) * Real.cos t +
    (1 / 2) * Real.sin t := by
    have hc : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
      rw [show (5 : ℝ) * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_six]
    have hs : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
      rw [show (5 : ℝ) * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_six]
    rw [Real.cos_sub, hc, hs]; ring
  set sk := Real.sin (60 / 100)
  set ck := Real.cos (60 / 100)
  unfold penTri
  have hc56_np : Real.cos (t - 5 * Real.pi / 6) ≤ 0 := by
    have h := Real.cos_nonneg_of_mem_Icc (x := t - 5 * Real.pi / 6 + Real.pi) ⟨by linarith,
      by linarith⟩
    rw [Real.cos_add_pi] at h; linarith
  rw [abs_of_nonpos hc56_np, hc56, hIcc.2.2.1 h1 (by linarith), Real.cos_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hdB : angDistModPi t (2 * Real.pi / 3) = 2 * Real.pi / 3 - t := by
    rw [angDistModPi_comm, angDistModPi_shift_eq,
      angDistModPi_eq_on_Icc (by linarith) (by linarith)]
  have hwB_ge : Real.sin (2 * Real.pi / 3 - t - 60 / 100) ≤
      max 0 (Real.sin (angDistModPi t (2 * Real.pi / 3) - 60 / 100)) := by
    rw [hdB]; exact le_max_right _ _
  have hsinB : Real.sin (2 * Real.pi / 3 - t - 60 / 100) =
      ((Real.sqrt 3 / 2) * ck + (1 / 2) * sk) * Real.cos t -
      ((Real.sqrt 3 / 2) * sk - (1 / 2) * ck) * Real.sin t := by
    have hc2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    have hs2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    rw [show 2 * Real.pi / 3 - t - 60 / 100 = (2 * Real.pi / 3 - 60 / 100) - t by ring,
      Real.sin_sub, Real.sin_sub, Real.cos_sub, hc2, hs2]; ring
  set A : ℝ := 9 + 4580 / 10000 * (Real.sqrt 3 / 2) - ((Real.sqrt 3 / 2) * ck + (1 / 2) * sk)
  set B : ℝ := 9 * Real.sqrt 3 - 4580 / 20000 + ((Real.sqrt 3 / 2) * sk - (1 / 2) * ck)
  have hA_le : A ≤ 9 + 4580 / 10000 * (17320509 / 10 ^ 7 / 2) -
      ((17320508 / 10 ^ 7 / 2) * (8253351 / 10 ^ 7) + (1 / 2) * (5646424 / 10 ^ 7)) := by
    dsimp only [A]; nlinarith only [hsq3_lo, hsq3_hi, hck_lo, hsk_lo]
  have hA_nn : 0 ≤ A := by dsimp only [A]; nlinarith only [hsq3_lo, hsq3_hi, hck_hi, hsk_hi]
  have hB_le : B ≤ 9 * (17320509 / 10 ^ 7) - 4580 / 20000 +
      ((17320509 / 10 ^ 7 / 2) * (5646481 / 10 ^ 7) - (1 / 2) * (8253351 / 10 ^ 7)) := by
    dsimp only [B]; nlinarith only [hsq3_lo, hsq3_hi, hck_lo, hsk_lo, hsk_hi]
  have hB_nn : 0 ≤ B := by dsimp only [B]; nlinarith only [hsq3_lo, hck_hi, hsk_lo]
  have hcs : A * Real.cos t + B * Real.sin t ≤ 18 := by
    refine cs_trig_le (by norm_num) ?_
    have hA2 : A ^ 2 ≤ (9 + 4580 / 10000 * (17320509 / 10 ^ 7 / 2) -
        ((17320508 / 10 ^ 7 / 2) * (8253351 / 10 ^ 7) + (1 / 2) * (5646424 / 10 ^ 7))) ^ 2 := by
      nlinarith only [hA_nn, hA_le]
    have hB2 : B ^ 2 ≤ (9 * (17320509 / 10 ^ 7) - 4580 / 20000 +
        ((17320509 / 10 ^ 7 / 2) * (5646481 / 10 ^ 7) - (1 / 2) * (8253351 / 10 ^ 7))) ^ 2 := by
      nlinarith only [hB_nn, hB_le]
    have hnum : (9 + 4580 / 10000 * (17320509 / 10 ^ 7 / 2) -
        ((17320508 / 10 ^ 7 / 2) * (8253351 / 10 ^ 7) + (1 / 2) * (5646424 / 10 ^ 7)) : ℝ) ^ 2 +
        (9 * (17320509 / 10 ^ 7) - 4580 / 20000 +
          ((17320509 / 10 ^ 7 / 2) * (5646481 / 10 ^ 7) - (1 / 2) * (8253351 / 10 ^ 7))) ^ 2 ≤
        18 ^ 2 := by norm_num
    linarith only [hA2, hB2, hnum]
  dsimp only [A, B] at hcs
  linarith only [hcs, hwA_nn, hwB_ge, hsinB]

/-- Helper for `I1`, Piece 3: `[5π/6, π]`. -/
private lemma tri_lagrange_I1_piece3 {t : ℝ} (ht56 : 5 * Real.pi / 6 ≤ t) (htpi : t ≤ Real.pi) :
    (4580 / 10000 : ℝ) * |Real.cos (t - 5 * Real.pi / 6)| ≤
      max 0 (Real.sin (angDistModPi t 0 - 60 / 100)) +
      max 0 (Real.sin (angDistModPi t (2 * Real.pi / 3) - 60 / 100)) +
      18 * penTri t := by
  obtain ⟨_, _, _, _, _, hsk_lo, hsk_hi, hck_lo, hck_hi⟩ := tri_trig_enclosures
  have hsq3_lo := sqrt_three_gt
  have hsq3_hi := sqrt_three_lt
  have ht0 : 0 ≤ t := by linarith [Real.pi_pos]
  have hIcc := cos_phiTri_on_Icc ht0 htpi
  have hwA_nn : 0 ≤ max 0 (Real.sin (angDistModPi t 0 - 60 / 100)) := le_max_left _ _
  have hc56 : Real.cos (t - 5 * Real.pi / 6) = -(Real.sqrt 3 / 2) * Real.cos t +
    (1 / 2) * Real.sin t := by
    have hc : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
      rw [show (5 : ℝ) * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_six]
    have hs : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
      rw [show (5 : ℝ) * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_six]
    rw [Real.cos_sub, hc, hs]; ring
  set sk := Real.sin (60 / 100)
  set ck := Real.cos (60 / 100)
  unfold penTri
  have hc56_nn : 0 ≤ Real.cos (t - 5 * Real.pi / 6) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  rw [abs_of_nonneg hc56_nn, hc56, hIcc.2.2.2.2 ht56]
  have hdB : angDistModPi t (2 * Real.pi / 3) = t - 2 * Real.pi / 3 := by
    rw [angDistModPi_shift_eq, angDistModPi_eq_on_Icc (by linarith) (by linarith)]
  have hwB_ge : Real.sin (t - 2 * Real.pi / 3 - 60 / 100) ≤
      max 0 (Real.sin (angDistModPi t (2 * Real.pi / 3) - 60 / 100)) := by
    rw [hdB]; exact le_max_right _ _
  have hsinB : Real.sin (t - 2 * Real.pi / 3 - 60 / 100) =
      -((Real.sqrt 3 / 2) * ck - (1 / 2) * sk) * Real.cos t -
      ((1 / 2) * ck + (Real.sqrt 3 / 2) * sk) * Real.sin t := by
    have hc2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    have hs2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    rw [show t - 2 * Real.pi / 3 - 60 / 100 = t - (2 * Real.pi / 3 + 60 / 100) by ring,
      Real.sin_sub, Real.sin_add, Real.cos_add, hc2, hs2]; ring
  set A : ℝ := -(18 + 4580 / 10000 * (Real.sqrt 3 / 2)) + ((Real.sqrt 3 / 2) * ck - (1 / 2) * sk)
  set B : ℝ := 4580 / 20000 + ((1 / 2) * ck + (Real.sqrt 3 / 2) * sk)
  have hA_ge : -(18 + 4580 / 10000 * (17320509 / 10 ^ 7 / 2)) +
      ((17320508 / 10 ^ 7 / 2) * (8253351 / 10 ^ 7) - (1 / 2) * (5646481 / 10 ^ 7)) ≤ A := by
    dsimp only [A]; nlinarith only [hsq3_lo, hsq3_hi, hck_lo, hsk_hi]
  have hA_np : A ≤ 0 := by dsimp only [A]; nlinarith only [hsq3_lo, hsq3_hi, hck_hi, hsk_lo]
  have hB_le : B ≤ 4580 / 20000 + ((1 / 2) * (8253357 / 10 ^ 7) + (17320509 / 10 ^ 7 / 2) *
    (5646481 / 10 ^ 7)) := by
    dsimp only [B]; nlinarith only [hsq3_lo, hsq3_hi, hck_hi, hsk_lo, hsk_hi]
  have hB_nn : 0 ≤ B := by dsimp only [B]; nlinarith only [hsq3_lo, hck_lo, hsk_lo]
  have hcs : A * Real.cos t + B * Real.sin t ≤ 18 := by
    refine cs_trig_le (by norm_num) ?_
    have hA2 : A ^ 2 ≤ (-(18 + 4580 / 10000 * (17320509 / 10 ^ 7 / 2)) +
        ((17320508 / 10 ^ 7 / 2) * (8253351 / 10 ^ 7) - (1 / 2) * (5646481 / 10 ^ 7))) ^ 2 := by
      nlinarith only [hA_np, hA_ge]
    have hB2 : B ^ 2 ≤ (4580 / 20000 + ((1 / 2) * (8253357 / 10 ^ 7) +
        (17320509 / 10 ^ 7 / 2) * (5646481 / 10 ^ 7))) ^ 2 := by
      nlinarith only [hB_nn, hB_le]
    have hnum : (-(18 + 4580 / 10000 * (17320509 / 10 ^ 7 / 2)) +
        ((17320508 / 10 ^ 7 / 2) * (8253351 / 10 ^ 7) - (1 / 2) * (5646481 / 10 ^ 7)) : ℝ) ^ 2 +
        (4580 / 20000 + ((1 / 2) * (8253357 / 10 ^ 7) +
          (17320509 / 10 ^ 7 / 2) * (5646481 / 10 ^ 7))) ^ 2 ≤ 18 ^ 2 := by norm_num
    linarith only [hA2, hB2, hnum]
  dsimp only [A, B] at hcs
  linarith only [hcs, hwA_nn, hwB_ge, hsinB]

/-- Helper for `I1`: proves `I1` on `[0, π/3] ∪ [5π/6, π]`. The remaining region `[π/3, 5π/6]`
follows by reflection symmetry `θ ↦ 2π/3 - θ`. -/
private lemma tri_lagrange_I1_half {t : ℝ}
    (ht : (0 ≤ t ∧ t ≤ Real.pi / 3) ∨ (5 * Real.pi / 6 ≤ t ∧ t ≤ Real.pi)) :
    (4580 / 10000 : ℝ) * |Real.cos (t - 5 * Real.pi / 6)| ≤
      max 0 (Real.sin (angDistModPi t 0 - 60 / 100)) +
      max 0 (Real.sin (angDistModPi t (2 * Real.pi / 3) - 60 / 100)) +
      18 * penTri t := by
  rcases ht with ⟨ht0, ht3⟩ | ⟨ht56, htpi⟩
  · by_cases h1 : t ≤ Real.pi / 6
    · exact tri_lagrange_I1_piece1 ht0 h1
    · exact tri_lagrange_I1_piece2 (le_of_not_ge h1) ht3
  · exact tri_lagrange_I1_piece3 ht56 htpi

/-- Lagrange bound `I1` for all `θ : ℝ`:
`0.4580 * |cos(θ - 5π/6)| ≤ w_A(θ) + w_B(θ) + 18 * penTri θ`. -/
private lemma tri_lagrange_I1 (θ : ℝ) :
    (4580 / 10000 : ℝ) * |Real.cos (θ - 5 * Real.pi / 6)| ≤
      max 0 (Real.sin (angDistModPi θ 0 - 60 / 100)) +
      max 0 (Real.sin (angDistModPi θ (2 * Real.pi / 3) - 60 / 100)) +
      18 * penTri θ := by
  let k : ℤ := ⌊θ / Real.pi⌋
  let t : ℝ := θ - (k : ℝ) * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht0 : 0 ≤ t := by
    have := (le_div_iff₀ hpi).mp (Int.floor_le (θ / Real.pi)); dsimp only [t]; linarith
  have htpi : t ≤ Real.pi := by
    have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one (θ / Real.pi)); dsimp only [t]; linarith
  have hθ : θ = t + (k : ℝ) * Real.pi := by dsimp only [t]; ring
  have hshift : |Real.cos (θ - 5 * Real.pi / 6)| = |Real.cos (t - 5 * Real.pi / 6)| := by
    rw [hθ, show t + (k : ℝ) * Real.pi - 5 * Real.pi / 6 = (t - 5 * Real.pi / 6) +
      (k : ℝ) * Real.pi by ring,
      Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hd0 : angDistModPi θ 0 = angDistModPi t 0 := by rw [hθ, angDistModPi_add_int_mul_pi]
  have hd2 : angDistModPi θ (2 * Real.pi / 3) = angDistModPi t (2 * Real.pi / 3) := by
    rw [hθ, angDistModPi_add_int_mul_pi]
  have hpen_eq : penTri θ = penTri t := by
    rw [hθ]; unfold penTri phiTri
    rw [angDistModPi_add_int_mul_pi, angDistModPi_add_int_mul_pi, angDistModPi_add_int_mul_pi]
  rw [hshift, hd0, hd2, hpen_eq]
  by_cases h1 : t ≤ Real.pi / 3
  · exact tri_lagrange_I1_half (Or.inl ⟨ht0, h1⟩)
  · by_cases h2 : 5 * Real.pi / 6 ≤ t
    · exact tri_lagrange_I1_half (Or.inr ⟨h2, htpi⟩)
    · push Not at h1 h2
      -- Reflect t ↦ u := 2π/3 - t (or 5π/3 - t into [0, π]), which swaps 0 ↔ 2π/3 and fixes 5π/6
      -- and penTri!
      have hsym : ∀ u : ℝ, (∃ m : ℤ, u = 2 * Real.pi / 3 - t + (m : ℝ) * Real.pi) →
          |Real.cos (u - 5 * Real.pi / 6)| = |Real.cos (t - 5 * Real.pi / 6)| ∧
          angDistModPi u 0 = angDistModPi t (2 * Real.pi / 3) ∧
          angDistModPi u (2 * Real.pi / 3) = angDistModPi t 0 ∧
          penTri u = penTri t := fun u ⟨m, hm⟩ => by
        have hcos56 : |Real.cos (u - 5 * Real.pi / 6)| = |Real.cos (t - 5 * Real.pi / 6)| := by
          rw [hm, show 2 * Real.pi / 3 - t + (m : ℝ) * Real.pi - 5 * Real.pi / 6 =
              -(t - 5 * Real.pi / 6) + ((m - 1 : ℤ) : ℝ) * Real.pi by push_cast; ring,
            Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
            Real.cos_neg]
        have hu0 : angDistModPi u 0 = angDistModPi t (2 * Real.pi / 3) := by
          rw [hm, angDistModPi_add_int_mul_pi]; unfold angDistModPi
          rw [sub_zero, show 2 * Real.pi / 3 - t = -(t - 2 * Real.pi / 3) by ring, Real.cos_neg]
        have hu2 : angDistModPi u (2 * Real.pi / 3) = angDistModPi t 0 := by
          rw [hm, angDistModPi_add_int_mul_pi]; unfold angDistModPi
          rw [show 2 * Real.pi / 3 - t - 2 * Real.pi / 3 = -(t - 0) by ring, Real.cos_neg]
        have hu1 : angDistModPi u (Real.pi / 3) = angDistModPi t (Real.pi / 3) := by
          rw [hm, angDistModPi_add_int_mul_pi]; unfold angDistModPi
          rw [show 2 * Real.pi / 3 - t - Real.pi / 3 = -(t - Real.pi / 3) by ring, Real.cos_neg]
        have hpen : penTri u = penTri t := by
          unfold penTri phiTri; rw [hu0, hu1, hu2]
          rw [min_comm (angDistModPi t (Real.pi / 3)), ← min_assoc,
            min_comm (angDistModPi t (2 * Real.pi / 3)), min_assoc, min_comm (angDistModPi t
              (2 * Real.pi / 3))]
        exact ⟨hcos56, hu0, hu2, hpen⟩
      by_cases h3 : t ≤ 2 * Real.pi / 3
      · obtain ⟨hc56, hu0, hu2, hpen⟩ := hsym (2 * Real.pi / 3 - t) ⟨0, by push_cast; ring⟩
        have h := tri_lagrange_I1_half (t := 2 * Real.pi / 3 - t) (Or.inl ⟨by linarith,
          by linarith⟩)
        rw [hc56, hu0, hu2, hpen] at h; linarith only [h]
      · push Not at h3
        obtain ⟨hc56, hu0, hu2, hpen⟩ := hsym (5 * Real.pi / 3 - t) ⟨1, by push_cast; ring⟩
        have h := tri_lagrange_I1_half (t := 5 * Real.pi / 3 - t) (Or.inr ⟨by linarith,
          by linarith⟩)
        rw [hc56, hu0, hu2, hpen] at h; linarith only [h]

/-! ## Reflection across the altitude through `triB = (1, 0)` (swaps `w_B ↔ w_A`) -/

/-- Reflection across the altitude through `triB = (1, 0)` (normal `dirVec (π/3)`).
Fixes `triB`, swaps `triA ↔ triC`, preserves `unitEquilateralTriangle`, `triangleDisks`,
  and `triX1`,
and swaps `angDistModPi θ 0 ↔ angDistModPi θ (2π/3)`. -/
private noncomputable def reflB (p : E2) : E2 :=
  mkE2 (1 / 2 + (1 / 2) * p 0 - (Real.sqrt 3 / 2) * p 1)
       (Real.sqrt 3 / 2 - (Real.sqrt 3 / 2) * p 0 - (1 / 2) * p 1)

private noncomputable def reflBSeg (s : Seg) : Seg :=
  ⟨reflB s.a, reflB s.b⟩

private lemma reflB_invol (p : E2) : reflB (reflB p) = p := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i
  · change (reflB (reflB p)) 0 = p 0
    simp only [reflB, mkE2_zero, mkE2_one]; ring_nf; rw [hsq3]; ring
  · change (reflB (reflB p)) 1 = p 1
    simp only [reflB, mkE2_zero, mkE2_one]; ring_nf; rw [hsq3]; ring

private lemma dist_reflB (p q : E2) : dist (reflB p) (reflB q) = dist p q := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : dist (reflB p) (reflB q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq]; simp only [reflB, mkE2_zero, mkE2_one]
    ring_nf; rw [hsq3]; ring
  nlinarith [dist_nonneg (x := reflB p) (y := reflB q), dist_nonneg (x := p) (y := q)]

private lemma reflB_mem_tri {p : E2} (hp : p ∈ unitEquilateralTriangle) :
    reflB p ∈ unitEquilateralTriangle := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [mem_unitEquilateralTriangle_iff] at hp ⊢
  simp only [reflB, mkE2_zero, mkE2_one]
  refine ⟨by linarith [hp.2.1], ?_, ?_⟩
  · have : Real.sqrt 3 * (1 / 2 + 1 / 2 * p 0 - Real.sqrt 3 / 2 * p 1) +
        (Real.sqrt 3 / 2 - Real.sqrt 3 / 2 * p 0 - 1 / 2 * p 1) = Real.sqrt 3 - 2 * p 1 := by
      ring_nf; rw [hsq3]; ring
    linarith [hp.1]
  · have : Real.sqrt 3 * (1 / 2 + 1 / 2 * p 0 - Real.sqrt 3 / 2 * p 1) -
        (Real.sqrt 3 / 2 - Real.sqrt 3 / 2 * p 0 - 1 / 2 * p 1) = Real.sqrt 3 * p 0 - p 1 := by
      ring_nf; rw [hsq3]; ring
    linarith [hp.2.2]

private lemma proj_reflB (α : ℝ) (p : E2) :
    proj α (reflB p) = Real.cos (α - Real.pi / 3) - proj (2 * Real.pi / 3 - α) p := by
  have hc2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  simp only [proj, reflB, mkE2_zero, mkE2_one, Real.cos_sub, Real.sin_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three, hc2, hs2]
  ring

private lemma reflB_preserves_triangleDisks (ζ : ℝ) {p : E2}
    (hp : ∀ d ∈ triangleDisks ζ, dist p d.1 ≤ d.2) :
    ∀ d ∈ triangleDisks ζ, dist (reflB p) d.1 ≤ d.2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set hc := Real.cos ζ / (2 * Real.sin ζ)
  set r := 1 / (2 * Real.sin ζ)
  set c1 := mkE2 (1 / 2) hc
  have hrc1 : reflB c1 = rot120 c1 := by
    rw [rot120_c1_coords]; ext i; fin_cases i
    · change (reflB c1) 0 = (mkE2 (3 / 4 - hc * Real.sqrt 3 / 2) (Real.sqrt 3 / 4 - hc / 2)) 0
      simp only [reflB, c1, mkE2_zero, mkE2_one]; ring
    · change (reflB c1) 1 = (mkE2 (3 / 4 - hc * Real.sqrt 3 / 2) (Real.sqrt 3 / 4 - hc / 2)) 1
      simp only [reflB, c1, mkE2_zero, mkE2_one]; ring
  have hrc2 : reflB (rot120 c1) = c1 := by rw [← hrc1, reflB_invol]
  have hrc3 : reflB (rot120 (rot120 c1)) = rot120 (rot120 c1) := by
    rw [rot120_c2_coords]; ext i; fin_cases i
    · change (reflB (mkE2 (1 / 4 + hc * Real.sqrt 3 / 2) (Real.sqrt 3 / 4 - hc / 2))) 0 =
          (mkE2 (1 / 4 + hc * Real.sqrt 3 / 2) (Real.sqrt 3 / 4 - hc / 2)) 0
      simp only [reflB, mkE2_zero, mkE2_one]; ring_nf; rw [hsq3]; ring
    · change (reflB (mkE2 (1 / 4 + hc * Real.sqrt 3 / 2) (Real.sqrt 3 / 4 - hc / 2))) 1 =
          (mkE2 (1 / 4 + hc * Real.sqrt 3 / 2) (Real.sqrt 3 / 4 - hc / 2)) 1
      simp only [reflB, mkE2_zero, mkE2_one]; ring_nf; rw [hsq3]; ring
  intro d hd
  simp only [triangleDisks, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · change dist (reflB p) c1 ≤ r
    rw [← hrc2, dist_reflB]; exact hp (rot120 c1, r) (by simp [triangleDisks, hc, r, c1])
  · change dist (reflB p) (rot120 c1) ≤ r
    rw [← hrc1, dist_reflB]; exact hp (c1, r) (by simp [triangleDisks, hc, r, c1])
  · change dist (reflB p) (rot120 (rot120 c1)) ≤ r
    rw [← hrc3, dist_reflB]; exact hp (rot120 (rot120 c1), r) (by simp [triangleDisks, hc, r, c1])

private lemma reflB_mem_triX1 {p : E2} (hp : p ∈ triX1) : reflB p ∈ triX1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨reflB_preserves_triangleDisks (19 / 100) hp.1, ?_⟩
  simp only [reflB, mkE2_zero, mkE2_one]
  have heq : Real.sqrt 3 / 2 * (1 / 2 + 1 / 2 * p 0 - Real.sqrt 3 / 2 * p 1) -
      1 / 2 * (Real.sqrt 3 / 2 - Real.sqrt 3 / 2 * p 0 - 1 / 2 * p 1) =
      Real.sqrt 3 / 2 * p 0 - 1 / 2 * p 1 := by ring_nf; rw [hsq3]; ring
  linarith [hp.2]

private lemma reflBSeg_len (s : Seg) : (reflBSeg s).len = s.len := by
  unfold Seg.len reflBSeg; exact dist_reflB s.a s.b

private lemma reflBSeg_projLen (s : Seg) (α : ℝ) : (reflBSeg s).projLen α = s.projLen
  (2 * Real.pi / 3 - α) := by
  unfold Seg.projLen reflBSeg
  rw [proj_reflB, proj_reflB]
  rw [show (Real.cos (α - Real.pi / 3) - proj (2 * Real.pi / 3 - α) s.b) -
      (Real.cos (α - Real.pi / 3) - proj (2 * Real.pi / 3 - α) s.a) =
      -(proj (2 * Real.pi / 3 - α) s.b - proj (2 * Real.pi / 3 - α) s.a) by ring, abs_neg]

private lemma reflBSeg_toSet (s : Seg) : (reflBSeg s).toSet = reflB '' s.toSet := by
  have haff : ∀ a b : ℝ, a + b = 1 → ∀ p q : E2, reflB (a • p + b • q) = a • reflB p + b • reflB q
    :=
    fun a b hab p q => by
      have ha : a = 1 - b := by linarith
      ext i; fin_cases i
      · change 1 / 2 + 1 / 2 * (a * p 0 + b * q 0) - Real.sqrt 3 / 2 * (a * p 1 + b * q 1) =
            a * (1 / 2 + 1 / 2 * p 0 - Real.sqrt 3 / 2 * p 1) +
            b * (1 / 2 + 1 / 2 * q 0 - Real.sqrt 3 / 2 * q 1)
        rw [ha]; ring
      · change Real.sqrt 3 / 2 - Real.sqrt 3 / 2 * (a * p 0 + b * q 0) - 1 / 2 *
        (a * p 1 + b * q 1) =
            a * (Real.sqrt 3 / 2 - Real.sqrt 3 / 2 * p 0 - 1 / 2 * p 1) +
            b * (Real.sqrt 3 / 2 - Real.sqrt 3 / 2 * q 0 - 1 / 2 * q 1)
        rw [ha]; ring
  ext x
  simp only [Seg.toSet, reflBSeg, segment_eq_image', Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(1 - t) • s.a + t • s.b, ⟨t, ht, by rw [smul_sub, sub_smul, one_smul]; abel⟩, ?_⟩
    rw [haff (1 - t) t (by ring), smul_sub, sub_smul, one_smul]; abel
  · rintro ⟨y, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    have hy : s.a + t • (s.b - s.a) = (1 - t) • s.a + t • s.b := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [hy, haff (1 - t) t (by ring), smul_sub, sub_smul, one_smul]; abel

private lemma reflBSeg_angDist_zero (s : Seg) :
    s.len * max 0 (Real.sin (angDistModPi (reflBSeg s).angle 0 - 60 / 100)) =
      s.len * max 0 (Real.sin (angDistModPi s.angle (2 * Real.pi / 3) - 60 / 100)) := by
  by_cases h0 : s.len = 0
  · simp [h0]
  · have hpos : 0 < s.len := lt_of_le_of_ne s.len_nonneg (Ne.symm h0)
    have hcos : Real.cos (angDistModPi (reflBSeg s).angle 0) =
        Real.cos (angDistModPi s.angle (2 * Real.pi / 3)) := by
      rw [cos_angDistModPi, cos_angDistModPi, sub_zero]
      have h1 := reflBSeg_projLen s 0
      rw [Seg.projLen_eq, Seg.projLen_eq, reflBSeg_len, sub_zero, zero_sub] at h1
      have h2 : |Real.cos (2 * Real.pi / 3 - s.angle)| = |Real.cos (s.angle - 2 * Real.pi / 3)| :=
        by
        rw [← Real.cos_neg (2 * Real.pi / 3 - s.angle), neg_sub]
      rw [h2, Real.cos_neg] at h1
      exact mul_left_cancel₀ hpos.ne' h1
    have hang : angDistModPi (reflBSeg s).angle 0 = angDistModPi s.angle (2 * Real.pi / 3) :=
      Real.injOn_cos ⟨angDistModPi_nonneg _ _, (angDistModPi_le_pi_div_two _ _).trans
        (by linarith [Real.pi_pos])⟩
        ⟨angDistModPi_nonneg _ _, (angDistModPi_le_pi_div_two _ _).trans
          (by linarith [Real.pi_pos])⟩ hcos
    rw [hang]

private lemma unionProj_map_reflBSeg (F : List Seg) (α : ℝ) :
    unionProj (F.map reflBSeg) α =
      (fun t => Real.cos (α - Real.pi / 3) - t) '' unionProj F (2 * Real.pi / 3 - α) := by
  have hseg : ∀ s : Seg, (reflBSeg s).projInterval α =
      (fun t => Real.cos (α - Real.pi / 3) - t) '' s.projInterval (2 * Real.pi / 3 - α) :=
        fun s => by
    rw [← Seg.proj_image_toSet, ← Seg.proj_image_toSet, reflBSeg_toSet, Set.image_image,
      Set.image_image]
    congr 1; ext p; exact proj_reflB α p
  induction F with
  | nil => simp [unionProj]
  | cons s tl ih =>
    rw [List.map_cons, unionProj_cons, unionProj_cons, Set.image_union, hseg, ih]

private lemma almostOpaque_map_reflBSeg {F : List Seg} {η : ℝ}
    (hop : AlmostOpaque unitEquilateralTriangle F η) :
    AlmostOpaque unitEquilateralTriangle (F.map reflBSeg) η := by
  intro α
  let c := Real.cos (α - Real.pi / 3)
  let f : ℝ → ℝ := fun t => c - t
  have htri_eq : proj α '' unitEquilateralTriangle =
      f '' (proj (2 * Real.pi / 3 - α) '' unitEquilateralTriangle) := by
    ext y
    simp only [Set.mem_image, f]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨proj (2 * Real.pi / 3 - α) (reflB p), ⟨reflB p, reflB_mem_tri hp, rfl⟩, ?_⟩
      have h := proj_reflB α (reflB p); rw [reflB_invol] at h; dsimp only [c]; linarith
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨reflB p, reflB_mem_tri hp, proj_reflB α p⟩
  have hdiff : proj α '' unitEquilateralTriangle \ unionProj (F.map reflBSeg) α =
      f '' (proj (2 * Real.pi / 3 - α) '' unitEquilateralTriangle \ unionProj F (2 * Real.pi / 3 -
        α)) := by
    rw [htri_eq, unionProj_map_reflBSeg]
    have hinj : Function.Injective f := fun x y h => by dsimp only [f] at h; linarith
    exact (Set.image_sdiff hinj _ _).symm
  rw [hdiff]
  have hvol_f : ∀ S : Set ℝ, MeasureTheory.volume (f '' S) = MeasureTheory.volume S := fun S => by
    have heq : f '' S = (fun t => (-c) + t) ⁻¹' ((fun t => (-1 : ℝ) * t) ⁻¹' S) := by
      ext y; simp only [Set.mem_image, Set.mem_preimage, f]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have h : (-1 : ℝ) * (-c + (c - x)) = x := by ring
        rw [h]; exact hx
      · intro h
        exact ⟨(-1 : ℝ) * (-c + y), h, by ring⟩
    rw [heq, measure_preimage_add, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  rw [hvol_f]
  exact hop (2 * Real.pi / 3 - α)

private lemma totalLen_map_reflBSeg (F : List Seg) : totalLen (F.map reflBSeg) = totalLen F := by
  induction F with
  | nil => simp [totalLen]
  | cons s tl ih =>
    simp only [List.map_cons, totalLen, List.sum_cons, reflBSeg_len] at ih ⊢
    linarith

private noncomputable def reflBAngle (θ : ℝ) : ℝ :=
  Complex.arg (⟨Real.cos (-θ - Real.pi / 3), Real.sin (-θ - Real.pi / 3)⟩ : ℂ)

private lemma reflBSeg_angle_eq {s : Seg} (hlen : 0 < s.len) :
    (reflBSeg s).angle = reflBAngle s.angle := by
  unfold Seg.angle reflBSeg reflBAngle
  have hdx := s.diff_zero_eq_len_mul_cos
  have hdy := s.diff_one_eq_len_mul_sin
  have h0 : (reflB s.b) 0 - (reflB s.a) 0 = s.len * Real.cos (-s.angle - Real.pi / 3) := by
    simp only [reflB, mkE2_zero]
    rw [show (1 / 2 + 1 / 2 * s.b 0 - Real.sqrt 3 / 2 * s.b 1) -
        (1 / 2 + 1 / 2 * s.a 0 - Real.sqrt 3 / 2 * s.a 1) =
        1 / 2 * (s.b 0 - s.a 0) - Real.sqrt 3 / 2 * (s.b 1 - s.a 1) by ring, hdx, hdy,
      Real.cos_sub, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have h1 : (reflB s.b) 1 - (reflB s.a) 1 = s.len * Real.sin (-s.angle - Real.pi / 3) := by
    simp only [reflB, mkE2_one]
    rw [show (Real.sqrt 3 / 2 - Real.sqrt 3 / 2 * s.b 0 - 1 / 2 * s.b 1) -
        (Real.sqrt 3 / 2 - Real.sqrt 3 / 2 * s.a 0 - 1 / 2 * s.a 1) =
        -(Real.sqrt 3 / 2) * (s.b 0 - s.a 0) - 1 / 2 * (s.b 1 - s.a 1) by ring, hdx, hdy,
      Real.sin_sub, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  rw [h0, h1]
  have hz : (⟨s.len * Real.cos (-s.angle - Real.pi / 3), s.len * Real.sin (-s.angle - Real.pi /
    3)⟩ : ℂ) =
      (⟨Real.cos (-s.angle - Real.pi / 3), Real.sin (-s.angle - Real.pi / 3)⟩ : ℂ) *
        (s.len : ℂ) := by
    apply Complex.ext <;> simp [mul_comm]
  rw [hz, Complex.arg_mul_real hlen]; rfl

private lemma sumWeight_map_reflBSeg (F : List Seg) (w : ℝ → ℝ) :
    sumWeight w (F.map reflBSeg) = sumWeight (fun θ => w (reflBAngle θ)) F := by
  induction F with
  | nil => simp [sumWeight]
  | cons s tl ih =>
    simp only [List.map_cons, sumWeight_cons, reflBSeg_len, ih]
    rcases s.len_nonneg.eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [reflBSeg_angle_eq hpos]

private lemma reflBSeg_pt (s : Seg) (u : ℝ) : (reflBSeg s).pt u = reflB (s.pt u) := by
  ext i; fin_cases i
  · change ((reflBSeg s).pt u) 0 = (reflB (s.pt u)) 0
    simp only [Seg.pt, reflBSeg, reflB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkE2_zero]
    ring
  · change ((reflBSeg s).pt u) 1 = (reflB (s.pt u)) 1
    simp only [Seg.pt, reflBSeg, reflB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkE2_one]
    ring

private lemma reflB_preserves_outside_triangleDisks (ζ : ℝ) {p : E2}
    (hp : ∃ d ∈ triangleDisks ζ, d.2 < dist p d.1) :
    ∃ d ∈ triangleDisks ζ, d.2 < dist (reflB p) d.1 := by
  by_contra hall; push Not at hall
  obtain ⟨d, hd, hgt⟩ := hp
  have hin := reflB_preserves_triangleDisks ζ hall d hd
  rw [reflB_invol] at hin
  linarith

/-! ## Core crossing engine for the `w_A` branch and final contradiction -/

/-- One-pair interval waste combiner for a partition `F_in = F_1 ∪ F_2 ∪ F_rem`. -/
private lemma tri_one_pair_waste {I : Set ℝ} (hI : I ⊆ Set.Icc (0 : ℝ) Real.pi)
    {F_in F_A F_B F_rem : List Seg} {S : ℝ} (_hS : 0 ≤ S)
    (hcov : ∀ α, unionProj F_in α ⊆ unionProj F_A α ∪ unionProj F_B α ∪ unionProj F_rem α)
    (hw : ∀ w : ℝ → ℝ, sumWeight w F_A + sumWeight w F_B + sumWeight w F_rem = sumWeight w F_in)
    (hcross : (∫⁻ α in I, MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) +
        ENNReal.ofReal S ≤
      (F_A.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum +
      (F_B.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum) :
    (∫⁻ α in I, MeasureTheory.volume (unionProj F_in α)) + ENNReal.ofReal S ≤
      (F_in.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum := by
  have hmeas_AB : Measurable fun α => MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α) := by
    have heq : (fun α => MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) =
        fun α => MeasureTheory.volume (unionProj (F_A ++ F_B) α) := by ext α; rw [unionProj_append]
    rw [heq]; exact measurable_volume_unionProj (F_A ++ F_B)
  have hpt : ∀ α, MeasureTheory.volume (unionProj F_in α) ≤
      MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α) +
      MeasureTheory.volume (unionProj F_rem α) := fun α =>
    (measure_mono (hcov α)).trans (measure_union_le _ _)
  have hint_le : ∫⁻ α in I, MeasureTheory.volume (unionProj F_in α) ≤
      (∫⁻ α in I, MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) +
      (∫⁻ α in I, MeasureTheory.volume (unionProj F_rem α)) :=
    (lintegral_mono hpt).trans (by rw [lintegral_add_left hmeas_AB])
  have hsum_lint : ∀ L : List Seg,
      (L.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum =
        ENNReal.ofReal (sumWeight (fun θ => (∫⁻ α in I, ENNReal.ofReal |Real.cos (α - θ)|).toReal)
          L) := fun L => by
    induction L with
    | nil => simp [sumWeight]
    | cons s tl ih =>
      simp only [List.map_cons, List.sum_cons, sumWeight_cons, ih]
      have hseg : ∫⁻ α in I, ENNReal.ofReal (s.projLen α) =
          ENNReal.ofReal (s.len * (∫⁻ α in I, ENNReal.ofReal |Real.cos (α - s.angle)|).toReal) := by
        have hpt' : ∀ α, ENNReal.ofReal (s.projLen α) =
            ENNReal.ofReal s.len * ENNReal.ofReal |Real.cos (α - s.angle)| := fun α => by
          rw [s.projLen_eq, ENNReal.ofReal_mul s.len_nonneg]
        simp_rw [hpt']
        have hm' : Measurable (fun α : ℝ => ENNReal.ofReal |Real.cos (α - s.angle)|) :=
          ENNReal.measurable_ofReal.comp
            (continuous_abs.comp (Real.continuous_cos.comp (continuous_id.sub
              continuous_const))).measurable
        rw [lintegral_const_mul _ hm']
        have hfin : (∫⁻ α in I, ENNReal.ofReal |Real.cos (α - s.angle)|) ≠ ⊤ := by
          have hle : (∫⁻ α in I, ENNReal.ofReal |Real.cos (α - s.angle)|) ≤
              ∫⁻ α in Set.Icc (0 : ℝ) Real.pi, ENNReal.ofReal |Real.cos (α - s.angle)| :=
            lintegral_mono_set hI
          rw [lintegral_abs_cos_sub] at hle
          exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
        rw [ENNReal.ofReal_mul s.len_nonneg, ENNReal.ofReal_toReal hfin]
      rw [hseg]
      set g : ℝ → ℝ := fun θ => (∫⁻ α in I, ENNReal.ofReal |Real.cos (α - θ)|).toReal
      have hnn1 : 0 ≤ s.len * g s.angle := mul_nonneg s.len_nonneg ENNReal.toReal_nonneg
      have hnn2 : 0 ≤ sumWeight g tl := sumWeight_nonneg tl (fun _ => ENNReal.toReal_nonneg)
      rw [← ENNReal.ofReal_add hnn1 hnn2]
  have hbudget :
      ((F_A.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum +
       (F_B.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum) +
      (F_rem.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum =
      (F_in.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum := by
    simp_rw [hsum_lint]
    set g : ℝ → ℝ := fun θ => (∫⁻ α in I, ENNReal.ofReal |Real.cos (α - θ)|).toReal
    have hnnA : 0 ≤ sumWeight g F_A := sumWeight_nonneg F_A (fun _ => ENNReal.toReal_nonneg)
    have hnnB : 0 ≤ sumWeight g F_B := sumWeight_nonneg F_B (fun _ => ENNReal.toReal_nonneg)
    have hnnR : 0 ≤ sumWeight g F_rem := sumWeight_nonneg F_rem (fun _ => ENNReal.toReal_nonneg)
    rw [← ENNReal.ofReal_add hnnA hnnB, ← ENNReal.ofReal_add (add_nonneg hnnA hnnB) hnnR, hw g]
  rw [← hbudget]
  calc
    (∫⁻ α in I, MeasureTheory.volume (unionProj F_in α)) + ENNReal.ofReal S
        ≤ ((∫⁻ α in I, MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) +
            (∫⁻ α in I, MeasureTheory.volume (unionProj F_rem α))) + ENNReal.ofReal S :=
          add_le_add hint_le le_rfl
    _ = ((∫⁻ α in I, MeasureTheory.volume (unionProj F_A α ∪ unionProj F_B α)) + ENNReal.ofReal S) +
        (∫⁻ α in I, MeasureTheory.volume (unionProj F_rem α)) := by ac_rfl
    _ ≤ _ := add_le_add hcross (lintegral_unionProj_le I F_rem)

private lemma volume_unionProj_le (L : List Seg) (α : ℝ) :
    MeasureTheory.volume (unionProj L α) ≤ ENNReal.ofReal (L.map fun s => s.projLen α).sum := by
  induction L with
  | nil => simp [unionProj]
  | cons s tl ih =>
    have htl_nn : 0 ≤ (tl.map fun t => t.projLen α).sum := List.sum_nonneg fun x hx => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact t.projLen_nonneg α
    rw [unionProj_cons]
    calc
      MeasureTheory.volume (s.projInterval α ∪ unionProj tl α)
          ≤ MeasureTheory.volume (s.projInterval α) + MeasureTheory.volume (unionProj tl α) :=
        measure_union_le _ _
      _ ≤ ENNReal.ofReal (s.projLen α) + ENNReal.ofReal (tl.map fun t => t.projLen α).sum := by
        rw [Seg.volume_projInterval]; gcongr
      _ = ENNReal.ofReal ((s :: tl).map fun t => t.projLen α).sum := by
        rw [← ENNReal.ofReal_add (s.projLen_nonneg α) htl_nn]; simp

private lemma mem_unionProj_iff {F : List Seg} {α x : ℝ} :
    x ∈ unionProj F α ↔ ∃ s ∈ F, ∃ p ∈ s.toSet, proj α p = x := by
  simp only [unionProj, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, hs, hx⟩
    rw [← Seg.proj_image_toSet] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨s, hs, p, hp, rfl⟩
  · rintro ⟨s, hs, p, hp, rfl⟩
    exact ⟨s, hs, by rw [← Seg.proj_image_toSet]; exact ⟨p, hp, rfl⟩⟩

/-- Projection coverage lower bound for a sub-interval `[a, b] ⊆ proj α '' K` disjoint from
`F_other`, losing at most `η + totalLen F_out`. -/
private lemma subinterval_proj_lower_bound {K : Set E2} {F F_target F_other F_out : List Seg}
    {α a b η : ℝ} (hop : AlmostOpaque K F η) (hη : 0 ≤ η) (_hab : a ≤ b)
    (hsub : Set.Ico a b ⊆ proj α '' K)
    (hcov : unionProj F α ⊆ unionProj F_target α ∪ unionProj F_other α ∪ unionProj F_out α)
    (hdisj : Disjoint (Set.Ico a b) (unionProj F_other α)) :
    b - a - η - totalLen F_out ≤ (F_target.map fun s => s.projLen α).sum := by
  have hinc : Set.Ico a b ⊆
      (proj α '' K \ unionProj F α) ∪ unionProj F_target α ∪ unionProj F_out α := fun x hx => by
    by_cases hF : x ∈ unionProj F α
    · rcases hcov hF with (ht | ho) | hout
      · exact Or.inl (Or.inr ht)
      · exact False.elim (Set.disjoint_left.mp hdisj hx ho)
      · exact Or.inr hout
    · exact Or.inl (Or.inl ⟨hsub hx, hF⟩)
  have hvol : ENNReal.ofReal (b - a) ≤
      ENNReal.ofReal η + ENNReal.ofReal (F_target.map fun s => s.projLen α).sum +
        ENNReal.ofReal (totalLen F_out) := by
    calc
      ENNReal.ofReal (b - a) = MeasureTheory.volume (Set.Ico a b) := by rw [Real.volume_Ico]
      _ ≤ MeasureTheory.volume ((proj α '' K \ unionProj F α) ∪ unionProj F_target α ∪ unionProj
        F_out α) :=
        measure_mono hinc
      _ ≤ MeasureTheory.volume (proj α '' K \ unionProj F α) +
            MeasureTheory.volume (unionProj F_target α) +
            MeasureTheory.volume (unionProj F_out α) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal (F_target.map fun s => s.projLen α).sum +
            ENNReal.ofReal (totalLen F_out) := by
        have hout_le : MeasureTheory.volume (unionProj F_out α) ≤ ENNReal.ofReal
          (totalLen F_out) := by
          have h1 := volume_unionProj_le F_out α
          have h2 : (F_out.map fun s => s.projLen α).sum ≤ totalLen F_out := by
            rw [sumWeight_projLen, ← sumWeight_one F_out]
            exact sumWeight_mono F_out fun θ => Real.abs_cos_le_one _
          exact h1.trans (ENNReal.ofReal_le_ofReal h2)
        exact add_le_add (add_le_add (hop α) (volume_unionProj_le F_target α)) hout_le
  have ht_nn : 0 ≤ (F_target.map fun s => s.projLen α).sum := List.sum_nonneg fun x hx => by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact s.projLen_nonneg α
  have ho_nn : 0 ≤ totalLen F_out := totalLen_nonneg F_out
  rw [← ENNReal.ofReal_add hη ht_nn, ← ENNReal.ofReal_add (add_nonneg hη ht_nn) ho_nn] at hvol
  have hle := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg hη ht_nn) ho_nn)).mp hvol
  linarith only [hle]

/-- Exact numerical verification of the final linear + negative-discriminant quadratic bound in
`Bout` for `δ = 166 / 10 ^ 6` and `η = 1 / 10 ^ 9`. -/
private lemma tri_final_bout_contradiction {Bout δ_F : ℝ}
    (hBout_nn : 0 ≤ Bout) (hδ_lt : δ_F < 166 / 10 ^ 6)
    (hcroft0 : (4509 / 10 ^ 6 : ℝ) * Bout - (3141593 / 10 ^ 6) / 2 * (1 / 10 ^ 9) ≤ δ_F)
    (hcroft_cross :
      let W1 := ((4580 / 10000 : ℝ) * ((8 / 100) * (17320508 / 10 ^ 7) / 2 - 1 / 10 ^ 9 - Bout) -
          18 * (166 / 10 ^ 6 + 3 / 2 * (1 / 10 ^ 9))) / 2
      let W2 := (4110 / 10000 : ℝ) * (34 / 100 - 1 / 10 ^ 9 - Bout) +
          (2486 / 10000) * ((17320508 / 10 ^ 7) / 2 - 1 / 10 ^ 9) -
          (2158 / 10000) * (3 / 2 + 166 / 10 ^ 6) -
          18 * (166 / 10 ^ 6 + 3 / 2 * (1 / 10 ^ 9))
      0 ≤ W1 → 0 ≤ W2 →
      (4509 / 10 ^ 6 : ℝ) * Bout +
          min W1 (2715 / 10 ^ 5) * min W2 (2715 / 10 ^ 5) / (4 / (17320508 / 10 ^ 7)) -
          (3141593 / 10 ^ 6) / 2 * (1 / 10 ^ 9) ≤ δ_F) : False := by
  by_cases hbig : (37 / 1000 : ℝ) ≤ Bout
  · have h1 : (4509 / 10 ^ 6 : ℝ) * (37 / 1000) ≤ (4509 / 10 ^ 6) * Bout :=
      mul_le_mul_of_nonneg_left hbig (by norm_num)
    have hnum : (166 / 10 ^ 6 : ℝ) < (4509 / 10 ^ 6) * (37 / 1000) - (3141593 / 10 ^ 6) / 2 *
      (1 / 10 ^ 9) := by
      norm_num
    linarith only [hcroft0, h1, hnum, hδ_lt]
  · push Not at hbig
    set W1 : ℝ := ((4580 / 10000 : ℝ) * ((8 / 100) * (17320508 / 10 ^ 7) / 2 - 1 / 10 ^ 9 - Bout) -
        18 * (166 / 10 ^ 6 + 3 / 2 * (1 / 10 ^ 9))) / 2
    set W2 : ℝ := (4110 / 10000 : ℝ) * (34 / 100 - 1 / 10 ^ 9 - Bout) +
        (2486 / 10000) * ((17320508 / 10 ^ 7) / 2 - 1 / 10 ^ 9) -
        (2158 / 10000) * (3 / 2 + 166 / 10 ^ 6) -
        18 * (166 / 10 ^ 6 + 3 / 2 * (1 / 10 ^ 9))
    have hW1_nn : 0 ≤ W1 := by dsimp only [W1]; linarith only [hbig]
    have hW2_nn : 0 ≤ W2 := by dsimp only [W2]; linarith only [hbig]
    have hW1_le : W1 ≤ 2715 / 10 ^ 5 := by dsimp only [W1]; linarith only [hBout_nn]
    have hcr := hcroft_cross hW1_nn hW2_nn
    rw [min_eq_left hW1_le] at hcr
    by_cases hW2_big : (2715 / 10 ^ 5 : ℝ) ≤ W2
    · rw [min_eq_right hW2_big] at hcr
      have hlin : (4509 / 10 ^ 6 : ℝ) * Bout + W1 * (2715 / 10 ^ 5) / (4 / (17320508 / 10 ^ 7)) -
          (3141593 / 10 ^ 6) / 2 * (1 / 10 ^ 9) > 166 / 10 ^ 6 := by
        dsimp only [W1]; linarith only [hBout_nn]
      linarith only [hcr, hlin, hδ_lt]
    · push Not at hW2_big
      rw [min_eq_left hW2_big.le] at hcr
      set W1_0 : ℝ := ((4580 / 10000 : ℝ) * ((8 / 100) * (17320508 / 10 ^ 7) / 2 - 1 / 10 ^ 9) -
          18 * (166 / 10 ^ 6 + 3 / 2 * (1 / 10 ^ 9))) / 2
      set W2_0 : ℝ := (4110 / 10000 : ℝ) * (34 / 100 - 1 / 10 ^ 9) +
          (2486 / 10000) * ((17320508 / 10 ^ 7) / 2 - 1 / 10 ^ 9) -
          (2158 / 10000) * (3 / 2 + 166 / 10 ^ 6) -
          18 * (166 / 10 ^ 6 + 3 / 2 * (1 / 10 ^ 9))
      set Aq : ℝ := ((4580 / 20000) * (4110 / 10000)) / (4 / (17320508 / 10 ^ 7))
      set Bq : ℝ := (4509 / 10 ^ 6) - ((4580 / 20000) * W2_0 + (4110 / 10000) * W1_0) / (4 /
        (17320508 / 10 ^ 7))
      set Cq : ℝ := W1_0 * W2_0 / (4 / (17320508 / 10 ^ 7)) - (3141593 / 10 ^ 6) / 2 *
        (1 / 10 ^ 9) - 166 / 10 ^ 6
      have heq : (4509 / 10 ^ 6 : ℝ) * Bout + W1 * W2 / (4 / (17320508 / 10 ^ 7)) -
          (3141593 / 10 ^ 6) / 2 * (1 / 10 ^ 9) - 166 / 10 ^ 6 =
          Aq * (Bout + Bq / (2 * Aq)) ^ 2 + (4 * Aq * Cq - Bq ^ 2) / (4 * Aq) := by
        have hAq_ne : Aq ≠ 0 := by dsimp only [Aq]; norm_num
        dsimp only [W1, W2, W1_0, W2_0, Aq, Bq, Cq]
        field_simp [hAq_ne]; ring
      have hAq_pos : 0 < Aq := by dsimp only [Aq]; norm_num
      have hdisc_pos : 0 < (4 * Aq * Cq - Bq ^ 2) / (4 * Aq) := by
        dsimp only [Aq, Bq, Cq, W1_0, W2_0]; norm_num
      have hsq_nn : 0 ≤ Aq * (Bout + Bq / (2 * Aq)) ^ 2 := mul_nonneg hAq_pos.le (sq_nonneg _)
      linarith only [hcr, heq, hdisc_pos, hsq_nn, hδ_lt]

/-- Core `w_A`-branch contradiction: given `F` decomposed into `(F_in, F_out)` against
`triangleDisks (19/100)` and `F_in` split into `(F_1, F_in_rem)` with `F_1 ⊆ triX1` whose `w_A`
crossing weight is at least `W1_lb`, derive `False`. -/
private lemma tri_crossing_defect_comparison {a b A B : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ A) (hb : b ≤ B) :
    (min a (2715 / 10 ^ 5) * min b (2715 / 10 ^ 5)) / (4 / (17320508 / 10 ^ 7)) ≤
      (min B (2715 / 10 ^ 5) * min A (2715 / 10 ^ 5) / (2 / Real.sqrt 3)) / 2 := by
  have hD := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) < 17320508 / 10 ^ 7) sqrt_three_gt.le
  have ha' := min_le_min_right (2715 / 10 ^ 5) ha
  have hb' := min_le_min_right (2715 / 10 ^ 5) hb
  have ha'' : 0 ≤ min a (2715 / 10 ^ 5) := le_min ha0 (by norm_num)
  have hb'' : 0 ≤ min b (2715 / 10 ^ 5) := le_min hb0 (by norm_num)
  have hprod : min a (2715 / 10 ^ 5) * min b (2715 / 10 ^ 5) ≤
      min B (2715 / 10 ^ 5) * min A (2715 / 10 ^ 5) := by
    rw [mul_comm (min B _)]
    exact mul_le_mul ha' hb' hb'' (ha''.trans ha')
  have hdiv := div_le_div_of_nonneg_left (mul_nonneg ha'' hb'')
    (by positivity : (0 : ℝ) < 2 / Real.sqrt 3) hD
  have hbound := div_le_div_of_nonneg_right hprod (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt 3)
  have hrewrite (x : ℝ) :
      x / (4 / (17320508 / 10 ^ 7)) = (x / (2 / (17320508 / 10 ^ 7))) / 2 := by ring
  rw [hrewrite]
  exact div_le_div_of_nonneg_right (hdiv.trans hbound) (by norm_num)

private lemma tri_wA_branch_contradiction {F F_in F_out F_1 F_in_rem : List Seg}
    (hop : AlmostOpaque unitEquilateralTriangle F (1 / 10 ^ 9))
    (hF_lt : totalLen F < 3 / 2 + 166 / 10 ^ 6)
    (hcov_D : ∀ α, unionProj F α ⊆ unionProj F_in α ∪ unionProj F_out α)
    (hw_D : ∀ w : ℝ → ℝ, sumWeight w F_in + sumWeight w F_out = sumWeight w F)
    (hFin_rem_D : ∀ s ∈ F_in_rem, ∀ p ∈ s.toSet, ∀ d ∈ triangleDisks (19 / 100), dist p d.1 ≤ d.2)
    (hFout_D : ∀ s ∈ F_out, ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∃ d ∈ triangleDisks (19 / 100), d.2 < dist
      (s.pt u) d.1)
    (hcov_1 : ∀ α, unionProj F_in α = unionProj F_1 α ∪ unionProj F_in_rem α)
    (hw_1 : ∀ w : ℝ → ℝ, sumWeight w F_1 + sumWeight w F_in_rem = sumWeight w F_in)
    (hF1_X1 : ∀ s ∈ F_1, s.toSet ⊆ triX1)
    (hW1_ge :
      ((4580 / 10000 : ℝ) * ((8 / 100) * (17320508 / 10 ^ 7) / 2 - 1 / 10 ^ 9 - totalLen F_out) -
          18 * (166 / 10 ^ 6 + 3 / 2 * (1 / 10 ^ 9))) / 2 ≤
        (F_1.map fun s => s.len * max 0 (Real.sin (angDistModPi s.angle 0 - 60 / 100))).sum) :
    False := by
  obtain ⟨_, _, _, _, hcz2_hi, _, _, _, _⟩ := tri_trig_enclosures
  have hpi_lo : (3141592 : ℝ) / 10 ^ 6 < Real.pi := by
    have h := Real.pi_gt_d6
    norm_num at h ⊢
    exact h
  have hpi_hi : Real.pi < (3141593 : ℝ) / 10 ^ 6 := by
    have h := Real.pi_lt_d6
    norm_num at h ⊢
    exact h
  have hsq3_lo := sqrt_three_gt
  have hlen_add : totalLen F_in + totalLen F_out = totalLen F := by
    simpa [sumWeight_one] using hw_D (fun _ => 1)
  have hBout_nn : 0 ≤ totalLen F_out := totalLen_nonneg F_out
  -- Exterior viewing-angle waste on F_out
  have hout_int : ∫⁻ α in Set.Icc (0 : ℝ) Real.pi,
      MeasureTheory.volume (unionProj F_out α ∩ proj α '' unitEquilateralTriangle) ≤
      ENNReal.ofReal (2 * Real.cos ((19 / 100 : ℝ) / 2) * totalLen F_out) := by
    refine lintegral_unionProj_inter_compact_le isCompact_unitEquilateralTriangle
      (by norm_num) (by linarith) F_out fun s hs u hu =>
      missing_arc_outside_triangleDisks (by norm_num) (by linarith) (hFout_D s hs u hu)
  have hout_rat : ∫⁻ α in Set.Icc (0 : ℝ) Real.pi,
      MeasureTheory.volume (unionProj F_out α ∩ proj α '' unitEquilateralTriangle) ≤
      ENNReal.ofReal (2 * (9954910 / 10 ^ 7 : ℝ) * totalLen F_out) :=
    hout_int.trans (ENNReal.ofReal_le_ofReal (by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcz2_hi.le (by norm_num :
        (0 : ℝ) ≤ 2)) hBout_nn
      linarith only [this]))
  -- Baseline Crofton bound (empty interval list)
  have hcroft0_raw := crofton_disjoint_intervals_waste (K := unitEquilateralTriangle) (F := F)
    (F_in := F_in) (F_out := F_out) (η := 1 / 10 ^ 9) (P_K := 3) (c_out := 9954910 / 10 ^ 7)
    hop (by norm_num) (by norm_num) hcov_D hlen_add (by rw
      [lintegral_volume_proj_unitEquilateralTriangle])
    hout_rat [] (fun _ h => by cases h) (fun _ h => by cases h) List.Pairwise.nil
    (fun _ h => by cases h) (fun _ h => by cases h)
  simp only [List.map_nil, List.sum_nil, add_zero] at hcroft0_raw
  have hpi_eta : Real.pi / 2 * (1 / 10 ^ 9 : ℝ) ≤ (3141593 / 10 ^ 6) / 2 * (1 / 10 ^ 9) :=
    mul_le_mul_of_nonneg_right (by linarith only [hpi_hi]) (by norm_num)
  have hk_out : (1 - 9954910 / 10 ^ 7 : ℝ) = 4509 / 10 ^ 6 := by norm_num
  have hcroft0 : (4509 / 10 ^ 6 : ℝ) * totalLen F_out - (3141593 / 10 ^ 6) / 2 * (1 / 10 ^ 9) ≤
      totalLen F - 3 / 2 := by
    rw [hk_out] at hcroft0_raw; linarith only [hcroft0_raw, hpi_eta]
  -- Split F_in_rem at proj (π/3) p ≤ 34/100 to get F_2 ⊆ triX2 and F_rest
  rcases hsp2 : splitListHalfPlane (dirVec (Real.pi / 3)) (34 / 100) F_in_rem with ⟨F_2, F_rest⟩
  have hs2 := splitListHalfPlane_spec (dirVec (Real.pi / 3)) (34 / 100) F_in_rem
  rw [hsp2] at hs2
  have hF2_X2 : ∀ s ∈ F_2, s.toSet ⊆ triX2 := fun s hs p hp => by
    obtain ⟨s₀, hs₀, hsub⟩ := (hs2.2.2.1 s hs).1
    have hle := (hs2.2.2.1 s hs).2 p hp
    rw [← proj_eq_inner] at hle
    exact ⟨hFin_rem_D s₀ hs₀ p (hsub hp), hle⟩
  -- Coverage of [0, 34/100) at α = π/3 by F_2 (both F_1 and F_rest have proj (π/3) ≥ 34/100!)
  have hF2_cov : 34 / 100 - 1 / 10 ^ 9 - totalLen F_out ≤
      (F_2.map fun s => s.projLen (Real.pi / 3)).sum := by
    have hsub_I : Set.Ico (0 : ℝ) (34 / 100) ⊆ proj (Real.pi / 3) '' unitEquilateralTriangle := by
      rw [proj_image_tri_pi_div_three]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩
    have hcov3 : unionProj F (Real.pi / 3) ⊆
        unionProj F_2 (Real.pi / 3) ∪ unionProj (F_1 ++ F_rest) (Real.pi / 3) ∪ unionProj F_out
          (Real.pi / 3) := by
      intro x hx
      rcases hcov_D (Real.pi / 3) hx with hin | hout
      · rw [hcov_1, ← hs2.2.1] at hin
        rw [unionProj_append]
        rcases hin with h1 | (h2 | hr)
        · exact Or.inl (Or.inr (Or.inl h1))
        · exact Or.inl (Or.inl h2)
        · exact Or.inl (Or.inr (Or.inr hr))
      · exact Or.inr hout
    have hdisj : Disjoint (Set.Ico (0 : ℝ) (34 / 100)) (unionProj (F_1 ++ F_rest)
      (Real.pi / 3)) := by
      rw [Set.disjoint_left]; intro x hx hmem
      rw [unionProj_append] at hmem
      rcases hmem with h1 | hr
      · obtain ⟨s, hs, p, hp, rfl⟩ := mem_unionProj_iff.mp h1
        have hp1 := hF1_X1 s hs hp
        exact triX1_disjoint_triX2 hp1 ⟨hp1.1, hx.2.le⟩
      · obtain ⟨s, hs, p, hp, rfl⟩ := mem_unionProj_iff.mp hr
        have hge := (hs2.2.2.2 s hs).2.1 p hp
        rw [← proj_eq_inner] at hge
        linarith [hx.2]
    have h := subinterval_proj_lower_bound hop (by norm_num) (by norm_num) hsub_I hcov3 hdisj
    linarith only [h]
  -- Coverage of [0, √3/2] at α = π/2 by ALL of F
  have hF_cov_pi2 : Real.sqrt 3 / 2 - 1 / 10 ^ 9 ≤ sumWeight (fun θ => |Real.cos
    (θ - Real.pi / 2)|) F := by
    have h := tri_proj_cover_Icc hop (by norm_num) (by positivity) proj_image_tri_pi_div_two
    linarith only [h]
  -- Lower bound W_A(F_2) by summing I2b on F_2 and I2a on F_1, F_rest, F_out!
  set wA : ℝ → ℝ := fun θ => max 0 (Real.sin (angDistModPi θ 0 - 60 / 100))
  have hW2_ge :
      (4110 / 10000 : ℝ) * (34 / 100 - 1 / 10 ^ 9 - totalLen F_out) +
          (2486 / 10000) * ((17320508 / 10 ^ 7) / 2 - 1 / 10 ^ 9) -
          (2158 / 10000) * (3 / 2 + 166 / 10 ^ 6) -
          18 * (166 / 10 ^ 6 + 3 / 2 * (1 / 10 ^ 9)) ≤
        (F_2.map fun s => s.len * wA s.angle).sum := by
    have hI2b := sumWeight_mono F_2 tri_lagrange_I2b
    have hI2a_1 := sumWeight_mono F_1 tri_lagrange_I2a
    have hI2a_r := sumWeight_mono F_rest tri_lagrange_I2a
    have hI2a_o := sumWeight_mono F_out tri_lagrange_I2a
    have hsum_all : ∀ w : ℝ → ℝ, sumWeight w F_2 + sumWeight w F_1 + sumWeight w F_rest +
      sumWeight w F_out =
        sumWeight w F := fun w => by
      linarith only [hw_D w, hw_1 w, hs2.1 w]
    have hsw_const : ∀ (c : ℝ) (L : List Seg), sumWeight (fun _ => c) L = c * totalLen L :=
      fun c L => by
      have h := sumWeight_const_mul c (fun _ => (1 : ℝ)) L
      simpa [sumWeight_one] using h
    simp only [sumWeight_add, sumWeight_const_mul] at hI2b hI2a_1 hI2a_r hI2a_o
    rw [hsw_const] at hI2b hI2a_1 hI2a_r hI2a_o
    have hpen_le : sumWeight penTri F ≤ 166 / 10 ^ 6 + 3 / 2 * (1 / 10 ^ 9) := by
      have hp := sumWeight_penTri_le hop (by norm_num)
      linarith only [hp, hF_lt]
    have hF2_p3_eq : sumWeight (fun θ => |Real.cos (θ - Real.pi / 3)|) F_2 =
        (F_2.map fun s => s.projLen (Real.pi / 3)).sum := by
      rw [sumWeight_projLen]; congr 1; ext θ; rw [← Real.cos_neg (Real.pi / 3 - θ), neg_sub]
    have hW2_eq : sumWeight (fun θ => max 0 (Real.sin (angDistModPi θ 0 - 60 / 100))) F_2 =
        (F_2.map fun s => s.len * wA s.angle).sum := rfl
    have hpen_sum := hsum_all penTri
    have hlen_sum : totalLen F_2 + totalLen F_1 + totalLen F_rest + totalLen F_out = totalLen F :=
      by
      simpa [sumWeight_one] using hsum_all (fun _ => 1)
    have hpi2_sum := hsum_all (fun θ => |Real.cos (θ - Real.pi / 2)|)
    have hF2_cov' : (4110 / 10000 : ℝ) * (34 / 100 - 1 / 10 ^ 9 - totalLen F_out) ≤
        (4110 / 10000) * sumWeight (fun θ => |Real.cos (θ - Real.pi / 3)|) F_2 := by
      rw [hF2_p3_eq]; exact mul_le_mul_of_nonneg_left hF2_cov (by norm_num)
    have hF_pi2' : (2486 / 10000 : ℝ) * ((17320508 / 10 ^ 7) / 2 - 1 / 10 ^ 9) ≤
        (2486 / 10000) * sumWeight (fun θ => |Real.cos (θ - Real.pi / 2)|) F :=
      mul_le_mul_of_nonneg_left (by linarith only [hF_cov_pi2, hsq3_lo]) (by norm_num)
    linarith only [hI2b, hI2a_1, hI2a_r, hI2a_o, hpen_sum, hlen_sum, hpi2_sum, hpen_le, hF_lt,
      hF2_cov', hF_pi2', hW2_eq]
  -- Apply asymmetric_weighted_crossing_of_dist on I = [π/2 - 0.6, π/2 + 0.6]
  let I : Set ℝ := Set.Icc (Real.pi / 2 - 60 / 100) (Real.pi / 2 + 60 / 100)
  have hI_sub : I ⊆ Set.Icc (0 : ℝ) Real.pi := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcross := asymmetric_weighted_crossing_of_dist (F_A := F_2) (F_B := F_1)
    (R_A := triX2) (R_B := triX1)
    (w_A := fun s => s.len * wA s.angle) (w_B := fun s => s.len * wA s.angle)
    (α_L := Real.pi / 2 - 60 / 100) (α_R := Real.pi / 2 + 60 / 100)
    (gap := 2715 / 10 ^ 5) (D := 2 / Real.sqrt 3)
    (by linarith) (by norm_num) (by positivity) hF2_X2 hF1_X1
    (fun s _ => ⟨mul_nonneg s.len_nonneg (le_max_left _ _), fun α hα => by
      rw [s.projLen_eq]
      exact mul_le_mul_of_nonneg_left (max_le (abs_nonneg _)
        (abs_cos_ge_sin_angDistModPi_sub (θ₀ := 0) (κ := 60 / 100)
          (abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩) (by norm_num) (by linarith)))
        s.len_nonneg⟩)
    (fun s _ => ⟨mul_nonneg s.len_nonneg (le_max_left _ _), fun α hα => by
      rw [s.projLen_eq]
      exact mul_le_mul_of_nonneg_left (max_le (abs_nonneg _)
        (abs_cos_ge_sin_angDistModPi_sub (θ₀ := 0) (κ := 60 / 100)
          (abs_le.mpr ⟨by linarith [hα.1], by linarith [hα.2]⟩) (by norm_num) (by linarith)))
        s.len_nonneg⟩)
    (fun q hq p hp => (tri_crossing_gaps hp hq).1)
    (fun q hq p hp => (tri_crossing_gaps hp hq).2)
    (fun q hq p hp => dist_le_two_div_sqrt_three (by norm_num) (by linarith) hq.1 hp.1)
  set S : ℝ := min (F_2.map fun s => s.len * wA s.angle).sum (2715 / 10 ^ 5) *
      min (F_1.map fun s => s.len * wA s.angle).sum (2715 / 10 ^ 5) / (2 / Real.sqrt 3)
  have hS_nn : 0 ≤ S := by
    have h1 : 0 ≤ (F_2.map fun s => s.len * wA s.angle).sum := List.sum_nonneg fun x hx => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact mul_nonneg s.len_nonneg (le_max_left _ _)
    have h2 : 0 ≤ (F_1.map fun s => s.len * wA s.angle).sum := List.sum_nonneg fun x hx => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx; exact mul_nonneg s.len_nonneg (le_max_left _ _)
    exact div_nonneg (mul_nonneg (le_min h1 (by norm_num)) (le_min h2 (by norm_num)))
      (by positivity)
  have hmatch : (∫⁻ α in I, MeasureTheory.volume (unionProj F_in α)) + ENNReal.ofReal S ≤
      (F_in.map fun s => ∫⁻ α in I, ENNReal.ofReal (s.projLen α)).sum :=
    tri_one_pair_waste (F_rem := F_rest) hI_sub hS_nn
      (fun α x hx => by
        rw [hcov_1, ← hs2.2.1] at hx
        rcases hx with h1 | (h2 | hr)
        · exact Or.inl (Or.inr h1)
        · exact Or.inl (Or.inl h2)
        · exact Or.inr hr)
      (fun w => by linarith only [hw_1 w, hs2.1 w])
      hcross
  have hcroft := crofton_disjoint_intervals_waste (K := unitEquilateralTriangle) (F := F)
    (F_in := F_in) (F_out := F_out) (η := 1 / 10 ^ 9) (P_K := 3) (c_out := 9954910 / 10 ^ 7)
    hop (by norm_num) (by norm_num) hcov_D hlen_add (by rw
      [lintegral_volume_proj_unitEquilateralTriangle])
    hout_rat [(I, S)]
    (by simp [I, measurableSet_Icc])
    (by intro J hJ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ; rcases hJ with
      rfl; exact hI_sub)
    (by simp)
    (by intro J hJ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ; rcases hJ with
      rfl; exact hS_nn)
    (by intro J hJ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ; rcases hJ with
      rfl; exact hmatch)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hcroft
  rw [hk_out] at hcroft
  -- Feed into tri_final_bout_contradiction!
  refine tri_final_bout_contradiction (Bout := totalLen F_out) (δ_F := totalLen F - 3 / 2)
    hBout_nn (by linarith only [hF_lt]) hcroft0 ?_
  intro W1 W2 hW1_nn hW2_nn
  dsimp only [W1, W2] at hW1_nn hW2_nn ⊢
  have hS_lb := tri_crossing_defect_comparison hW1_nn hW2_nn hW1_ge hW2_ge
  change _ ≤ S / 2 at hS_lb
  linarith only [hcroft, hpi_eta, hS_lb]

/-! ## Theorem 4: Unrestricted Unit Equilateral Triangle Lower Bound (`3/2 + 1.66 × 10⁻⁴`) -/

/-- **Unrestricted Unit Equilateral Triangle Opaque Set Lower Bound**:
Every rectifiable barrier `B` for `unitEquilateralTriangle` has Euclidean length at least
`3 / 2 + 166 / 10 ^ 6 = 1.500166`, improving Izumi (2016: `3/2 + 5 × 10⁻¹³`) by
**`3.32 × 10⁸×`**. -/
theorem equilateralTriangle_opaque_lower_bound (B : RectifiableBarrier unitEquilateralTriangle) :
    ENNReal.ofReal (3 / 2 + 166 / 10 ^ 6) ≤ B.length := by
  by_contra hlt
  push Not at hlt
  have hfin : B.length < ⊤ := lt_of_lt_of_le hlt le_top
  have hB_lt : B.length.toReal < 3 / 2 + 166 / 10 ^ 6 := by
    have := (ENNReal.toReal_lt_toReal hfin.ne ENNReal.ofReal_ne_top).mpr hlt
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  have hB_nn : 0 ≤ B.length.toReal := ENNReal.toReal_nonneg
  let ε : ℝ := min (1 / 10 ^ 9) ((3 / 2 + 166 / 10 ^ 6 - B.length.toReal) / (2 *
    (B.length.toReal + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  obtain ⟨F, hF_len, hop⟩ := exists_almostOpaque_of_rectifiableBarrier_unrestricted B hfin hε_pos
    (by norm_num : (0 : ℝ) < 1 / 10 ^ 9)
  have hF_lt : totalLen F < 3 / 2 + 166 / 10 ^ 6 := by
    have hε_le : ε ≤ (3 / 2 + 166 / 10 ^ 6 - B.length.toReal) / (2 * (B.length.toReal + 1)) :=
      min_le_right _ _
    have hmul : ε * B.length.toReal ≤ (3 / 2 + 166 / 10 ^ 6 - B.length.toReal) / 2 := by
      calc
        ε * B.length.toReal
            ≤ ((3 / 2 + 166 / 10 ^ 6 - B.length.toReal) / (2 * (B.length.toReal + 1))) *
                (B.length.toReal + 1) :=
          mul_le_mul hε_le (by linarith) hB_nn (div_nonneg (by linarith) (by linarith))
        _ = (3 / 2 + 166 / 10 ^ 6 - B.length.toReal) / 2 := by
          field_simp [show B.length.toReal + 1 ≠ 0 by linarith]
    linarith
  -- Split F sequentially against the 3 disks of triangleDisks (19/100)
  obtain ⟨hsz_lo, _, _, _, _, _, _, _, _⟩ := tri_trig_enclosures
  have hsq3_lo := sqrt_three_gt
  set hc := Real.cos (19 / 100) / (2 * Real.sin (19 / 100))
  set r := 1 / (2 * Real.sin (19 / 100))
  have hr_nn : 0 ≤ r := by
    dsimp only [r]
    have hsin : 0 < Real.sin (19 / 100) := by linarith only [hsz_lo]
    positivity
  set c1 := mkE2 (1 / 2) hc
  set c2 := rot120 c1
  set c3 := rot120 (rot120 c1)
  rcases hd1 : splitListDisk c1 r F with ⟨F_d1, F_o1⟩
  have hs1 := splitListDisk_spec c1 hr_nn F; rw [hd1] at hs1
  rcases hd2 : splitListDisk c2 r F_d1 with ⟨F_d2, F_o2⟩
  have hs2 := splitListDisk_spec c2 hr_nn F_d1; rw [hd2] at hs2
  rcases hd3 : splitListDisk c3 r F_d2 with ⟨F_in, F_o3⟩
  have hs3 := splitListDisk_spec c3 hr_nn F_d2; rw [hd3] at hs3
  let F_out : List Seg := F_o1 ++ F_o2 ++ F_o3
  have hw_D : ∀ w : ℝ → ℝ, sumWeight w F_in + sumWeight w F_out = sumWeight w F := fun w => by
    simp only [F_out, sumWeight_append]; linarith only [hs1.1 w, hs2.1 w, hs3.1 w]
  have hcov_D : ∀ α, unionProj F α ⊆ unionProj F_in α ∪ unionProj F_out α := fun α x hx => by
    simp only [F_out, unionProj_append]
    rw [← hs1.2.1 α] at hx
    rcases hx with h1 | ho1
    · rw [← hs2.2.1 α] at h1
      rcases h1 with h2 | ho2
      · rw [← hs3.2.1 α] at h2
        rcases h2 with h3 | ho3
        · exact Or.inl h3
        · exact Or.inr (Or.inr ho3)
      · exact Or.inr (Or.inl (Or.inr ho2))
    · exact Or.inr (Or.inl (Or.inl ho1))
  have hFin_D : ∀ s ∈ F_in, ∀ p ∈ s.toSet, ∀ d ∈ triangleDisks (19 / 100), dist p d.1 ≤ d.2 :=
    fun s hs p hp d hd => by
    obtain ⟨s₂, hs₂, hsub3⟩ := (hs3.2.2.1 s hs).1
    obtain ⟨s₁, hs₁, hsub2⟩ := (hs2.2.2.1 s₂ hs₂).1
    simp only [triangleDisks, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact (hs1.2.2.1 s₁ hs₁).2 p (hsub2 (hsub3 hp))
    · exact (hs2.2.2.1 s₂ hs₂).2 p (hsub3 hp)
    · exact (hs3.2.2.1 s hs).2 p hp
  have hFout_D : ∀ s ∈ F_out, ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ∃ d ∈ triangleDisks (19 / 100), d.2 < dist (s.pt u) d.1 := fun s hs u hu => by
    simp only [F_out, List.mem_append] at hs
    rcases hs with (ho1 | ho2) | ho3
    · exact ⟨(c1, r), by simp [triangleDisks, c1, hc, r], (hs1.2.2.2 s ho1).2 u hu⟩
    · exact ⟨(c2, r), by simp [triangleDisks, c2, c1, hc, r], (hs2.2.2.2 s ho2).2 u hu⟩
    · exact ⟨(c3, r), by simp [triangleDisks, c3, c1, hc, r], (hs3.2.2.2 s ho3).2 u hu⟩
  -- Split F_in at proj (5π/6) p ≤ -(1 - 8/100) * √3/2 to get F_1 ⊆ triX1 and F_in_rem
  rcases hsp1 : splitListHalfPlane (dirVec (5 * Real.pi / 6)) (-((1 - 8 / 100) * Real.sqrt 3 / 2))
    F_in with ⟨F_1, F_in_rem⟩
  have hsp1_s := splitListHalfPlane_spec (dirVec (5 * Real.pi / 6)) (-((1 - 8 / 100) * Real.sqrt 3
    / 2)) F_in
  rw [hsp1] at hsp1_s
  have hproj56 : ∀ p : E2, proj (5 * Real.pi / 6) p = -((Real.sqrt 3 / 2) * p 0 -
    (1 / 2) * p 1) := fun p => by
    have hc56 : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
      rw [show (5 : ℝ) * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_six]
    have hs56 : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
      rw [show (5 : ℝ) * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_six]
    simp only [proj, hc56, hs56]; ring
  have hF1_X1 : ∀ s ∈ F_1, s.toSet ⊆ triX1 := fun s hs p hp => by
    obtain ⟨s₀, hs₀, hsub⟩ := (hsp1_s.2.2.1 s hs).1
    have hle := (hsp1_s.2.2.1 s hs).2 p hp
    rw [← proj_eq_inner, hproj56] at hle
    exact ⟨hFin_D s₀ hs₀ p (hsub hp), by linarith only [hle]⟩
  have hFin_rem_D : ∀ s ∈ F_in_rem, ∀ p ∈ s.toSet, ∀ d ∈ triangleDisks (19 / 100), dist p d.1
    ≤ d.2 := fun s hs p hp => by
    obtain ⟨s₀, hs₀, hsub⟩ := (hsp1_s.2.2.2 s hs).1
    exact hFin_D s₀ hs₀ p (hsub hp)
  -- Coverage of [-√3/2, -(1 - 8/100)*√3/2) at α = 5π/6 by F_1
  have hF1_cov : (8 / 100) * Real.sqrt 3 / 2 - 1 / 10 ^ 9 - totalLen F_out ≤
      (F_1.map fun s => s.projLen (5 * Real.pi / 6)).sum := by
    have hsub_I : Set.Ico (-(Real.sqrt 3 / 2)) (-((1 - 8 / 100) * Real.sqrt 3 / 2)) ⊆
        proj (5 * Real.pi / 6) '' unitEquilateralTriangle := by
      rw [proj_image_tri_five_pi_div_six]; intro x hx
      exact ⟨hx.1, by linarith [hx.2, show (0 : ℝ) < Real.sqrt 3 by positivity]⟩
    have hcov56 : unionProj F (5 * Real.pi / 6) ⊆
        unionProj F_1 (5 * Real.pi / 6) ∪ unionProj F_in_rem (5 * Real.pi / 6) ∪ unionProj F_out
          (5 * Real.pi / 6) := by
      intro x hx
      rcases hcov_D (5 * Real.pi / 6) hx with hin | hout
      · rw [← hsp1_s.2.1] at hin
        rcases hin with h1 | hr
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr hr)
      · exact Or.inr hout
    have hdisj : Disjoint (Set.Ico (-(Real.sqrt 3 / 2)) (-((1 - 8 / 100) * Real.sqrt 3 / 2)))
        (unionProj F_in_rem (5 * Real.pi / 6)) := by
      rw [Set.disjoint_left]; intro x hx hmem
      obtain ⟨s, hs, p, hp, rfl⟩ := mem_unionProj_iff.mp hmem
      have hge := (hsp1_s.2.2.2 s hs).2.1 p hp
      rw [← proj_eq_inner] at hge
      linarith [hx.2]
    have h := subinterval_proj_lower_bound hop (by norm_num)
      (by linarith [show (0 : ℝ) < Real.sqrt 3 by positivity]) hsub_I hcov56 hdisj
    have hdiff : -((1 - 8 / 100) * Real.sqrt 3 / 2) - -(Real.sqrt 3 / 2) = (8 / 100) * Real.sqrt 3
      / 2 := by ring
    linarith only [h, hdiff]
  -- Sum I1 over F_1 to get W_A(F_1) + W_B(F_1) ≥ 2 * W1_lb
  set wA : ℝ → ℝ := fun θ => max 0 (Real.sin (angDistModPi θ 0 - 60 / 100))
  set wB : ℝ → ℝ := fun θ => max 0 (Real.sin (angDistModPi θ (2 * Real.pi / 3) - 60 / 100))
  have hW1_sum :
      (4580 / 10000 : ℝ) * ((8 / 100) * (17320508 / 10 ^ 7) / 2 - 1 / 10 ^ 9 - totalLen F_out) -
          18 * (166 / 10 ^ 6 + 3 / 2 * (1 / 10 ^ 9)) ≤
        (F_1.map fun s => s.len * wA s.angle).sum + (F_1.map fun s => s.len * wB s.angle).sum := by
    have hI1 := sumWeight_mono F_1 tri_lagrange_I1
    simp only [sumWeight_add, sumWeight_const_mul] at hI1
    have hF1_p56 : sumWeight (fun θ => |Real.cos (θ - 5 * Real.pi / 6)|) F_1 =
        (F_1.map fun s => s.projLen (5 * Real.pi / 6)).sum := by
      rw [sumWeight_projLen]; congr 1; ext θ; rw [← Real.cos_neg (5 * Real.pi / 6 - θ), neg_sub]
    have hpen1 : sumWeight penTri F_1 ≤ 166 / 10 ^ 6 + 3 / 2 * (1 / 10 ^ 9) := by
      have hp := sumWeight_penTri_le hop (by norm_num)
      have hr_nn : 0 ≤ sumWeight penTri F_in_rem := sumWeight_nonneg F_in_rem penTri_nonneg
      have ho_nn : 0 ≤ sumWeight penTri F_out := sumWeight_nonneg F_out penTri_nonneg
      linarith only [hp, hF_lt, hw_D penTri, hsp1_s.1 penTri, hr_nn, ho_nn]
    have hcov' : (4580 / 10000 : ℝ) * ((8 / 100) * (17320508 / 10 ^ 7) / 2 - 1 / 10 ^ 9 - totalLen
      F_out) ≤
        (4580 / 10000) * sumWeight (fun θ => |Real.cos (θ - 5 * Real.pi / 6)|) F_1 := by
      rw [hF1_p56]; exact mul_le_mul_of_nonneg_left (by linarith only [hF1_cov, hsq3_lo])
        (by norm_num)
    have hWA_eq : sumWeight (fun θ => max 0 (Real.sin (angDistModPi θ 0 - 60 / 100))) F_1 =
        (F_1.map fun s => s.len * wA s.angle).sum := rfl
    have hWB_eq : sumWeight (fun θ => max 0 (Real.sin (angDistModPi θ (2 * Real.pi / 3) - 60 /
      100))) F_1 =
        (F_1.map fun s => s.len * wB s.angle).sum := rfl
    linarith only [hI1, hpen1, hcov', hWA_eq, hWB_eq]
  -- Pigeonhole on W_A(F_1) vs W_B(F_1): either w_A wins directly, or reflB maps w_B → w_A!
  rcases le_total (F_1.map fun s => s.len * wB s.angle).sum (F_1.map fun s =>
    s.len * wA s.angle).sum with hA | hB
  · exact tri_wA_branch_contradiction hop hF_lt hcov_D hw_D hFin_rem_D hFout_D
      (fun α => (hsp1_s.2.1 α).symm) hsp1_s.1 hF1_X1
      (by dsimp only [wA] at hW1_sum hA; linarith only [hW1_sum, hA])
  · refine tri_wA_branch_contradiction
      (F := F.map reflBSeg) (F_in := F_in.map reflBSeg) (F_out := F_out.map reflBSeg)
      (F_1 := F_1.map reflBSeg) (F_in_rem := F_in_rem.map reflBSeg)
      (almostOpaque_map_reflBSeg hop) (by rw [totalLen_map_reflBSeg]; exact hF_lt)
      (fun α => by
        rw [unionProj_map_reflBSeg, unionProj_map_reflBSeg, unionProj_map_reflBSeg,
          ← Set.image_union]
        exact Set.image_mono (hcov_D (2 * Real.pi / 3 - α)))
      (fun w => by simp only [sumWeight_map_reflBSeg]; exact hw_D (fun θ => w (reflBAngle θ)))
      (fun s hs p hp => by
        obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
        rw [reflBSeg_toSet] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        exact reflB_preserves_triangleDisks (19 / 100) (hFin_rem_D s₀ hs₀ q hq))
      (fun s hs u hu => by
        obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
        rw [reflBSeg_pt]
        exact reflB_preserves_outside_triangleDisks (19 / 100) (hFout_D s₀ hs₀ u hu))
      (fun α => by
        rw [unionProj_map_reflBSeg, unionProj_map_reflBSeg, unionProj_map_reflBSeg,
          ← Set.image_union,
          hsp1_s.2.1 (2 * Real.pi / 3 - α)])
      (fun w => by simp only [sumWeight_map_reflBSeg]; exact hsp1_s.1 (fun θ => w (reflBAngle θ)))
      (fun s hs p hp => by
        obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
        rw [reflBSeg_toSet] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        exact reflB_mem_triX1 (hF1_X1 s₀ hs₀ hq))
      ?_
    have hmap_w : ((F_1.map reflBSeg).map fun s => s.len * max 0 (Real.sin (angDistModPi s.angle 0
      - 60 / 100))).sum =
        (F_1.map fun s => s.len * wB s.angle).sum := by
      rw [List.map_map]
      refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
      dsimp only [Function.comp_apply, wB]
      rw [reflBSeg_len]
      exact reflBSeg_angDist_zero s
    rw [totalLen_map_reflBSeg, hmap_w]
    linarith only [hW1_sum, hB]

end PlanarOpaqueSets
