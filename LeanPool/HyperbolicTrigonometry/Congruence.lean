/-
Copyright (c) 2027 Wen Yang, Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wen Yang, Michel Hua
-/
module

public import LeanPool.HyperbolicTrigonometry.Rules
public import Mathlib.Topology.MetricSpace.Congruence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Congruence and existence of hyperbolic triangles

The cosine rules determine a triangle of the hyperbolic plane from three of its sides and angles.

## Main results

* `interiorAngle_eq_of_congruent`: congruent triangles have the same angles;
* `congruent_of_dist_eq_of_interiorAngle_eq`: two sides and the angle between them determine the
  triangle up to congruence;
* `congruent_of_interiorAngle_eq`: pairwise-distinct vertices and three positive interior angles
  determine the triangle up to congruence, which is false in the Euclidean plane;
* `exists_dist_eq_interiorAngle_eq`: there is a triangle with two given sides and a given angle
  between them;
* `exists_dist_eq_iff`: there is a triangle with three given sides if and only if each of them is at
  most the sum of the other two.
-/

public section

namespace LeanPool.HyperbolicTrigonometry

open UpperHalfPlane Real
open scoped Congruent

private lemma eq_of_cosh_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : cosh x = cosh y) : x = y :=
  cosh_strictMonoOn.injOn (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy) h

/-- Two triangles with the same sides are congruent, in the sense of Mathlib. -/
theorem congruent_of_dist_eq {z w u z' w' u' : ℍ} (h1 : dist z w = dist z' w')
    (h2 : dist w u = dist w' u') (h3 : dist u z = dist u' z') : ![z, w, u] ≅ ![z', w', u'] := by
  rw [congruent_iff_dist_eq]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, dist_comm w z, dist_comm u w, dist_comm z u,
    dist_comm w' z', dist_comm u' w', dist_comm z' u']

/-- Congruent triangles have the same angles. -/
theorem interiorAngle_eq_of_congruent {z w u z' w' u' : ℍ} (hzw : z ≠ w) (huz : u ≠ z)
    (h : ![z, w, u] ≅ ![z', w', u']) : interiorAngle z w u = interiorAngle z' w' u' := by
  have h1 : dist z w = dist z' w' := h.dist_eq 0 1
  have h2 : dist z u = dist z' u' := h.dist_eq 0 2
  have h3 : dist w u = dist w' u' := h.dist_eq 1 2
  have e := cosh_dist_eq z w u
  rw [h1, h2, h3, cosh_dist_eq z' w' u'] at e
  refine injOn_cos ⟨interiorAngle_nonneg .., interiorAngle_le_pi ..⟩
    ⟨interiorAngle_nonneg .., interiorAngle_le_pi ..⟩ ?_
  refine mul_left_cancel₀ (mul_pos (sinh_dist_pos hzw) (sinh_dist_pos huz.symm)).ne' ?_
  rw [h1, h2]
  linarith

/-- Two sides and the angle between them determine the triangle up to congruence. -/
theorem congruent_of_dist_eq_of_interiorAngle_eq {z w u z' w' u' : ℍ}
    (h1 : dist z w = dist z' w') (h2 : dist z u = dist z' u')
    (h3 : interiorAngle z w u = interiorAngle z' w' u') : ![z, w, u] ≅ ![z', w', u'] := by
  refine congruent_of_dist_eq h1 (eq_of_cosh_eq dist_nonneg dist_nonneg ?_)
    (by rw [dist_comm, h2, dist_comm])
  rw [cosh_dist_eq z w u, cosh_dist_eq z' w' u', h1, h2, h3]

/-- If the angle at `z` is flat, then `z` is between `w` and `u`. -/
private lemma dist_eq_add_of_angle_eq_pi {z w u : ℍ} (h : interiorAngle z w u = π) :
    dist w u = dist z w + dist z u := by
  have h1 := cosh_dist_eq z w u
  rw [h, cos_pi, mul_neg_one, sub_neg_eq_add, ← cosh_add] at h1
  exact eq_of_cosh_eq dist_nonneg (add_nonneg dist_nonneg dist_nonneg) h1

/-- The angles of a nondegenerate triangle are less than `π`. -/
theorem interiorAngle_lt_pi {z w u : ℍ} (hzw : z ≠ w) (hwu : w ≠ u) (hβ : 0 < interiorAngle w u z) :
    interiorAngle z w u < π := by
  refine lt_of_le_of_ne (interiorAngle_le_pi z w u) fun h ↦ ?_
  have h1 := sinh_mul_sin_eq hzw u
  rw [h, sin_pi, mul_zero, eq_comm, mul_eq_zero] at h1
  have h2 : interiorAngle w u z = π := by
    by_contra h3
    exact h1.elim (sinh_dist_pos hwu).ne'
      (sin_pos_of_pos_of_lt_pi hβ (lt_of_le_of_ne (interiorAngle_le_pi ..) h3)).ne'
  have h3 := dist_eq_add_of_angle_eq_pi h
  have h4 := dist_eq_add_of_angle_eq_pi h2
  rw [dist_comm u z, dist_comm w z] at h4
  linarith [dist_pos.2 hzw]

private lemma dist_eq_of_interiorAngle_eq {z w u z' w' u' : ℍ}
    (hzw : z ≠ w) (hwu : w ≠ u) (huz : u ≠ z) (hzw' : z' ≠ w') (hwu' : w' ≠ u') (huz' : u' ≠ z')
    (hα : 0 < interiorAngle z w u) (hβ : 0 < interiorAngle w u z)
    (e1 : interiorAngle z w u = interiorAngle z' w' u')
    (e2 : interiorAngle w u z = interiorAngle w' u' z')
    (e3 : interiorAngle u z w = interiorAngle u' z' w') : dist z w = dist z' w' := by
  have h := cos_add_cos_mul_cos hzw hwu huz
  have h' := cos_add_cos_mul_cos hzw' hwu' huz'
  have hβ' : interiorAngle w u z < π := by
    rw [interiorAngle_comm]
    exact interiorAngle_lt_pi hzw.symm huz.symm (by rwa [interiorAngle_comm])
  have hs := mul_pos (sin_pos_of_pos_of_lt_pi hα (interiorAngle_lt_pi hzw hwu hβ))
    (sin_pos_of_pos_of_lt_pi hβ hβ')
  rw [← e1, ← e2, ← e3, h] at h'
  exact eq_of_cosh_eq dist_nonneg dist_nonneg (mul_left_cancel₀ hs.ne' h')

/-- **The angles determine the triangle**: pairwise-distinct vertices and three positive interior
angles determine a hyperbolic triangle up to congruence. -/
theorem congruent_of_interiorAngle_eq {z w u z' w' u' : ℍ}
    (hzw : z ≠ w) (hwu : w ≠ u) (huz : u ≠ z) (hzw' : z' ≠ w') (hwu' : w' ≠ u') (huz' : u' ≠ z')
    (hα : 0 < interiorAngle z w u) (hβ : 0 < interiorAngle w u z) (hγ : 0 < interiorAngle u z w)
    (e1 : interiorAngle z w u = interiorAngle z' w' u')
    (e2 : interiorAngle w u z = interiorAngle w' u' z')
    (e3 : interiorAngle u z w = interiorAngle u' z' w') : ![z, w, u] ≅ ![z', w', u'] := by
  have h1 := dist_eq_of_interiorAngle_eq hzw hwu huz hzw' hwu' huz' hα hβ e1 e2 e3
  have h2 := dist_eq_of_interiorAngle_eq hwu huz hzw hwu' huz' hzw' hβ hγ e2 e3 e1
  have h3 := dist_eq_of_interiorAngle_eq huz hzw hwu huz' hzw' hwu' hγ hα e3 e1 e2
  exact congruent_of_dist_eq h1 h2 h3

private lemma cosh_sub_pos (b α : ℝ) (hb : 0 ≤ b) : 0 < cosh b - sinh b * cos α := by
  nlinarith [mul_le_mul_of_nonneg_left (cos_le_one α) (sinh_nonneg_iff.2 hb), sinh_lt_cosh b]

/-- There is a hyperbolic triangle with two given sides and a given angle between them. -/
theorem exists_dist_eq_interiorAngle_eq {b c α : ℝ} (hb : 0 < b) (hc : 0 < c) (hα : 0 ≤ α)
    (hα' : α ≤ π) :
    ∃ z w u : ℍ, dist z w = c ∧ dist z u = b ∧ interiorAngle z w u = α := by
  have hD := cosh_sub_pos b α hb.le
  have hE := exp_pos c
  let z : ℍ := ⟨⟨0, 1⟩, one_pos⟩
  let w : ℍ := ⟨⟨0, exp c⟩, hE⟩
  let u : ℍ := ⟨⟨sinh b * sin α / (cosh b - sinh b * cos α), 1 / (cosh b - sinh b * cos α)⟩,
    one_div_pos.2 hD⟩
  have h1 : dist z w = c := by
    refine eq_of_cosh_eq dist_nonneg hc.le ?_
    rw [cosh_dist', cosh_eq, exp_neg]
    change ((0 - 0 : ℝ) ^ 2 + 1 ^ 2 + exp c ^ 2) / (2 * 1 * exp c) = _
    field_simp
    ring
  have h2 : dist z u = b := by
    refine eq_of_cosh_eq dist_nonneg hb.le ?_
    rw [cosh_dist']
    change ((0 - sinh b * sin α / (cosh b - sinh b * cos α)) ^ 2 + 1 ^ 2 +
      (1 / (cosh b - sinh b * cos α)) ^ 2) / (2 * 1 * (1 / (cosh b - sinh b * cos α))) = _
    field_simp
    linear_combination sinh b ^ 2 * sin_sq_add_cos_sq α - cosh_sq b
  have h3 : cosh (dist w u) = cosh c * cosh b - sinh c * sinh b * cos α := by
    rw [cosh_dist', cosh_eq c, sinh_eq c, exp_neg]
    change ((0 - sinh b * sin α / (cosh b - sinh b * cos α)) ^ 2 + exp c ^ 2 +
      (1 / (cosh b - sinh b * cos α)) ^ 2) /
        (2 * exp c * (1 / (cosh b - sinh b * cos α))) = _
    field_simp
    linear_combination sinh b ^ 2 * sin_sq_add_cos_sq α - cosh_sq b
  refine ⟨z, w, u, h1, h2, ?_⟩
  have h4 := cosh_dist_eq z w u
  rw [h3, h1, h2] at h4
  refine injOn_cos ⟨interiorAngle_nonneg .., interiorAngle_le_pi ..⟩ ⟨hα, hα'⟩ ?_
  refine mul_left_cancel₀ (mul_pos (sinh_pos_iff.2 hc) (sinh_pos_iff.2 hb)).ne' ?_
  linarith

/-- There is a hyperbolic triangle with three given sides if and only if they satisfy the triangle
inequalities. -/
theorem exists_dist_eq_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∃ z w u : ℍ, dist w u = a ∧ dist u z = b ∧ dist z w = c) ↔
      a ≤ b + c ∧ b ≤ c + a ∧ c ≤ a + b := by
  constructor
  · rintro ⟨z, w, u, rfl, rfl, rfl⟩
    have h1 := dist_triangle w z u
    have h2 := dist_triangle u w z
    have h3 := dist_triangle z u w
    rw [dist_comm w z, dist_comm z u] at h1
    rw [dist_comm u w, dist_comm w z] at h2
    rw [dist_comm z u, dist_comm u w] at h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    have hs := mul_pos (sinh_pos_iff.2 hc) (sinh_pos_iff.2 hb)
    have h4 : cosh a ≤ cosh (c + b) := by
      rw [cosh_le_cosh, abs_of_pos ha, abs_of_pos (by positivity)]
      linarith
    have h5 : cosh (c - b) ≤ cosh a := by
      rw [cosh_le_cosh, abs_of_pos ha, abs_le]
      constructor <;> linarith
    rw [cosh_add] at h4
    rw [cosh_sub] at h5
    obtain ⟨z, w, u, hw, hu, hα⟩ := exists_dist_eq_interiorAngle_eq hb hc
      (arccos_nonneg ((cosh c * cosh b - cosh a) / (sinh c * sinh b))) (arccos_le_pi _)
    refine ⟨z, w, u, eq_of_cosh_eq dist_nonneg ha.le ?_, by rw [dist_comm, hu], hw⟩
    rw [cosh_dist_eq z w u, hα, hw, hu, cos_arccos]
    · rw [mul_div_cancel₀ _ hs.ne']
      ring
    · rw [le_div_iff₀ hs]
      linarith
    · rw [div_le_iff₀ hs]
      linarith

end LeanPool.HyperbolicTrigonometry
