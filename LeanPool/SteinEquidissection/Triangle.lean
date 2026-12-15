/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Modified for Lean Pool. The port updates the imports and module layout for Lean 4.36. -/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import LeanPool.SteinEquidissection.Defs

/-!
# Plane triangles as intersections of three half-planes

For a triangle with vertices `t 0, t 1, t 2`, the side opposite to the vertex `t k` runs from
`t (k + 1)` to `t (k + 2)`, with vector `side t k`. The affine function `sideFn t k` vanishes on
the line through that side; when the triangle is positively oriented (`0 < det3 t`) it is
positive on the side of the line containing the triangle, and `sideFn t k / det3 t` is the
`k`-th barycentric coordinate.

The main results are the description `mem_triangle_iff` of the closed triangle by the three
inequalities `0 ≤ sideFn t k y`, and the fact that the points where the three inequalities are
strict are interior points (`strict_subset_interior`).
-/

@[expose] public section

namespace SteinEquidissection

/-- The side of the triangle `t` opposite to the vertex `t k`, as the vector from `t (k + 1)` to
`t (k + 2)`. For a positively oriented triangle this is the counterclockwise orientation. -/
def side (t : Fin 3 → ℝ × ℝ) (k : Fin 3) : ℝ × ℝ :=
  t (k + 2) - t (k + 1)

/-- The affine function `y ↦ ω(side t k, y - t (k + 1))`, vanishing on the line through the side
opposite to `t k`. -/
def sideFn (t : Fin 3 → ℝ × ℝ) (k : Fin 3) (y : ℝ × ℝ) : ℝ :=
  areaForm (side t k) (y - t (k + 1))

/-- Twice the signed area of the triangle `t`. -/
def det3 (t : Fin 3 → ℝ × ℝ) : ℝ :=
  areaForm (t 1 - t 0) (t 2 - t 0)

/-- The triangle `triangle t` is the convex hull of the three points `t 0`, `t 1`, `t 2`. -/
theorem triangle_eq_convexHull (t : Fin 3 → ℝ × ℝ) :
    triangle t = convexHull ℝ {t 0, t 1, t 2} := by
  have h : Set.range t = {t 0, t 1, t 2} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [triangle, h]

theorem side_add (t : Fin 3 → ℝ × ℝ) (k : Fin 3) : t (k + 1) + side t k = t (k + 2) := by
  simp [side]

theorem sum_side (t : Fin 3 → ℝ × ℝ) : side t 0 + side t 1 + side t 2 = 0 := by
  simp [side]

theorem areaForm_side_zero_one (t : Fin 3 → ℝ × ℝ) :
    areaForm (side t 0) (side t 1) = det3 t := by
  simp [side, det3, areaForm]
  ring

theorem areaForm_side (t : Fin 3 → ℝ × ℝ) (k k' : Fin 3) :
    areaForm (side t k) (side t k') =
      if k = k' then 0 else if k' = k + 1 then det3 t else -det3 t := by
  fin_cases k <;> fin_cases k' <;> simp [side, det3, areaForm] <;> ring

theorem areaForm_side_ne {t : Fin 3 → ℝ × ℝ} (hD : det3 t ≠ 0) {k k' : Fin 3} (hkk' : k ≠ k') :
    areaForm (side t k) (side t k') ≠ 0 := by
  rw [areaForm_side]
  split_ifs with h1
  · exact absurd h1 hkk'
  · exact hD
  · exact neg_ne_zero.2 hD

theorem side_ne_zero {t : Fin 3 → ℝ × ℝ} (hD : det3 t ≠ 0) (k : Fin 3) : side t k ≠ 0 := by
  intro h0
  have h1 : k ≠ k + 1 := by fin_cases k <;> decide
  exact areaForm_side_ne hD h1 (by rw [h0, areaForm_zero_left])

theorem sideFn_vertex (t : Fin 3 → ℝ × ℝ) (j k : Fin 3) :
    sideFn t k (t j) = if j = k then det3 t else 0 := by
  fin_cases j <;> fin_cases k <;> simp [sideFn, side, det3, areaForm] <;> ring

theorem sum_sideFn (t : Fin 3 → ℝ × ℝ) (y : ℝ × ℝ) : ∑ k, sideFn t k y = det3 t := by
  simp [Fin.sum_univ_three, sideFn, side, det3, areaForm]
  ring

theorem sum_sideFn_smul (t : Fin 3 → ℝ × ℝ) (y : ℝ × ℝ) :
    ∑ k, sideFn t k y • t k = det3 t • y := by
  ext <;> simp [Fin.sum_univ_three, sideFn, side, det3, areaForm] <;> ring

theorem sideFn_add_smul (t : Fin 3 → ℝ × ℝ) (k : Fin 3) (x ν : ℝ × ℝ) (τ : ℝ) :
    sideFn t k (x + τ • ν) = sideFn t k x + τ * areaForm (side t k) ν := by
  simp only [sideFn, areaForm, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem continuous_sideFn (t : Fin 3 → ℝ × ℝ) (k : Fin 3) : Continuous (sideFn t k) := by
  unfold sideFn areaForm
  fun_prop

theorem sideFn_convex_comb (t : Fin 3 → ℝ × ℝ) (k : Fin 3) (y z : ℝ × ℝ) {a b : ℝ}
    (hab : a + b = 1) : sideFn t k (a • y + b • z) = a * sideFn t k y + b * sideFn t k z := by
  simp only [sideFn, areaForm, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination
    ((side t k).1 * (t (k + 1)).2 - (t (k + 1)).1 * (side t k).2) * hab

/-- The closed triangle with positively oriented vertices is the intersection of the three
closed half-planes to the left of its sides. -/
theorem mem_triangle_iff {t : Fin 3 → ℝ × ℝ} (hD : 0 < det3 t) (y : ℝ × ℝ) :
    y ∈ triangle t ↔ ∀ k, 0 ≤ sideFn t k y := by
  constructor
  · intro hy
    have hconv : Convex ℝ {y : ℝ × ℝ | ∀ k, 0 ≤ sideFn t k y} := by
      intro y hy z hz a b ha hb hab k
      rw [sideFn_convex_comb t k y z hab]
      exact add_nonneg (mul_nonneg ha (hy k)) (mul_nonneg hb (hz k))
    refine convexHull_min ?_ hconv hy
    rintro _ ⟨j, rfl⟩ k
    rw [sideFn_vertex]
    split_ifs
    · exact hD.le
    · exact le_rfl
  · intro hy
    have h1 : ∑ k, (sideFn t k y / det3 t) • t k = y := by
      have h2 : ∀ k, (sideFn t k y / det3 t) • t k = (det3 t)⁻¹ • (sideFn t k y • t k) := by
        intro k
        rw [smul_smul, div_eq_inv_mul]
      rw [Finset.sum_congr rfl fun k _ => h2 k, ← Finset.smul_sum, sum_sideFn_smul,
        inv_smul_smul₀ hD.ne']
    rw [← h1]
    refine Convex.sum_mem (convex_convexHull ℝ _) (fun k _ => div_nonneg (hy k) hD.le) ?_
      (fun k _ => subset_convexHull ℝ _ (Set.mem_range_self k))
    rw [← Finset.sum_div, sum_sideFn, div_self hD.ne']

/-- Points where the three side functions are positive are interior points of the triangle. -/
theorem strict_subset_interior {t : Fin 3 → ℝ × ℝ} (hD : 0 < det3 t) :
    {y : ℝ × ℝ | ∀ k, 0 < sideFn t k y} ⊆ interior (triangle t) := by
  refine interior_maximal (fun y hy => (mem_triangle_iff hD y).2 fun k => (hy k).le) ?_
  have h1 : {y : ℝ × ℝ | ∀ k, 0 < sideFn t k y} = ⋂ k, {y | 0 < sideFn t k y} := by
    ext y
    simp
  rw [h1]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_sideFn t k)

theorem vertex_mem_triangle (t : Fin 3 → ℝ × ℝ) (k : Fin 3) : t k ∈ triangle t :=
  subset_convexHull ℝ _ (Set.mem_range_self k)

theorem segment_subset_triangle (t : Fin 3 → ℝ × ℝ) (j k : Fin 3) :
    segment ℝ (t j) (t k) ⊆ triangle t :=
  (convex_convexHull ℝ _).segment_subset (vertex_mem_triangle t j) (vertex_mem_triangle t k)

/-- The side function vanishes on its side. -/
theorem sideFn_eq_zero_of_mem_segment (t : Fin 3 → ℝ × ℝ) (k : Fin 3) {y : ℝ × ℝ}
    (hy : y ∈ segment ℝ (t (k + 1)) (t (k + 2))) : sideFn t k y = 0 := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hy
  rw [sideFn_convex_comb t k _ _ hab, sideFn_vertex, sideFn_vertex]
  have h1 : ¬ k + 1 = k := by fin_cases k <;> decide
  have h2 : ¬ k + 2 = k := by fin_cases k <;> decide
  simp [h1, h2]

theorem mem_openSegment_of_weights {p q x : ℝ × ℝ} {α β D : ℝ} (hD : 0 < D) (hα : 0 < α)
    (hβ : 0 < β) (hsum : α + β = D) (hx : α • p + β • q = D • x) : x ∈ openSegment ℝ p q := by
  refine ⟨α / D, β / D, div_pos hα hD, div_pos hβ hD, ?_, ?_⟩
  · rw [← add_div, hsum, div_self hD.ne']
  · rw [div_eq_inv_mul, div_eq_inv_mul, ← smul_smul, ← smul_smul, ← smul_add, hx,
      inv_smul_smul₀ hD.ne']

/-- A point of the line through a side at which the other two side functions are positive lies
in the relative interior of that side. -/
theorem mem_openSegment_of_sideFn {t : Fin 3 → ℝ × ℝ} (hD : 0 < det3 t) {k₀ : Fin 3}
    {x : ℝ × ℝ} (h0 : sideFn t k₀ x = 0) (hpos : ∀ k, k ≠ k₀ → 0 < sideFn t k x) :
    x ∈ openSegment ℝ (t (k₀ + 1)) (t (k₀ + 2)) := by
  have hs := sum_sideFn t x
  have hv := sum_sideFn_smul t x
  rw [Fin.sum_univ_three] at hs hv
  have h3 : k₀ = 0 ∨ k₀ = 1 ∨ k₀ = 2 := by fin_cases k₀ <;> simp
  rcases h3 with rfl | rfl | rfl
  · rw [h0] at hs hv
    change x ∈ openSegment ℝ (t 1) (t 2)
    refine mem_openSegment_of_weights hD (hpos 1 (by decide)) (hpos 2 (by decide)) ?_ ?_
    · linarith
    · rw [← hv, zero_smul, zero_add]
  · rw [h0] at hs hv
    change x ∈ openSegment ℝ (t 2) (t 0)
    refine mem_openSegment_of_weights hD (hpos 2 (by decide)) (hpos 0 (by decide)) ?_ ?_
    · linarith
    · rw [← hv, zero_smul, add_zero]
      exact add_comm _ _
  · rw [h0] at hs hv
    change x ∈ openSegment ℝ (t 0) (t 1)
    refine mem_openSegment_of_weights hD (hpos 0 (by decide)) (hpos 1 (by decide)) ?_ ?_
    · linarith
    · rw [← hv, zero_smul, add_zero]

end SteinEquidissection
