/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Modified for Lean Pool. The port updates the imports and module layout for Lean 4.36. -/

module

public import LeanPool.SteinEquidissection.LineSum
public import LeanPool.SteinEquidissection.Specialization

/-!
# Stein's equidissection conjecture

This file proves the parity conclusion of Krachun's Theorem 2 for `BalancedPolygon`. The
formal predicate extends Stein's simply connected special polygons to balanced regions with
holes or multiple components.

Given an equidissection of a balanced polygon, orient all triangles counterclockwise. By
`sum_sides_parallel_eq_zero` the side vectors of the triangles parallel to any given direction
sum to zero, and all triangles have the same doubled signed area. The parity statement
`even_of_balanced_sides_real` then shows that the number of triangles is even.
-/

@[expose] public section

namespace SteinEquidissection

theorem triangleArea_eq (t : Fin 3 → ℝ × ℝ) : triangleArea t = |det3 t| / 2 := rfl

/-- The triangle with the vertices `t 1` and `t 2` interchanged. -/
def flipTri (t : Fin 3 → ℝ × ℝ) : Fin 3 → ℝ × ℝ :=
  t ∘ Equiv.swap 1 2

theorem det3_flipTri (t : Fin 3 → ℝ × ℝ) : det3 (flipTri t) = -det3 t := by
  have h0 : flipTri t 0 = t 0 := rfl
  have h1 : flipTri t 1 = t 2 := rfl
  have h2 : flipTri t 2 = t 1 := rfl
  simp only [det3, h0, h1, h2, areaForm, Prod.fst_sub, Prod.snd_sub]
  ring

theorem triangle_flipTri (t : Fin 3 → ℝ × ℝ) : triangle (flipTri t) = triangle t := by
  unfold triangle flipTri
  rw [(Equiv.swap (1 : Fin 3) 2).surjective.range_comp]

/-- Stein's conjecture for equidissections into positively oriented triangles. -/
theorem even_of_isEquidissection_of_pos {P : Set (ℝ × ℝ)} (hP : BalancedPolygon P) {n : ℕ}
    {T : Fin n → Fin 3 → ℝ × ℝ} (hT : IsEquidissection P T) (hpos : ∀ i, 0 < det3 (T i)) :
    Even n := by
  classical
  obtain ⟨-, m, a, b, hB, hbal⟩ := hP
  obtain ⟨-, harea_eq, hdisj, hunion⟩ := hT
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Even.zero
  set i₀ : Fin n := ⟨0, hn⟩ with hi₀
  set W : Fin n × Fin 3 → ℝ × ℝ := fun e => side (T e.1) e.2 with hW
  set cls : Fin n × Fin 3 → Finset (Fin n × Fin 3) := fun e =>
    Finset.univ.filter fun e' => areaForm (W e') (W e) = 0 with hclsdef
  have hW0 : ∀ e, W e ≠ 0 := fun e => side_ne_zero (hpos e.1).ne' e.2
  have hdet : ∀ i, det3 (T i) = det3 (T i₀) := by
    intro i
    have h1 := harea_eq i i₀
    rw [triangleArea_eq, triangleArea_eq, abs_of_pos (hpos i), abs_of_pos (hpos i₀)] at h1
    linarith
  have hstar : ∀ e₀, ∑ e with areaForm (W e) (W e₀) = 0, W e = 0 := fun e₀ =>
    sum_sides_parallel_eq_zero hB hbal hpos hdisj hunion (hW0 e₀)
  have hcls : ∀ e e', cls e = cls e' ↔ areaForm (W e) (W e') = 0 := by
    intro e e'
    constructor
    · intro h
      have hmem : e ∈ cls e := by
        simp only [hclsdef, Finset.mem_filter, Finset.mem_univ, true_and]
        exact areaForm_self _
      rw [h] at hmem
      simpa only [hclsdef, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
    · intro h
      ext e''
      simp only [hclsdef, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h1
        exact areaForm_eq_zero_of_parallel (hW0 e) h1 (by rw [areaForm_swap, h, neg_zero])
      · intro h1
        exact areaForm_eq_zero_of_parallel (hW0 e') h1 h
  refine even_of_balanced_sides_real W cls (det3 (T i₀)) (hpos i₀).ne' ?_ ?_ ?_ ?_
  · intro i
    exact sum_side (T i)
  · intro i
    rw [← hdet i]
    exact areaForm_side_zero_one (T i)
  · intro e e' h
    exact (hcls e e').1 h
  · intro c
    by_cases hc : ∃ e₀, cls e₀ = c
    · obtain ⟨e₀, rfl⟩ := hc
      rw [← hstar e₀]
      exact Finset.sum_congr (Finset.filter_congr fun e _ => hcls e e₀) fun _ _ => rfl
    · rw [not_exists] at hc
      refine Finset.sum_eq_zero fun e he => ?_
      exact absurd (Finset.mem_filter.1 he).2 (hc e)

/-- The parity conclusion of **Stein's equidissection conjecture** (Krachun, Theorem 2).
An equidissection of a balanced polygonal region uses an even number of triangles. The region
may have holes or multiple components, extending Stein's original simply connected case. -/
theorem stein_equidissection_proved {P : Set (ℝ × ℝ)} (hP : BalancedPolygon P) {n : ℕ}
    (T : Fin n → Fin 3 → ℝ × ℝ) (hT : IsEquidissection P T) : Even n := by
  classical
  obtain ⟨harea_pos, harea_eq, hdisj, hunion⟩ := hT
  have hdet0 : ∀ i, det3 (T i) ≠ 0 := by
    intro i h0
    have h1 := harea_pos i
    rw [triangleArea_eq, h0] at h1
    simp at h1
  set T' : Fin n → Fin 3 → ℝ × ℝ := fun i => if 0 < det3 (T i) then T i else flipTri (T i)
    with hT'
  have hT'tri : ∀ i, triangle (T' i) = triangle (T i) := by
    intro i
    simp only [hT']
    split_ifs
    · rfl
    · exact triangle_flipTri _
  have hT'det : ∀ i, 0 < det3 (T' i) := by
    intro i
    simp only [hT']
    split_ifs with h
    · exact h
    · rw [det3_flipTri]
      exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) (hdet0 i))
  have hT'area : ∀ i, triangleArea (T' i) = triangleArea (T i) := by
    intro i
    simp only [hT']
    split_ifs
    · rfl
    · rw [triangleArea_eq, triangleArea_eq, det3_flipTri, abs_neg]
  refine even_of_isEquidissection_of_pos hP (T := T') ⟨?_, ?_, ?_, ?_⟩ hT'det
  · intro i
    rw [hT'area]
    exact harea_pos i
  · intro i j
    rw [hT'area, hT'area]
    exact harea_eq i j
  · intro i j hij
    rw [hT'tri, hT'tri]
    exact hdisj i j hij
  · simp only [hT'tri]
    exact hunion

end SteinEquidissection
