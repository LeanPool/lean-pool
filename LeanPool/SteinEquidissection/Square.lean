/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Modified for Lean Pool. The port updates the imports and module layout for Lean 4.36. -/

module

public import LeanPool.SteinEquidissection.Main

/-!
# Monsky's theorem

The unit square `[0, 1] × [0, 1]` is a balanced polygon in the sense of
`SteinEquidissection.BalancedPolygon`: its boundary consists of the four sides, oriented
counterclockwise, and opposite sides are opposite vectors (`balancedPolygon_unitSquare`).
Monsky's theorem, that the square cannot be dissected into an odd number of triangles of equal
area, is therefore a special case of Stein's conjecture (`monsky_square_proved`).
-/

@[expose] public section

namespace SteinEquidissection

/-- The initial points of the sides of the unit square, in counterclockwise order. -/
def sqA : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 0), (1, 1), (0, 1)]

/-- The end points of the sides of the unit square, in counterclockwise order. -/
def sqB : Fin 4 → ℝ × ℝ := ![(1, 0), (1, 1), (0, 1), (0, 0)]

/-- The linear function vanishing on the line through the `j`-th side of the unit square. -/
def sqFn (j : Fin 4) (x y : ℝ) : ℝ := ![y, x - 1, y - 1, x] j

theorem mem_segment_horiz {p q c x y : ℝ} :
    (x, y) ∈ segment ℝ ((p, c) : ℝ × ℝ) (q, c) ↔ x ∈ segment ℝ p q ∧ y = c := by
  rw [← Prod.image_mk_segment_left]
  constructor
  · rintro ⟨z, hz, h⟩
    rw [Prod.mk.injEq] at h
    exact ⟨h.1 ▸ hz, h.2.symm⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl⟩

theorem mem_segment_vert {c p q x y : ℝ} :
    (x, y) ∈ segment ℝ ((c, p) : ℝ × ℝ) (c, q) ↔ x = c ∧ y ∈ segment ℝ p q := by
  rw [← Prod.image_mk_segment_right]
  constructor
  · rintro ⟨z, hz, h⟩
    rw [Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2 ▸ hz⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨y, hy, rfl⟩

theorem segment_zero_one : segment ℝ (0 : ℝ) 1 = Set.Icc 0 1 := segment_eq_Icc zero_le_one

theorem segment_one_zero : segment ℝ (1 : ℝ) 0 = Set.Icc 0 1 := by
  rw [segment_symm, segment_zero_one]

/-- The points of the `j`-th side of the unit square. -/
theorem mem_sqSegment (j : Fin 4) (x y : ℝ) :
    (x, y) ∈ segment ℝ (sqA j) (sqB j) ↔
      sqFn j x y = 0 ∧ 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 := by
  fin_cases j
  · change (x, y) ∈ segment ℝ ((0, 0) : ℝ × ℝ) (1, 0) ↔ y = 0 ∧ 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1
    rw [mem_segment_horiz, segment_zero_one, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨rfl, h1, h2, le_rfl, zero_le_one⟩
    · rintro ⟨h0, h1, h2, -, -⟩
      exact ⟨⟨h1, h2⟩, h0⟩
  · change (x, y) ∈ segment ℝ ((1, 0) : ℝ × ℝ) (1, 1) ↔
      x - 1 = 0 ∧ 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1
    rw [mem_segment_vert, segment_zero_one, Set.mem_Icc]
    constructor
    · rintro ⟨rfl, h1, h2⟩
      exact ⟨sub_self 1, zero_le_one, le_rfl, h1, h2⟩
    · rintro ⟨h0, -, -, h1, h2⟩
      exact ⟨sub_eq_zero.1 h0, h1, h2⟩
  · change (x, y) ∈ segment ℝ ((1, 1) : ℝ × ℝ) (0, 1) ↔
      y - 1 = 0 ∧ 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1
    rw [mem_segment_horiz, segment_one_zero, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨sub_self 1, h1, h2, zero_le_one, le_rfl⟩
    · rintro ⟨h0, h1, h2, -, -⟩
      exact ⟨⟨h1, h2⟩, sub_eq_zero.1 h0⟩
  · change (x, y) ∈ segment ℝ ((0, 1) : ℝ × ℝ) (0, 0) ↔ x = 0 ∧ 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1
    rw [mem_segment_vert, segment_one_zero, Set.mem_Icc]
    constructor
    · rintro ⟨rfl, h1, h2⟩
      exact ⟨rfl, le_rfl, zero_le_one, h1, h2⟩
    · rintro ⟨h0, -, -, h1, h2⟩
      exact ⟨h0, h1, h2⟩

theorem mem_unitSquare (p : ℝ × ℝ) :
    p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc, and_assoc]

theorem frontier_unitSquare :
    frontier (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = ⋃ j, segment ℝ (sqA j) (sqB j) := by
  rw [frontier_prod_eq, closure_Icc, frontier_Icc zero_le_one]
  ext ⟨x, y⟩
  simp only [Set.mem_union, Set.mem_prod, Set.mem_Icc, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_iUnion, mem_sqSegment]
  constructor
  · rintro (⟨⟨hx0, hx1⟩, rfl | rfl⟩ | ⟨rfl | rfl, hy0, hy1⟩)
    · exact ⟨0, rfl, hx0, hx1, le_rfl, zero_le_one⟩
    · exact ⟨2, sub_self 1, hx0, hx1, zero_le_one, le_rfl⟩
    · exact ⟨3, rfl, le_rfl, zero_le_one, hy0, hy1⟩
    · exact ⟨1, sub_self 1, zero_le_one, le_rfl, hy0, hy1⟩
  · rintro ⟨j, h0, hx0, hx1, hy0, hy1⟩
    fin_cases j
    · exact Or.inl ⟨⟨hx0, hx1⟩, Or.inl h0⟩
    · exact Or.inr ⟨Or.inr (sub_eq_zero.1 h0), hy0, hy1⟩
    · exact Or.inl ⟨⟨hx0, hx1⟩, Or.inr (sub_eq_zero.1 h0)⟩
    · exact Or.inr ⟨Or.inl h0, hy0, hy1⟩

theorem fin_four_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  fin_cases j <;> simp

theorem sqA_ne_sqB (j : Fin 4) : sqA j ≠ sqB j := by
  rcases fin_four_cases j with rfl | rfl | rfl | rfl <;> simp [sqA, sqB]

theorem sqSegment_inter_subsingleton (i j : Fin 4) (hij : i ≠ j) :
    (segment ℝ (sqA i) (sqB i) ∩ segment ℝ (sqA j) (sqB j)).Subsingleton := by
  rintro ⟨x, y⟩ ⟨h1, h2⟩ ⟨x', y'⟩ ⟨h1', h2'⟩
  rw [mem_sqSegment] at h1 h2 h1' h2'
  obtain ⟨e1, -, -, -, -⟩ := h1
  obtain ⟨e2, -, -, -, -⟩ := h2
  obtain ⟨e1', -, -, -, -⟩ := h1'
  obtain ⟨e2', -, -, -, -⟩ := h2'
  rcases fin_four_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin_four_cases j with rfl | rfl | rfl | rfl <;>
    first
      | exact absurd rfl hij
      | (simp only [sqFn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
           at e1 e2 e1' e2'
         exact Prod.ext (by linarith) (by linarith))

theorem sq_left_right (j : Fin 4) (x : ℝ × ℝ) (hx : x ∈ openSegment ℝ (sqA j) (sqB j)) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε →
      x + t • leftNormal (sqB j - sqA j) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
        x - t • leftNormal (sqB j - sqA j) ∉ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hx
  refine ⟨1, one_pos, fun t ht0 ht1 => ?_⟩
  rw [mem_unitSquare, mem_unitSquare]
  rcases fin_four_cases j with rfl | rfl | rfl | rfl
  · have ha : sqA 0 = (0, 0) := rfl
    have hb : sqB 0 = (1, 0) := rfl
    simp only [ha, hb, leftNormal, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun h => ?_⟩
    obtain ⟨-, -, h3, -⟩ := h
    linarith
  · have ha : sqA 1 = (1, 0) := rfl
    have hb : sqB 1 = (1, 1) := rfl
    simp only [ha, hb, leftNormal, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun h => ?_⟩
    obtain ⟨-, h2, -, -⟩ := h
    linarith
  · have ha : sqA 2 = (1, 1) := rfl
    have hb : sqB 2 = (0, 1) := rfl
    simp only [ha, hb, leftNormal, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun h => ?_⟩
    obtain ⟨-, -, -, h4⟩ := h
    linarith
  · have ha : sqA 3 = (0, 1) := rfl
    have hb : sqB 3 = (0, 0) := rfl
    simp only [ha, hb, leftNormal, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun h => ?_⟩
    obtain ⟨h1, -, -, -⟩ := h
    linarith

theorem sq_balanced (u : ℝ × ℝ) :
    ∑ j with areaForm (sqB j - sqA j) u = 0, (sqB j - sqA j) = 0 := by
  have w0 : sqB 0 - sqA 0 = (1, 0) := by simp [sqA, sqB]
  have w1 : sqB 1 - sqA 1 = (0, 1) := by simp [sqA, sqB]
  have w2 : sqB 2 - sqA 2 = (-1, 0) := by simp [sqA, sqB]
  have w3 : sqB 3 - sqA 3 = (0, -1) := by simp [sqA, sqB]
  rw [Finset.sum_filter, Fin.sum_univ_four]
  simp only [w0, w1, w2, w3, areaForm]
  by_cases h1 : u.1 = 0 <;> by_cases h2 : u.2 = 0 <;> simp [h1, h2]

/-- The unit square is a balanced polygon. -/
theorem balancedPolygon_unitSquare :
    BalancedPolygon (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
  ⟨isCompact_Icc.prod isCompact_Icc, 4, sqA, sqB,
    ⟨sqA_ne_sqB, frontier_unitSquare, sqSegment_inter_subsingleton, sq_left_right⟩,
    fun u _ => sq_balanced u⟩

/-- **Monsky's theorem.** If the unit square is dissected into `n` triangles of equal area, then
`n` is even. -/
theorem monsky_square_proved {n : ℕ} (T : Fin n → Fin 3 → ℝ × ℝ)
    (hT : IsEquidissection (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) T) : Even n :=
  stein_equidissection_proved balancedPolygon_unitSquare T hT

end SteinEquidissection
