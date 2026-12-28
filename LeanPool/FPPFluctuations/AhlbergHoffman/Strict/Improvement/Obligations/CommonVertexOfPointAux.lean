/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonVertexOfPointAuxBasic

/-!
# Tracking at a vertex occurrence (helper for `commonVertex_of_commonPoint`)

For a road geometry `g` with `r = s / 1000`: the frame coordinates are recovered from the `(A, B)`
coordinates by
`x̂₀ = ξ₁ + s ξ₂`, `x̂₁ = s ξ₁ + ξ₂` (`frame_apply_zero`, `frame_apply_one`), and the `(A, B)`
coordinates of a vector
are at most `(4/3)` times its oblique norm (`abCoord_le`). A vertex occurrence of a tracked road
within `K_lat / n ≤ r`
of a point whose `(A, B)` coordinates are within `2r` of `o` has nominal parameter within `6r` of
the crossing
value (`clock_bound_A`, `clock_bound_B`).
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

open AhlbergHoffman

variable {μ : PlaneNorm} {f : FlatFace μ}

theorem s_pos' (g : RoadGeometry f) : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos

theorem s_lt' (g : RoadGeometry f) : (g.s : ℝ) < 1 / 4 := by
  have h := (Rat.cast_lt (K := ℝ)).2 g.s_lt
  push_cast at h
  exact h

theorem abCoord_zero (g : RoadGeometry f) (y : Plane) :
    abCoord g y 0 = (g.frame y 0 - (g.s : ℝ) * g.frame y 1) / (1 - (g.s : ℝ) ^ 2) := rfl

theorem abCoord_one (g : RoadGeometry f) (y : Plane) :
    abCoord g y 1 = (g.frame y 1 - (g.s : ℝ) * g.frame y 0) / (1 - (g.s : ℝ) ^ 2) := rfl

/-- The frame coordinates of the direction `A`. -/
theorem frame_directionA (g : RoadGeometry f) : g.frame (directionA g) = ![1, (g.s : ℝ)] := by
  ext i
  fin_cases i <;> simp [directionA, frameV, frameW]

/-- The frame coordinates of the direction `B`. -/
theorem frame_directionB (g : RoadGeometry f) : g.frame (directionB g) = ![(g.s : ℝ), 1] := by
  ext i
  fin_cases i <;> simp [directionB, frameV, frameW]

theorem one_sub_sq_pos (g : RoadGeometry f) : 0 < 1 - (g.s : ℝ) ^ 2 := by
  have := s_pos' g
  have := s_lt' g
  nlinarith

/-- The first frame coordinate in terms of the `(A, B)` coordinates. -/
theorem frame_apply_zero (g : RoadGeometry f) (y : Plane) :
    g.frame y 0 = abCoord g y 0 + (g.s : ℝ) * abCoord g y 1 := by
  have := (one_sub_sq_pos g).ne'
  rw [abCoord_zero, abCoord_one]
  field_simp
  ring

/-- The second frame coordinate in terms of the `(A, B)` coordinates. -/
theorem frame_apply_one (g : RoadGeometry f) (y : Plane) :
    g.frame y 1 = (g.s : ℝ) * abCoord g y 0 + abCoord g y 1 := by
  have := (one_sub_sq_pos g).ne'
  rw [abCoord_zero, abCoord_one]
  field_simp
  ring

/-- The `(A, B)` coordinates are additive. -/
theorem abCoord_add (g : RoadGeometry f) (y w : Plane) (i : Fin 2) :
    abCoord g (y + w) i = abCoord g y i + abCoord g w i := by
  fin_cases i <;> simp [abCoord] <;> ring

/-- The `(A, B)` coordinates of a vector are at most `4/3` times its oblique norm. -/
theorem abCoord_le (g : RoadGeometry f) (w : Plane) (i : Fin 2) :
    |abCoord g w i| ≤ 4 / 3 * ‖g.frame w‖ := by
  have hs0 := s_pos' g
  have hs1 := s_lt' g
  have hden := one_sub_sq_pos g
  have h0 : |g.frame w 0| ≤ ‖g.frame w‖ := by simpa using norm_le_pi_norm (g.frame w) 0
  have h1 : |g.frame w 1| ≤ ‖g.frame w‖ := by simpa using norm_le_pi_norm (g.frame w) 1
  set m := ‖g.frame w‖ with hm
  have hm0 : 0 ≤ m := norm_nonneg _
  rw [abs_le] at h0 h1
  have hkey : 0 ≤ m * (1 + g.s) * (1 / 3 - 4 * g.s / 3) := by
    apply mul_nonneg (mul_nonneg hm0 (by linarith)) (by linarith)
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [abCoord_zero, abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 hs0.le, mul_le_mul_of_nonneg_left
      h1.2 hs0.le]
  · rw [abCoord_one, abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h0.1 hs0.le, mul_le_mul_of_nonneg_left
      h0.2 hs0.le]

/-- Clock bound along the direction `A`: if `y` has `(A, B)` coordinates at most `M` and is within
`r` of
`c • A` in the oblique norm, then `|c| ≤ (1 + s) M + r`. -/
theorem clock_core_A (g : RoadGeometry f) (y : Plane) (c M r : ℝ) (hy : ∀ i, |abCoord g y i| ≤ M)
    (h : ‖g.frame (y - c • directionA g)‖ ≤ r) : |c| ≤ (1 + (g.s : ℝ)) * M + r := by
  have hs0 := s_pos' g
  have h0 : |g.frame (y - c • directionA g) 0| ≤ r := by
    simpa using (norm_le_pi_norm (g.frame (y - c • directionA g)) 0).trans h
  rw [map_sub, map_smul, frame_directionA] at h0
  simp only [Pi.sub_apply, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one] at h0
  rw [frame_apply_zero] at h0
  have h1 := abs_le.mp (hy 0)
  have h2 := abs_le.mp (hy 1)
  rw [abs_le] at h0 ⊢
  constructor <;>
  nlinarith [mul_le_mul_of_nonneg_left h2.1 hs0.le, mul_le_mul_of_nonneg_left h2.2 hs0.le]

/-- Clock bound along the direction `B`. -/
theorem clock_core_B (g : RoadGeometry f) (y : Plane) (c M r : ℝ) (hy : ∀ i, |abCoord g y i| ≤ M)
    (h : ‖g.frame (y - c • directionB g)‖ ≤ r) : |c| ≤ (1 + (g.s : ℝ)) * M + r := by
  have hs0 := s_pos' g
  have h0 : |g.frame (y - c • directionB g) 1| ≤ r := by
    simpa using (norm_le_pi_norm (g.frame (y - c • directionB g)) 1).trans h
  rw [map_sub, map_smul, frame_directionB] at h0
  simp only [Pi.sub_apply, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul,
    mul_one] at h0
  rw [frame_apply_one] at h0
  have h1 := abs_le.mp (hy 0)
  have h2 := abs_le.mp (hy 1)
  rw [abs_le] at h0 ⊢
  constructor <;>
  nlinarith [mul_le_mul_of_nonneg_left h1.1 hs0.le, mul_le_mul_of_nonneg_left h1.2 hs0.le]

/-- A vertex occurrence on the edge of `p` through `walkPoint p u` has `(A, B)` coordinates
(relative to `o`, at
scale `1 / n`) within `2r + (4/3) r` when the point itself is within `2r` and `n ≥ K_lat / r`. -/
theorem vertex_abCoord_le (g : RoadGeometry f) (n : ℕ+) (hn : latticeConstant g / ((g.s : ℝ) / 1000)
≤ (n : ℝ))
    (p : ParametrizedWalk) (o : Plane) (u : ℝ)
    (hclose : ∀ i : Fin 2, |abCoord g ((1 / (n : ℝ)) • walkPoint p u - o) i| ≤ 2 * ((g.s : ℝ) /
    1000))
    (k : ℤ) (hk : k = ⌊u⌋ ∨ k = ⌊u⌋ + 1) (i : Fin 2) :
    |abCoord g ((1 / (n : ℝ)) • toPlane (p.val.1 k) - o) i| ≤
      2 * ((g.s : ℝ) / 1000) + 4 / 3 * ((g.s : ℝ) / 1000) := by
  have hr : 0 < (g.s : ℝ) / 1000 := by have := s_pos' g; positivity
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hK : latticeConstant g ≤ (n : ℝ) * ((g.s : ℝ) / 1000) := by
    rwa [div_le_iff₀ hr] at hn
  have hv : p.val.1 k = p.val.1 ⌊u⌋ ∨ p.val.1 k = p.val.1 (⌊u⌋ + 1) := by
    rcases hk with rfl | rfl <;> simp
  have hnorm := vertex_norm_le g (p.property.1 ⌊u⌋) (walkPoint_mem_segment p u) hv
  have hw :
      ‖g.frame ((1 / (n : ℝ)) • (toPlane (p.val.1 k) - walkPoint p u))‖ ≤ (g.s : ℝ) / 1000 := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc 1 / (n : ℝ) * ‖g.frame (toPlane (p.val.1 k) - walkPoint p u)‖
        ≤ 1 / (n : ℝ) * ((n : ℝ) * ((g.s : ℝ) / 1000)) :=
          mul_le_mul_of_nonneg_left (hnorm.trans hK) (by positivity)
      _ = (g.s : ℝ) / 1000 := by field_simp
  have hsplit : (1 / (n : ℝ)) • toPlane (p.val.1 k) - o =
      ((1 / (n : ℝ)) • walkPoint p u - o) + (1 / (n : ℝ)) • (toPlane (p.val.1 k) - walkPoint p u) :=
      by
    module
  rw [hsplit, abCoord_add]
  have := abCoord_le g ((1 / (n : ℝ)) • (toPlane (p.val.1 k) - walkPoint p u)) i
  have := hclose i
  have : 4 / 3 * ‖g.frame ((1 / (n : ℝ)) • (toPlane (p.val.1 k) - walkPoint p u))‖ ≤
      4 / 3 * ((g.s : ℝ) / 1000) := by linarith
  calc _ ≤ |abCoord g ((1 / (n : ℝ)) • walkPoint p u - o) i| +
        |abCoord g ((1 / (n : ℝ)) • (toPlane (p.val.1 k) - walkPoint p u)) i| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- A vertex occurrence of the `A`-road on the edge through the common point has nominal parameter
within `6r`
of the crossing value `tA`. -/
theorem clock_bound_A (g : RoadGeometry f) (n : ℕ+) (hn : latticeConstant g / ((g.s : ℝ) / 1000) ≤
(n : ℝ))
    (p : ParametrizedWalk) (zA : ℤ × ℤ) (tA : ℝ) (o : Plane)
    (hoA : o = (1 / (n : ℝ)) • toPlane zA + tA • directionA g)
    (hp : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint p u - (1 / (n : ℝ)) • toPlane zA -
      p.val.2 u • directionA g)‖ ≤ (g.s : ℝ) / 1000)
    (u : ℝ)
    (hclose : ∀ i : Fin 2, |abCoord g ((1 / (n : ℝ)) • walkPoint p u - o) i| ≤ 2 * ((g.s : ℝ) /
    1000))
    (k : ℤ) (hk : k = ⌊u⌋ ∨ k = ⌊u⌋ + 1) : |p.val.2 k - tA| ≤ 6 * ((g.s : ℝ) / 1000) := by
  have hr : 0 < (g.s : ℝ) / 1000 := by have := s_pos' g; positivity
  have hcoord := vertex_abCoord_le g n hn p o u hclose k hk
  have e : ((1 / (n : ℝ)) • toPlane (p.val.1 k) - o) - (p.val.2 k - tA) • directionA g =
      (1 / (n : ℝ)) • walkPoint p (k : ℝ) - (1 / (n : ℝ)) • toPlane zA - p.val.2 k • directionA g :=
      by
    rw [walkPoint_intCast, hoA]
    module
  have hA := hp (k : ℝ)
  rw [← e] at hA
  have := clock_core_A g _ (p.val.2 k - tA) _ _ hcoord hA
  nlinarith [mul_pos (sub_pos.2 (s_lt' g)) hr]

/-- A vertex occurrence of the `B`-road on the edge through the common point has nominal parameter
within `6r`
of the crossing value `tB`. -/
theorem clock_bound_B (g : RoadGeometry f) (n : ℕ+) (hn : latticeConstant g / ((g.s : ℝ) / 1000) ≤
(n : ℝ))
    (p : ParametrizedWalk) (zB : ℤ × ℤ) (tB : ℝ) (o : Plane)
    (hoB : o = (1 / (n : ℝ)) • toPlane zB + tB • directionB g)
    (hp : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint p u - (1 / (n : ℝ)) • toPlane zB -
      p.val.2 u • directionB g)‖ ≤ (g.s : ℝ) / 1000)
    (u : ℝ)
    (hclose : ∀ i : Fin 2, |abCoord g ((1 / (n : ℝ)) • walkPoint p u - o) i| ≤ 2 * ((g.s : ℝ) /
    1000))
    (k : ℤ) (hk : k = ⌊u⌋ ∨ k = ⌊u⌋ + 1) : |p.val.2 k - tB| ≤ 6 * ((g.s : ℝ) / 1000) := by
  have hr : 0 < (g.s : ℝ) / 1000 := by have := s_pos' g; positivity
  have hcoord := vertex_abCoord_le g n hn p o u hclose k hk
  have e : ((1 / (n : ℝ)) • toPlane (p.val.1 k) - o) - (p.val.2 k - tB) • directionB g =
      (1 / (n : ℝ)) • walkPoint p (k : ℝ) - (1 / (n : ℝ)) • toPlane zB - p.val.2 k • directionB g :=
      by
    rw [walkPoint_intCast, hoB]
    module
  have hB := hp (k : ℝ)
  rw [← e] at hB
  have := clock_core_B g _ (p.val.2 k - tB) _ _ hcoord hB
  nlinarith [mul_pos (sub_pos.2 (s_lt' g)) hr]

/-- A common point of two tracked polygonal roads yields a common vertex with nominal parameters
within `6r`.
-/
theorem commonVertex_aux (g : RoadGeometry f) (n : ℕ+)
    (hn : latticeConstant g / ((g.s : ℝ) / 1000) ≤ (n : ℝ))
    (p p' : ParametrizedWalk) (zA zB : ℤ × ℤ) (tA tB : ℝ) (o : Plane)
    (hoA : o = (1 / (n : ℝ)) • toPlane zA + tA • directionA g)
    (hoB : o = (1 / (n : ℝ)) • toPlane zB + tB • directionB g)
    (hp : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint p u - (1 / (n : ℝ)) • toPlane zA -
      p.val.2 u • directionA g)‖ ≤ (g.s : ℝ) / 1000)
    (hp' : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint p' u - (1 / (n : ℝ)) • toPlane zB -
      p'.val.2 u • directionB g)‖ ≤ (g.s : ℝ) / 1000)
    (u u' : ℝ) (hu : walkPoint p u = walkPoint p' u')
    (hclose : ∀ i : Fin 2, |abCoord g ((1 / (n : ℝ)) • walkPoint p u - o) i| ≤ 2 * ((g.s : ℝ) /
    1000)) :
    ∃ kA kB : ℤ, p'.val.1 kB = p.val.1 kA ∧ |p.val.2 kA - tA| ≤ 6 * ((g.s : ℝ) / 1000) ∧
      |p'.val.2 kB - tB| ≤ 6 * ((g.s : ℝ) / 1000) := by
  have hseg' :
      walkPoint p u ∈ segment ℝ (toPlane (p'.val.1 ⌊u'⌋)) (toPlane (p'.val.1 (⌊u'⌋ + 1))) := by
    rw [hu]
    exact walkPoint_mem_segment p' u'
  have hclose' : ∀ i : Fin 2, |abCoord g ((1 / (n : ℝ)) • walkPoint p' u' - o) i| ≤
      2 * ((g.s : ℝ) / 1000) := by
    rw [← hu]
    exact hclose
  have hA := fun k hk => clock_bound_A g n hn p zA tA o hoA hp u hclose k hk
  have hB := fun k hk => clock_bound_B g n hn p' zB tB o hoB hp' u' hclose' k hk
  rcases exists_common_vertex (p.property.1 ⌊u⌋) (p'.property.1 ⌊u'⌋)
    (walkPoint_mem_segment p u) hseg' with h | h | h | h
  · exact ⟨⌊u⌋, ⌊u'⌋, h.symm, hA _ (Or.inl rfl), hB _ (Or.inl rfl)⟩
  · exact ⟨⌊u⌋, ⌊u'⌋ + 1, h.symm, hA _ (Or.inl rfl), hB _ (Or.inr rfl)⟩
  · exact ⟨⌊u⌋ + 1, ⌊u'⌋, h.symm, hA _ (Or.inr rfl), hB _ (Or.inl rfl)⟩
  · exact ⟨⌊u⌋ + 1, ⌊u'⌋ + 1, h.symm, hA _ (Or.inr rfl), hB _ (Or.inr rfl)⟩

end AhlbergHoffman.Strict.Improvement
