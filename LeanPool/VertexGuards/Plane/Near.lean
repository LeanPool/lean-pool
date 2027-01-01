/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Wind

/-! # The choice of the next triangle

Only inequalities. Let `v w u` be a triangle that contains the points `p y`, for `y` in `Y`. Seen
from `w`, take the point `z` with the smallest angle from the side `w v`, and of several the one
nearest to `w`. Then the triangle `v w z` contains no other point of `Y`, and all of `Y` lies on or
beyond the line `w z`. -/

@[expose] public section

open Filter Topology

namespace VertexGuards

variable {ι : Type*}

theorem exists_near (p : ι → Pt) {v w u : Pt} (hD : 0 < ccw v w u) (Y : Finset ι) (hY : Y.Nonempty)
    (hin : ∀ y ∈ Y, p y ∈ CTri v w u ∧ 0 < ccw v w (p y)) :
    ∃ z ∈ Y, ∀ y ∈ Y, ccw w (p z) (p y) ≤ 0 ∧ (p y ∈ CTri v w (p z) → p y = p z) := by
  -- first the largest `B / A`, `A` = distance from `v w`, `B` = distance from `w u`
  let A : ι → ℝ := fun y => ccw v w (p y)
  let B : ι → ℝ := fun y => ccw w u (p y)
  obtain ⟨z0, hz0, h0⟩ := Y.exists_max_image (fun y => B y / A y) hY
  obtain ⟨z, hz, h1⟩ := (Y.filter fun y => B y / A y = B z0 / A z0).exists_min_image A
    ⟨z0, Finset.mem_filter.2 ⟨hz0, rfl⟩⟩
  rw [Finset.mem_filter] at hz
  have key : ∀ y, ccw v w u * ccw w (p z) (p y) = A z * B y - A y * B z := by
    intro y; simp only [A, B, ccw]; ring
  have hle : ∀ y ∈ Y, B y / A y ≤ B z / A z := fun y hy => by rw [hz.2]; exact h0 y hy
  refine ⟨z, hz.1, fun y hy => ?_⟩
  have hAz : 0 < A z := (hin z hz.1).2
  have hAy : 0 < A y := (hin y hy).2
  have h2 : ccw w (p z) (p y) ≤ 0 := by
    have h3 := hle y hy
    rw [div_le_div_iff₀ hAy hAz] at h3
    have h4 := key y
    by_contra h5
    nlinarith [mul_pos hD (not_le.1 h5)]
  refine ⟨h2, fun hy' => ?_⟩
  have h3 : ccw w (p z) (p y) = 0 := le_antisymm h2 hy'.2.1
  have h4 : p y ∈ segment ℝ w (p z) := by
    refine mem_side (r := v) (by rw [ccw_rot]; exact hAz) (by rw [cTri_rot]; exact hy') h3
  obtain ⟨s, t, hs, ht, hst, e⟩ := h4
  have h5 : A y = t * A z := by
    simp only [A]; rw [← e, ccw_combo _ _ _ _ hst]; simp
  have h6 : A z ≤ A y := by
    refine h1 y (Finset.mem_filter.2 ⟨hy, ?_⟩)
    have h7 := key y
    rw [h3, mul_zero] at h7
    rw [← hz.2, div_eq_div_iff hAy.ne' hAz.ne']; linarith
  have h8 : t = 1 := by nlinarith
  have h9 : s = 0 := by linarith
  rw [← e, h8, h9]; simp

/-- a segment from the inside of a triangle to a point outside meets a side -/
theorem exists_exit {p q r x y : Pt} (hx : InTri p q r x) (hy : y ∉ CTri p q r) :
    ∃ z ∈ openSegment ℝ x y, z ∈ segment ℝ p q ∨ z ∈ segment ℝ q r ∨ z ∈ segment ℝ r p := by
  have hD := hx.area
  by_contra h
  push Not at h
  have h1 : segment ℝ x y ⊆ {x | InTri p q r x} ∪ (CTri p q r)ᶜ := by
    intro z hz
    by_cases hz' : z ∈ CTri p q r
    · by_cases hx' : z = x
      · left; rw [hx']; exact hx
      by_cases hy' : z = y
      · right; rw [hy']; exact hy
      have h2 := h z (mem_openSegment_of_ne_left_right (Ne.symm hx') (Ne.symm hy') hz)
      exact .inl (inTri_of_cTri hD hz' h2.1 h2.2.1 h2.2.2)
    · exact .inr hz'
  obtain ⟨z, _, h2, h3⟩ := (convex_segment x y).isPreconnected _ _ (isOpen_inTri p q r)
    (isClosed_cTri p q r).isOpen_compl h1 ⟨x, left_mem_segment ℝ x y, hx⟩
    ⟨y, right_mem_segment ℝ x y, hy⟩
  exact h3 (InTri.cTri h2)

end VertexGuards
