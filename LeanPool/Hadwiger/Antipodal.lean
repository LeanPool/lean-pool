/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/

/- Lean Pool moved this file from lean-hadwiger and ported it to its pinned Mathlib. -/
module

public import LeanPool.Hadwiger.Geometry.Metric.Projection
public import Mathlib.Tactic.TypeStar

/-!
# Opposite supporting hyperplanes

The location of a difference in the difference body determines whether two translates
overlap in their interiors. Boundary differences give opposite supporting hyperplanes.
-/

open Set ConvexGeom
open scoped Pointwise

namespace Hadwiger

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Each ordered pair of distinct points lies on distinct opposite supporting hyperplanes. -/
@[expose]
def IsAntipodal (S : Set E) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ∃ ℓ : E →L[ℝ] ℝ, ℓ x < ℓ y ∧ ∀ z ∈ S, ℓ x ≤ ℓ z ∧ ℓ z ≤ ℓ y

/-- An interior difference of a full-dimensional convex set is a difference of interior points. -/
theorem interior_sub_self_subset {B : Set E} (hB : Convex ℝ B) (hInt : (interior B).Nonempty) :
    interior (B - B) ⊆ interior B - interior B := by
  intro z hz
  obtain ⟨p, hp⟩ := hInt
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  let t := ε / (‖z‖ + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : 1 < 1 + t := by linarith
  have htpos : 0 < 1 + t := zero_lt_one.trans ht'
  have hz' : (1 + t) • z ∈ B - B := by
    apply interior_subset (hBall ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.le]
    calc
      t * ‖z‖ < t * (‖z‖ + 1) := by gcongr; linarith
      _ = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_sub.mp hz'
  let r := (1 + t)⁻¹
  have hr : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr htpos, inv_lt_one_of_one_lt₀ ht'⟩
  have hpa (y : E) (hy : y ∈ B) :
      r • y + (1 - r) • p ∈ interior B :=
    hB.combo_self_interior_mem_interior hy hp hr.1.le (sub_pos.mpr hr.2) (by ring)
  refine Set.mem_sub.mpr ⟨_, hpa a ha, _, hpa b hb, ?_⟩
  calc
    (r • a + (1 - r) • p) - (r • b + (1 - r) • p) = r • (a - b) := by
      rw [smul_sub]
      abel
    _ = z := by rw [hab, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]

variable [FiniteDimensional ℝ E]

/-- If the difference of two points is on the boundary of the difference body, the
two points lie on distinct opposite supporting hyperplanes. -/
theorem exists_opposite_support {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (hdiff : x - y ∉ interior ((K : Set E) - (K : Set E))) :
    ∃ ℓ : E →L[ℝ] ℝ, ℓ y < ℓ x ∧ ∀ z ∈ K, ℓ y ≤ ℓ z ∧ ℓ z ≤ ℓ x := by
  let B : Set E := K
  let D : ConvexBody E := ⟨B - B, K.convex.sub K.convex, by
    rw [sub_eq_add_neg]
    exact K.isCompact.add K.isCompact.neg, K.nonempty.sub K.nonempty⟩
  have hzD : x - y ∈ (D : Set E) := Set.mem_sub.mpr ⟨x, hx, y, hy, rfl⟩
  obtain ⟨u, hu, hNormal⟩ :=
    exists_supporting_normal_of_mem_frontier D ⟨subset_closure hzD, hdiff⟩
  let ℓ := innerSL ℝ u
  have hMax (z : E) (hz : z ∈ (D : Set E)) : ℓ z ≤ ℓ (x - y) := by
    have hh := hNormal z hz
    change inner ℝ (z - (x - y)) u ≤ 0 at hh
    change inner ℝ u z ≤ inner ℝ u (x - y)
    rw [← real_inner_comm u z, ← real_inner_comm u (x - y)]
    exact sub_nonpos.mp (by simpa only [inner_sub_left] using hh)
  have hRange (z : E) (hz : z ∈ K) : ℓ y ≤ ℓ z ∧ ℓ z ≤ ℓ x := by
    have hl := hMax (x - z) (Set.mem_sub.mpr ⟨x, hx, z, hz, rfl⟩)
    have hr := hMax (z - y) (Set.mem_sub.mpr ⟨z, hz, y, hy, rfl⟩)
    simp only [map_sub] at hl hr
    exact ⟨by linarith, by linarith⟩
  obtain ⟨p, hp⟩ := hK
  obtain ⟨r, hr, hR⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hp' : p + (r / 2) • u ∈ K := interior_subset (hR (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (half_pos hr).le, hu, mul_one]
    exact half_lt_self hr))
  have hℓu : ℓ u = 1 := by
    change inner ℝ u u = 1
    rw [inner_self_eq_norm_sq_to_K, hu]
    norm_num
  have hIncrease : ℓ (p + (r / 2) • u) = ℓ p + r / 2 := by
    rw [map_add, map_smul, hℓu, smul_eq_mul, mul_one]
  refine ⟨ℓ, ?_, hRange⟩
  linarith [(hRange p (interior_subset hp)).1, (hRange _ hp').2]

/-- For a point in the convex hull, some member of the generating set has an interior
difference from it. A positive barycentric weight rules out opposite supports. -/
theorem exists_interior_difference_of_mem_convexHull {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) {S : Set E} (hS : S ⊆ (K : Set E)) {x : E}
    (hx : x ∈ convexHull ℝ S) :
    ∃ y ∈ S, x - y ∈ interior ((K : Set E) - (K : Set E)) := by
  classical
  by_contra hn
  have hxK := convexHull_min hS K.convex hx
  obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have hPos : ∃ i, 0 < w i := by
    by_contra hAll
    have hZero (i : ι) : w i = 0 :=
      le_antisymm (not_lt.mp fun hi => hAll ⟨i, hi⟩) (hw₀ i)
    simp [hZero] at hw₁
  obtain ⟨i, hi⟩ := hPos
  have hNo : x - z i ∉ interior ((K : Set E) - (K : Set E)) :=
    fun h => hn ⟨z i, hz i, h⟩
  obtain ⟨ℓ, hlt, hRange⟩ := exists_opposite_support hK hxK (hS (hz i)) hNo
  have hsum' : ∑ j, w j * ℓ (z j) = ℓ x := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg ℓ hsum
  have hsum'' : ∑ j, w j * ℓ x = ℓ x := by rw [← Finset.sum_mul, hw₁, one_mul]
  have h := Finset.sum_lt_sum
    (fun j (_ : j ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hRange _ (hS (hz j))).2 (hw₀ j))
    ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt hi⟩
  rw [hsum', hsum''] at h
  exact (lt_irrefl _) h

end

end Hadwiger
