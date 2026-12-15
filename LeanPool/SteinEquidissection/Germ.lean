/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Modified for Lean Pool. The port updates the imports and module layout for Lean 4.36. -/

module

public import Mathlib.Topology.Order.DenselyOrdered
public import LeanPool.SteinEquidissection.Triangle

/-!
# Germs of plane sets along a ray

For a plane set `A`, a point `x` and a direction `ν`, `RayGerm A x ν` says that `x + τ ν ∈ A` for
all sufficiently small `τ > 0`. Fix a direction `u` with left normal `N`. For a point `x` of a
line in direction `u`, the difference of the indicators of `RayGerm A x N` and `RayGerm A x (-N)`
records whether `A` lies locally on the left only (`+1`), on the right only (`-1`), or on both or
neither side (`0`) of the line at `x`.

This file contains the basic facts about germs.

* The germ of a positively oriented triangle along a ray is determined by the signs of the three
  side functions at the origin of the ray and of their derivatives along the ray
  (`rayGerm_triangle_iff`); in particular a triangle contains a germ of a ray or misses a germ of
  it (`rayGerm_triangle_or_compl`), and a germ transversal to the sides lies in the interior
  (`rayGerm_interior_triangle`).
* For a set dissected into triangles with disjoint interiors, the indicator of the germ of the
  set along a transversal ray is the sum of the indicators of the germs of the triangles
  (`germ_iUnion_eq_sum`).
-/

@[expose] public section

namespace SteinEquidissection

open Filter Topology

/-- The set `A` contains `x + τ ν` for all sufficiently small `τ > 0`. -/
def RayGerm (A : Set (ℝ × ℝ)) (x ν : ℝ × ℝ) : Prop :=
  ∀ᶠ τ in 𝓝[>] (0 : ℝ), x + τ • ν ∈ A

theorem RayGerm.mono {A B : Set (ℝ × ℝ)} {x ν : ℝ × ℝ} (hAB : A ⊆ B) (h : RayGerm A x ν) :
    RayGerm B x ν :=
  Filter.Eventually.mono h fun _ hτ => hAB hτ

theorem tendsto_ray (x ν : ℝ × ℝ) : Tendsto (fun τ : ℝ => x + τ • ν) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  have h1 : Continuous fun τ : ℝ => x + τ • ν := by fun_prop
  have h2 := h1.tendsto 0
  simp only [zero_smul, add_zero] at h2
  exact h2.mono_left nhdsWithin_le_nhds

theorem rayGerm_of_mem_interior {A : Set (ℝ × ℝ)} {x : ℝ × ℝ} (hx : x ∈ interior A)
    (ν : ℝ × ℝ) : RayGerm A x ν :=
  ((tendsto_ray x ν).eventually (isOpen_interior.mem_nhds hx)).mono fun _ hτ =>
    interior_subset hτ

theorem not_rayGerm_of_notMem_closure {A : Set (ℝ × ℝ)} {x : ℝ × ℝ} (hx : x ∉ closure A)
    (ν : ℝ × ℝ) : ¬ RayGerm A x ν := by
  intro h
  have h1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), x + τ • ν ∈ (closure A)ᶜ :=
    (tendsto_ray x ν).eventually (isClosed_closure.isOpen_compl.mem_nhds hx)
  obtain ⟨τ, hτ1, hτ2⟩ := (h1.and h).exists
  exact hτ1 (subset_closure hτ2)

theorem not_rayGerm_of_rayGerm_compl {A : Set (ℝ × ℝ)} {x ν : ℝ × ℝ} (h : RayGerm Aᶜ x ν) :
    ¬ RayGerm A x ν := by
  intro h'
  obtain ⟨τ, hτ1, hτ2⟩ := (Filter.Eventually.and h h').exists
  exact hτ1 hτ2

/-! ### Affine functions along a ray -/

theorem eventually_pos_of_pos {α : ℝ} (β : ℝ) (hα : 0 < α) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < α + τ * β := by
  have h1 : Continuous fun τ : ℝ => α + τ * β := by fun_prop
  have h2 := h1.tendsto 0
  simp only [zero_mul, add_zero] at h2
  exact (h2.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hα)

theorem eventually_neg_of_neg {α : ℝ} (β : ℝ) (hα : α < 0) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), α + τ * β < 0 := by
  have h1 : Continuous fun τ : ℝ => α + τ * β := by fun_prop
  have h2 := h1.tendsto 0
  simp only [zero_mul, add_zero] at h2
  exact (h2.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hα)

/-! ### Triangles -/

/-- The germ of a positively oriented triangle along a ray, in terms of the side functions. -/
theorem rayGerm_triangle_iff {t : Fin 3 → ℝ × ℝ} (hD : 0 < det3 t) (x ν : ℝ × ℝ) :
    RayGerm (triangle t) x ν ↔
      ∀ k, 0 < sideFn t k x ∨ (sideFn t k x = 0 ∧ 0 ≤ areaForm (side t k) ν) := by
  constructor
  · intro h k
    have hk : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 ≤ sideFn t k x + τ * areaForm (side t k) ν :=
      Filter.Eventually.mono h fun τ hτ => by
        rw [← sideFn_add_smul]
        exact (mem_triangle_iff hD _).1 hτ k
    rcases lt_trichotomy (sideFn t k x) 0 with hlt | heq | hgt
    · obtain ⟨τ, hτ1, hτ2⟩ := (hk.and (eventually_neg_of_neg _ hlt)).exists
      exact absurd hτ1 (not_le.2 hτ2)
    · refine Or.inr ⟨heq, ?_⟩
      by_contra hneg
      rw [not_le] at hneg
      obtain ⟨τ, hτ1, hτ2⟩ := (hk.and eventually_mem_nhdsWithin).exists
      rw [heq, zero_add] at hτ1
      exact absurd hτ1 (not_le.2 (mul_neg_of_pos_of_neg hτ2 hneg))
    · exact Or.inl hgt
  · intro h
    have hk : ∀ k, ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 ≤ sideFn t k (x + τ • ν) := by
      intro k
      rcases h k with hpos | ⟨h0, hβ⟩
      · exact (eventually_pos_of_pos _ hpos).mono fun τ hτ => by
          rw [sideFn_add_smul]; exact hτ.le
      · exact eventually_mem_nhdsWithin.mono fun τ hτ => by
          rw [sideFn_add_smul, h0, zero_add]
          exact mul_nonneg (le_of_lt hτ) hβ
    exact (Filter.eventually_all.2 hk).mono fun τ hτ => (mem_triangle_iff hD _).2 hτ

/-- A triangle either contains a germ of a ray or misses a germ of it. -/
theorem rayGerm_triangle_or_compl {t : Fin 3 → ℝ × ℝ} (hD : 0 < det3 t) (x ν : ℝ × ℝ) :
    RayGerm (triangle t) x ν ∨ RayGerm (triangle t)ᶜ x ν := by
  by_cases h : ∀ k, 0 < sideFn t k x ∨ (sideFn t k x = 0 ∧ 0 ≤ areaForm (side t k) ν)
  · exact Or.inl ((rayGerm_triangle_iff hD x ν).2 h)
  · right
    rw [not_forall] at h
    obtain ⟨k, hk⟩ := h
    rw [not_or, not_and, not_lt, not_le] at hk
    have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), sideFn t k (x + τ • ν) < 0 := by
      rcases lt_or_eq_of_le hk.1 with hlt | heq
      · exact (eventually_neg_of_neg _ hlt).mono fun τ hτ => by
          rw [sideFn_add_smul]; exact hτ
      · exact eventually_mem_nhdsWithin.mono fun τ hτ => by
          rw [sideFn_add_smul, heq, zero_add]
          exact mul_neg_of_pos_of_neg hτ (hk.2 heq)
    exact hev.mono fun τ hτ hmem => absurd ((mem_triangle_iff hD _).1 hmem k) (not_le.2 hτ)

/-- If a triangle contains a germ of a ray which is transversal to every side through its
origin, then the germ lies in the interior of the triangle. -/
theorem rayGerm_interior_triangle {t : Fin 3 → ℝ × ℝ} (hD : 0 < det3 t) {x ν : ℝ × ℝ}
    (hgen : ∀ k, sideFn t k x = 0 → areaForm (side t k) ν ≠ 0)
    (h : RayGerm (triangle t) x ν) : RayGerm (interior (triangle t)) x ν := by
  have h' := (rayGerm_triangle_iff hD x ν).1 h
  have hk : ∀ k, ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < sideFn t k (x + τ • ν) := by
    intro k
    rcases h' k with hpos | ⟨h0, hβ⟩
    · exact (eventually_pos_of_pos _ hpos).mono fun τ hτ => by
        rw [sideFn_add_smul]; exact hτ
    · have hβ' : 0 < areaForm (side t k) ν := lt_of_le_of_ne hβ (hgen k h0).symm
      exact eventually_mem_nhdsWithin.mono fun τ hτ => by
        rw [sideFn_add_smul, h0, zero_add]
        exact mul_pos hτ hβ'
  exact (Filter.eventually_all.2 hk).mono fun τ hτ => strict_subset_interior hD hτ

open scoped Classical in
/-- For a union of triangles with pairwise disjoint interiors, the indicator of the germ of the
union along a transversal ray is the sum of the indicators of the germs of the triangles. -/
theorem germ_iUnion_eq_sum {n : ℕ} {T : Fin n → Fin 3 → ℝ × ℝ} (hD : ∀ i, 0 < det3 (T i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (interior (triangle (T i))) (interior (triangle (T j))))
    {x ν : ℝ × ℝ} (hgen : ∀ i k, sideFn (T i) k x = 0 → areaForm (side (T i) k) ν ≠ 0) :
    (if RayGerm (⋃ i, triangle (T i)) x ν then (1 : ℝ) else 0) =
      ∑ i, if RayGerm (triangle (T i)) x ν then (1 : ℝ) else 0 := by
  by_cases hex : ∃ i, RayGerm (triangle (T i)) x ν
  · obtain ⟨i₀, hi₀⟩ := hex
    have hU : RayGerm (⋃ i, triangle (T i)) x ν := hi₀.mono (Set.subset_iUnion _ i₀)
    rw [ite_eq_left hU, Finset.sum_eq_single i₀]
    · rw [ite_eq_left hi₀]
    · intro j _ hj
      rw [ite_eq_right]
      intro hjg
      have h1 := rayGerm_interior_triangle (hD i₀) (hgen i₀) hi₀
      have h2 := rayGerm_interior_triangle (hD j) (hgen j) hjg
      obtain ⟨τ, hτ1, hτ2⟩ := (Filter.Eventually.and h1 h2).exists
      exact Set.disjoint_left.1 (hdisj i₀ j (Ne.symm hj)) hτ1 hτ2
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  · rw [not_exists] at hex
    have hall : ∀ i, RayGerm (triangle (T i))ᶜ x ν := fun i =>
      (rayGerm_triangle_or_compl (hD i) x ν).resolve_left (hex i)
    have hU : ¬ RayGerm (⋃ i, triangle (T i)) x ν := by
      apply not_rayGerm_of_rayGerm_compl
      exact (Filter.eventually_all.2 hall).mono fun τ hτ => by
        simpa using hτ
    rw [ite_eq_right hU]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right (hex i)).symm

end SteinEquidissection
