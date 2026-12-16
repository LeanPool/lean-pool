/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.Geometry
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! A finite disjoint Borel partition of the boundary of a full-dimensional
convex polytope into subsets of supporting affine hyperplanes. -/

@[expose] public section

namespace OpaqueSets

open Set Metric MeasureTheory
open scoped InnerProductSpace

/-- At every boundary point of a full body there is a unit supporting normal. -/
theorem fullBody_support_normal {d : ℕ} {K : Set (Space d)} (hK : FullBody K)
    {x : Space d} (hx : x ∈ frontier K) :
    ∃ u : Space d, ‖u‖ = 1 ∧ ∀ y ∈ K, ⟪u, y⟫_ℝ ≤ ⟪u, x⟫_ℝ := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK.2.1.interior isOpen_interior hx.2
  have hle : K ⊆ {y | f y ≤ f x} := by
    have hd := hK.2.1.closure_interior_eq_closure_of_nonempty_interior hK.2.2
    rw [hK.1.isClosed.closure_eq] at hd
    rw [← hd]
    exact closure_minimal (fun y hy => (hf y hy).le) (isClosed_le f.continuous continuous_const)
  let v := (InnerProductSpace.toDual ℝ (Space d)).symm f
  have hrepr (y : Space d) : ⟪v, y⟫_ℝ = f y := InnerProductSpace.toDual_symm_apply
  have hv : v ≠ 0 := by
    intro he
    obtain ⟨z, hz⟩ := hK.2.2
    have h := hf _ hz
    rw [← hrepr, ← hrepr, he, inner_zero_left, inner_zero_left] at h
    exact lt_irrefl _ h
  have hpos := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v,?_,?_⟩
  · simp [norm_smul, hpos.ne']
  · intro y hy
    simp only [real_inner_smul_left, hrepr]
    exact mul_le_mul_of_nonneg_left (hle hy) (inv_nonneg.mpr hpos.le)

/-- A convex combination on a supporting hyperplane uses only the vertices
where the corresponding linear functional reaches the supporting value. -/
private theorem support_vertices {d : ℕ} (V : Finset (Space d))
    {x u : Space d} (hx : x ∈ convexHull ℝ (V : Set _))
    (hh : ∀ y ∈ V, ⟪u, y⟫_ℝ ≤ ⟪u, x⟫_ℝ) :
    ∃ T : Finset (Space d), T ⊆ V ∧ x ∈ convexHull ℝ (T : Set _) ∧
      ∀ y ∈ T, ⟪u, y⟫_ℝ = ⟪u, x⟫_ℝ := by
  classical
  let f := innerSL ℝ u
  let T := V.filter (fun y => f y = f x)
  have hsub : T ⊆ V := Finset.filter_subset _ _
  obtain ⟨w, h0, h1, hs⟩ := Finset.mem_convexHull'.mp hx
  have hv := congrArg f hs
  simp only [map_sum, map_smul, smul_eq_mul] at hv
  have he : (∑ y ∈ V, w y * (f x - f y)) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul, hv, sub_self]
  have hzero (y) (hy : y ∈ V) (hy' : y ∉ T) : w y = 0 := by
    have hl := (Finset.sum_eq_zero_iff_of_nonneg (fun z hz =>
      mul_nonneg (h0 z hz) (sub_nonneg.mpr (hh z hz)))).mp he y hy
    rcases mul_eq_zero.mp hl with h | h
    · exact h
    · exact (hy' (Finset.mem_filter.mpr ⟨hy, (sub_eq_zero.mp h).symm⟩)).elim
  refine ⟨T, hsub,?_, fun y hy => (Finset.mem_filter.mp hy).2⟩
  apply Finset.mem_convexHull'.mpr
  refine ⟨w, fun y hy => h0 y (hsub hy),?_,?_⟩
  · exact (Finset.sum_subset hsub hzero).trans h1
  · exact (Finset.sum_subset hsub (fun y hy hy' => by rw [hzero y hy hy', zero_smul])).trans hs

/-- The finite faces supporting the boundary can be indexed by subsets of the
vertex set. Disjointification preserves each supporting hyperplane and gives
an exact partition, also along edges and lower-dimensional intersections. -/
theorem polytope_boundary_patches {d : ℕ} (V : Finset (Space d))
    (hK : FullBody (convexHull ℝ (V : Set (Space d)))) :
    ∃ (n : ℕ) (F : Fin n → Set (Space d)) (u : Fin n → Space d) (b : Fin n → ℝ),
      (∀ i, MeasurableSet (F i)) ∧ (Pairwise fun i j => Disjoint (F i) (F j)) ∧
      (⋃ i, F i) = frontier (convexHull ℝ (V : Set (Space d))) ∧
      (∀ i, ‖u i‖ = 1) ∧ (∀ i x, x ∈ F i → ⟪u i, x⟫_ℝ = b i) ∧
      (∀ i x, x ∈ convexHull ℝ (V : Set (Space d)) → ⟪u i, x⟫_ℝ ≤ b i) := by
  classical
  let K := convexHull ℝ (V : Set (Space d))
  let Good (T : Finset (Space d)) := ∃ (u : Space d) (b : ℝ), ‖u‖ = 1 ∧
    (∀ y ∈ K, ⟪u, y⟫_ℝ ≤ b) ∧ (∀ y ∈ T, ⟪u, y⟫_ℝ = b) ∧ ∃ y ∈ K, ⟪u, y⟫_ℝ = b
  let A := V.powerset.filter Good
  let e := A.equivFin
  let T (i : Fin A.card) := (e.symm i).val
  have hg (i : Fin A.card) : Good (T i) := (Finset.mem_filter.mp (e.symm i).property).2
  choose u b hnorm hh hplane htouch using hg
  let C (i : Fin A.card) := frontier K ∩ {x | ⟪u i, x⟫_ℝ = b i}
  have hC (i) : MeasurableSet (C i) :=
    isClosed_frontier.measurableSet.inter
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
  have hcover : (⋃ i, C i) = frontier K := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    have hxK : x ∈ K := hK.1.isClosed.frontier_subset hx
    obtain ⟨v, hv, hs⟩ := fullBody_support_normal hK hx
    obtain ⟨S, hSV, hxS, hS⟩ := support_vertices V (u := v) hxK
      (fun y hy => hs y (subset_convexHull ℝ (V : Set (Space d)) (Finset.mem_coe.mpr hy)))
    have hSA : S ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hSV, v,⟪v, x⟫_ℝ, hv, hs, hS, x, hxK, rfl⟩
    let i := e ⟨S, hSA⟩
    have hT : T i = S := by simp [T, i]
    have hL : (S : Set _) ⊆ {y | ⟪u i, y⟫_ℝ = b i} := by
      intro y hy
      exact hplane i y (hT.symm ▸ hy)
    have hconv : Convex ℝ {y : Space d | ⟪u i, y⟫_ℝ = b i} :=
      convex_hyperplane (innerSL ℝ (u i)).toLinearMap.isLinear (b i)
    exact mem_iUnion.mpr ⟨i, hx, (convexHull_min hL hconv) hxS⟩
  refine ⟨A.card, disjointed C, u, b,?_, disjoint_disjointed C,?_, hnorm,?_, hh⟩
  · intro i
    rw [disjointed_apply, Finset.sup_set_eq_biUnion]
    exact (hC i).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hC j)
  · rw [iUnion_disjointed, hcover]
  · intro i x hx
    exact (show x ∈ C i from disjointed_le C i hx).2

end OpaqueSets
