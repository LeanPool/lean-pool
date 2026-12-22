/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FaceStructure
public import LeanPool.KalaiD5.Geometry.VertexFigure

/-!
# Sections by a hyperplane through no vertex: faces and ranks

A crossing face meets `H` in its relative interior, has its dimension reduced by one, and
restricts an exposing functional to an exposing functional on the section. Conversely, the smallest
face of `P` containing a relative interior point of a section face is crossing and recovers that
face. The absence of vertices in `H` rules out a face lying entirely in `H`. The face count is in
`KalaiD5.Geometry.HyperplaneSection.Count`.

Let `X` be a polytope in a real vector space, `g` a linear functional, `δ ∈ ℝ`, and
`H = {x | g x = δ}`. A set `K` is *crossing* if it has a point with `g < δ` and a point with
`g > δ`.
* `PolytopeSet.polytopeSet_inter_hyperplane_of_forall_ne` (a): if no vertex lies on `H`, then
  `X ∩ H` is a polytope, the convex hull of the points where the segments from a vertex above `H`
  to a vertex below `H` cross `H`. For `p = ∑ λ_y y ∈ H` the weights `λ_w λ_u (g w - g u)` on the
  pairs `(w, u)` present `p` as a centre of mass of these crossing points;
* `PolytopeSet.finrank_vectorSpan_inter_hyperplane_add_one_of_forall_ne` (the dimension clause)
  and `Face.rank_inter_hyperplane_add_one_of_forall_ne` (b): a crossing polytope `Y`, in
  particular a crossing face, loses exactly one dimension. With `w₀ ∈ Y` above `H`,
  `aff Y = aff ({w₀} ∪ (Y ∩ H))`: a point of `Y` off `H` lies on the line through a point of
  `aff ({w₀} ∪ (Y ∩ H)) ∩ Y` on the other side of `H` and the crossing point of their segment;
* `PolytopeSet.exists_isFaceOf_inter_hyperplane_eq_of_forall_ne` (c): if no vertex lies on `H`, a
  nonempty face `K'` of `X ∩ H`, exposed in `X ∩ H` by `ψ` with maximum `β`, is `K ∩ H` for the
  face `K` of `X` exposed by `ψ + κ g`. Here `κ` is the largest slope `(ψ u - β) / (δ - g u)` over
  the vertices `u` below `H`; at a vertex `w` above `H`, the bound `ψ ≤ β` at the crossing point
  of `[w, u]` gives `ψ w + κ (g w - δ) ≤ β`. The face `K` meets `H`, so it is crossing: a face
  whose points have `g ≥ δ` has its vertices, hence all its points, in `{g > δ}`
  (`IsFaceOf.forall_gt_of_forall_ge`, `IsFaceOf.forall_lt_of_forall_le`);
* `PolytopeSet.inter_hyperplane_subset_iff_of_forall_ne` (d): for faces `K₁, K₂` with `K₁`
  crossing, `K₁ ∩ H ⊆ K₂ ∩ H ↔ K₁ ⊆ K₂`, since every point of `K₁` off `H` is an endpoint of
  a segment of `K₁` whose crossing point lies in `K₂`. So the face in (c) is unique.

The exposing functional `ψ + κ g` and the segment arguments replace arguments with relative
interior points. Parts (b), (d) and the dimension clause do not need the hypothesis that no vertex
lies on `H`, and (d) does not need `X` to be a polytope; these hypotheses are omitted there. The
vertex-figure lemmas of `KalaiD5.Geometry.VertexFigure` and `KalaiD5.Geometry.VertexFigureFaces`
are the case where one vertex lies alone above `H`; their crossing-parameter lemmas
`PolytopeSet.cut_param_mem` and `PolytopeSet.apply_lineMap_cut` are reused.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {g : Module.Dual ℝ E} {δ : ℝ}

/-! ### Crossing points and vertices off the hyperplane -/

/-- If `x` and `y` lie strictly on opposite sides of `{g = δ}`, a point of the open segment
`(x, y)` lies on it. -/
private theorem exists_lineMap_apply_eq {x y : E}
    (h : g x < δ ∧ δ < g y ∨ δ < g x ∧ g y < δ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ g (AffineMap.lineMap x y t) = δ := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨_, div_pos_of_neg_of_neg (by linarith) (by linarith),
      (div_lt_one_of_neg (by linarith)).2 (by linarith),
      PolytopeSet.apply_lineMap_cut g δ (h₁.trans h₂).ne'⟩
  · obtain ⟨h0, h1⟩ := PolytopeSet.cut_param_mem h₁ h₂
    exact ⟨_, h0, h1, PolytopeSet.apply_lineMap_cut g δ (h₂.trans h₁).ne⟩

/-- A convex set with points strictly on both sides of the hyperplane `{g = δ}` meets it. -/
theorem inter_hyperplane_nonempty_of_convex {K : Set E} (hK : Convex ℝ K)
    (h : (∃ x ∈ K, g x < δ) ∧ ∃ y ∈ K, δ < g y) : (K ∩ {x | g x = δ}).Nonempty := by
  obtain ⟨⟨x, hx, hgx⟩, y, hy, hgy⟩ := h
  obtain ⟨t, h0, h1, ht⟩ := exists_lineMap_apply_eq (Or.inl ⟨hgx, hgy⟩)
  exact ⟨_, hK.lineMap_mem hx hy ⟨h0.le, h1.le⟩, ht⟩

/-- A face of a polytope lies in every convex set containing its vertices. -/
private theorem subset_of_forall_extremePoints {K S : Set E} (hX : PolytopeSet X)
    (hK : IsFaceOf K X) (hS : Convex ℝ S) (h : ∀ w ∈ K, w ∈ Set.extremePoints ℝ X → w ∈ S) :
    K ⊆ S := by
  rw [← hK.convexHull_inter_extremePoints hX]
  exact convexHull_min (fun w hw ↦ h w hw.1 hw.2) hS

namespace IsFaceOf

/-- If no vertex of the polytope `X` lies on the hyperplane `{g = δ}`, a face of `X` on which
`δ ≤ g` lies in the open half-space `{δ < g}`. -/
theorem forall_gt_of_forall_ge {K : Set E} (hK : IsFaceOf K X) (hX : PolytopeSet X)
    (hV : ∀ w ∈ Set.extremePoints ℝ X, g w ≠ δ) (h : ∀ x ∈ K, δ ≤ g x) : ∀ x ∈ K, δ < g x :=
  subset_of_forall_extremePoints hX hK (convex_halfSpace_gt g.isLinear δ)
    fun w hw hwV ↦ (h w hw).lt_of_ne (hV w hwV).symm

/-- If no vertex of the polytope `X` lies on the hyperplane `{g = δ}`, a face of `X` on which
`g ≤ δ` lies in the open half-space `{g < δ}`. -/
theorem forall_lt_of_forall_le {K : Set E} (hK : IsFaceOf K X) (hX : PolytopeSet X)
    (hV : ∀ w ∈ Set.extremePoints ℝ X, g w ≠ δ) (h : ∀ x ∈ K, g x ≤ δ) : ∀ x ∈ K, g x < δ :=
  subset_of_forall_extremePoints hX hK (convex_halfSpace_lt g.isLinear δ)
    fun w hw hwV ↦ (h w hw).lt_of_ne (hV w hwV)

end IsFaceOf

/-- With no vertex on `{g = δ}`, a face of `X` that meets `{g = δ}` is crossing: no face lies on
the hyperplane or touches it from one side. -/
private theorem crossing_of_mem (hX : PolytopeSet X) (hV : ∀ w ∈ Set.extremePoints ℝ X, g w ≠ δ)
    {K : Set E} (hK : IsFaceOf K X) {x₀ : E} (hx₀ : x₀ ∈ K) (hgx₀ : g x₀ = δ) :
    (∃ x ∈ K, g x < δ) ∧ ∃ y ∈ K, δ < g y := by
  constructor
  · by_contra h
    push Not at h
    exact (hK.forall_gt_of_forall_ge hX hV h x₀ hx₀).ne' hgx₀
  · by_contra h
    push Not at h
    exact (hK.forall_lt_of_forall_le hX hV h x₀ hx₀).ne hgx₀

/-- A set on the hyperplane `{g = δ}` has its vector span in `ker g`. -/
private theorem vectorSpan_le_ker {S : Set E} (hS : ∀ x ∈ S, g x = δ) :
    vectorSpan ℝ S ≤ LinearMap.ker g := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  change g (a - b) = 0
  rw [map_sub, hS a ha, hS b hb, sub_self]

namespace PolytopeSet

/-! ### (a): the section is a polytope -/

/-- Part (a): if no vertex of the polytope `X` lies on the hyperplane
`{g = δ}`, the section `X ∩ {g = δ}` is a polytope. The proof presents it as the convex hull of
the points where the segments from a vertex above the hyperplane to a vertex below it cross the
hyperplane. -/
theorem polytopeSet_inter_hyperplane_of_forall_ne (hX : PolytopeSet X)
    (hV : ∀ w ∈ Set.extremePoints ℝ X, g w ≠ δ) : PolytopeSet (X ∩ {x | g x = δ}) := by
  classical
  obtain ⟨V, hVX⟩ : ∃ V : Finset E, (V : Set E) = Set.extremePoints ℝ X :=
    ⟨_, hX.extremePoints_finite.coe_toFinset⟩
  have hVmem : ∀ y ∈ V, y ∈ Set.extremePoints ℝ X := fun y hy ↦ hVX ▸ Finset.mem_coe.2 hy
  set P := V.filter (fun y ↦ δ < g y)
  set N := V.filter (fun y ↦ ¬δ < g y)
  have hP : ∀ w ∈ P, δ < g w := fun w hw ↦ (Finset.mem_filter.1 hw).2
  have hN : ∀ u ∈ N, g u < δ := fun u hu ↦
    (not_lt.1 (Finset.mem_filter.1 hu).2).lt_of_ne (hV u (hVmem u (Finset.mem_filter.1 hu).1))
  -- `q (w, u)` is the point where the segment from `w ∈ P` to `u ∈ N` crosses the hyperplane.
  set q : E × E → E := fun z ↦ AffineMap.lineMap z.1 z.2 ((g z.1 - δ) / (g z.1 - g z.2)) with hq
  have hqX : ∀ z ∈ P ×ˢ N, q z ∈ X ∩ {x | g x = δ} := by
    rintro ⟨w, u⟩ hz
    obtain ⟨hw, hu⟩ := Finset.mem_product.1 hz
    obtain ⟨h0, h1⟩ := cut_param_mem (hP w hw) (hN u hu)
    exact ⟨hX.convex.lineMap_mem (extremePoints_subset (hVmem w (Finset.mem_of_mem_filter w hw)))
      (extremePoints_subset (hVmem u (Finset.mem_of_mem_filter u hu))) ⟨h0.le, h1.le⟩,
      apply_lineMap_cut g δ ((hN u hu).trans (hP w hw)).ne⟩
  refine ⟨(P ×ˢ N).image q, subset_antisymm ?_
    (convexHull_min ?_ (hX.convex.inter (convex_hyperplane g.isLinear δ)))⟩
  swap
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact hqX z hz
  -- Write `p = ∑ l_y y` over the vertices.
  rintro p ⟨hpX, hpδ⟩
  rw [← hX.convexHull_extremePoints, ← hVX, Finset.mem_convexHull'] at hpX
  obtain ⟨l, hl0, hl1, hlp⟩ := hpX
  have hlP : ∀ w ∈ P, 0 ≤ l w := fun w hw ↦ hl0 w (Finset.mem_of_mem_filter w hw)
  have hlN : ∀ u ∈ N, 0 ≤ l u := fun u hu ↦ hl0 u (Finset.mem_of_mem_filter u hu)
  have hsplit : ∀ f : E → ℝ, ∑ y ∈ V, f y = ∑ y ∈ P, f y + ∑ y ∈ N, f y :=
    fun f ↦ (Finset.sum_filter_add_sum_filter_not V _ f).symm
  have hsplit' : ∀ f : E → E, ∑ y ∈ V, f y = ∑ y ∈ P, f y + ∑ y ∈ N, f y :=
    fun f ↦ (Finset.sum_filter_add_sum_filter_not V _ f).symm
  -- The excess of `g` above `δ` on `P` balances its deficit on `N`.
  set S := ∑ w ∈ P, l w * (g w - δ) with hS
  have hSN : ∑ u ∈ N, l u * (δ - g u) = S := by
    have hgp : ∑ y ∈ V, l y * g y = δ := by
      rw [← hpδ, ← hlp, map_sum]
      simp [smul_eq_mul]
    have h0 : ∑ y ∈ V, l y * (g y - δ) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hl1, one_mul, hgp, sub_self]
    have hneg : ∑ u ∈ N, l u * (δ - g u) = -∑ u ∈ N, l u * (g u - δ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hsplit] at h0
    linarith
  have hS0 : 0 < S := by
    have hPnn : ∀ w ∈ P, 0 ≤ l w * (g w - δ) := fun w hw ↦
      mul_nonneg (hlP w hw) (sub_pos.2 (hP w hw)).le
    have hNnn : ∀ u ∈ N, 0 ≤ l u * (δ - g u) := fun u hu ↦
      mul_nonneg (hlN u hu) (sub_pos.2 (hN u hu)).le
    refine (Finset.sum_nonneg hPnn).lt_of_ne fun hS0 ↦ ?_
    have hPz : ∀ w ∈ P, l w = 0 := fun w hw ↦
      (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hPnn).1 hS0.symm w hw)).resolve_right
        (sub_pos.2 (hP w hw)).ne'
    have hNz : ∀ u ∈ N, l u = 0 := fun u hu ↦
      (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hNnn).1 (hSN.trans hS0.symm) u
        hu)).resolve_right (sub_pos.2 (hN u hu)).ne'
    have : ∑ y ∈ V, l y = 0 := by
      rw [hsplit, Finset.sum_eq_zero hPz, Finset.sum_eq_zero hNz, add_zero]
    exact one_ne_zero (hl1.symm.trans this)
  -- The weights `l w * l u * (g w - g u)` on the pairs.
  have hν0 : ∀ z ∈ P ×ˢ N, 0 ≤ l z.1 * l z.2 * (g z.1 - g z.2) := by
    rintro ⟨w, u⟩ hz
    obtain ⟨hw, hu⟩ := Finset.mem_product.1 hz
    exact mul_nonneg (mul_nonneg (hlP w hw) (hlN u hu)) (by linarith [hP w hw, hN u hu])
  have hνsum : ∑ z ∈ P ×ˢ N, l z.1 * l z.2 * (g z.1 - g z.2) = S := by
    rw [Finset.sum_product]
    calc ∑ w ∈ P, ∑ u ∈ N, l w * l u * (g w - g u)
        = ∑ w ∈ P, (l w * (g w - δ) * ∑ u ∈ N, l u + l w * ∑ u ∈ N, l u * (δ - g u)) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ ↦ by ring
      _ = S * ∑ u ∈ N, l u + (∑ w ∈ P, l w) * S := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hSN]
      _ = S := by
          rw [mul_comm (∑ w ∈ P, l w), ← mul_add, add_comm, ← hsplit, hl1, mul_one]
  have hνq : ∑ z ∈ P ×ˢ N, (l z.1 * l z.2 * (g z.1 - g z.2)) • q z = S • p := by
    have hpt : ∀ w ∈ P, ∀ u ∈ N, (l w * l u * (g w - g u)) • q (w, u) =
        (l w * (l u * (δ - g u))) • w + (l u * (l w * (g w - δ))) • u := by
      intro w hw u hu
      have hne : g w - g u ≠ 0 := (sub_pos.2 ((hN u hu).trans (hP w hw))).ne'
      have hc : l w * l u * (g w - g u) * ((g w - δ) / (g w - g u)) = l u * (l w * (g w - δ)) := by
        field_simp
      simp only [hq, AffineMap.lineMap_apply_module']
      rw [smul_add, smul_smul, hc]
      module
    have h₁ : ∑ w ∈ P, ∑ u ∈ N, (l w * (l u * (δ - g u))) • w = ∑ w ∈ P, (l w * S) • w :=
      Finset.sum_congr rfl fun w _ ↦ by rw [← Finset.sum_smul, ← Finset.mul_sum, hSN]
    have h₂ : ∑ w ∈ P, ∑ u ∈ N, (l u * (l w * (g w - δ))) • u = ∑ u ∈ N, (l u * S) • u := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.sum_smul, ← Finset.mul_sum, hS]
    rw [Finset.sum_product]
    calc ∑ w ∈ P, ∑ u ∈ N, (l (w, u).1 * l (w, u).2 * (g (w, u).1 - g (w, u).2)) • q (w, u)
        = ∑ w ∈ P, ∑ u ∈ N,
            ((l w * (l u * (δ - g u))) • w + (l u * (l w * (g w - δ))) • u) :=
          Finset.sum_congr rfl fun w hw ↦ Finset.sum_congr rfl fun u hu ↦ hpt w hw u hu
      _ = ∑ w ∈ P, (l w * S) • w + ∑ u ∈ N, (l u * S) • u := by
          simp_rw [Finset.sum_add_distrib]
          rw [h₁, h₂]
      _ = S • p := by
          rw [← hlp, hsplit' (fun y ↦ l y • y), smul_add, Finset.smul_sum, Finset.smul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_smul, mul_comm]
  have hpc : p = (P ×ˢ N).centerMass (fun z ↦ l z.1 * l z.2 * (g z.1 - g z.2)) q := by
    rw [Finset.centerMass, hνsum, hνq, inv_smul_smul₀ hS0.ne']
  rw [hpc]
  exact Finset.centerMass_mem_convexHull _ hν0 (hνsum ▸ hS0)
    fun z hz ↦ Finset.mem_coe.2 (Finset.mem_image_of_mem q hz)

/-! ### (b): the dimension drops by one -/

/-- Part (b), dimension clause: if the polytope `X` has points
strictly on both sides of the hyperplane `{g = δ}`, then `dim (X ∩ {g = δ}) + 1 = dim X`. The
hypothesis that no vertex lies on the hyperplane is not needed. -/
theorem finrank_vectorSpan_inter_hyperplane_add_one_of_forall_ne (hX : PolytopeSet X)
    (hcross : (∃ x ∈ X, g x < δ) ∧ ∃ y ∈ X, δ < g y) :
    Module.finrank ℝ (vectorSpan ℝ (X ∩ {x | g x = δ})) + 1 =
      Module.finrank ℝ (vectorSpan ℝ X) := by
  obtain ⟨p, hp⟩ := inter_hyperplane_nonempty_of_convex hX.convex hcross
  obtain ⟨⟨u₀, hu₀X, hu₀⟩, w₀, hw₀X, hw₀⟩ := hcross
  set A := affineSpan ℝ (insert w₀ (X ∩ {x | g x = δ}))
  -- A point `y` of `X` lies on the line through a point `z ∈ A` of `X` on the other side and the
  -- crossing point of `[z, y]`, which lies in `X ∩ {g = δ} ⊆ A`.
  have step : ∀ z ∈ X, z ∈ A → ∀ y ∈ X, (g z < δ ∧ δ < g y ∨ δ < g z ∧ g y < δ) → y ∈ A := by
    intro z hzX hzA y hyX h
    obtain ⟨t, h0, h1, ht⟩ := exists_lineMap_apply_eq h
    have hc : AffineMap.lineMap z y t ∈ A := subset_affineSpan ℝ _
      (mem_insert_of_mem _ ⟨hX.convex.lineMap_mem hzX hyX ⟨h0.le, h1.le⟩, ht⟩)
    have hy : y = AffineMap.lineMap z (AffineMap.lineMap z y t) t⁻¹ := by
      rw [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ h0.ne', AffineMap.lineMap_apply_one]
    rw [hy]
    exact AffineMap.lineMap_mem _ hzA hc
  have hw₀A : w₀ ∈ A := subset_affineSpan ℝ _ (mem_insert w₀ _)
  have hu₀A : u₀ ∈ A := step w₀ hw₀X hw₀A u₀ hu₀X (Or.inr ⟨hw₀, hu₀⟩)
  have hXA : X ⊆ A := by
    intro y hy
    rcases lt_trichotomy (g y) δ with h | h | h
    · exact step w₀ hw₀X hw₀A y hy (Or.inr ⟨hw₀, h⟩)
    · exact subset_affineSpan ℝ _ (mem_insert_of_mem _ ⟨hy, h⟩)
    · exact step u₀ hu₀X hu₀A y hy (Or.inl ⟨hu₀, h⟩)
  have hspan : vectorSpan ℝ X = vectorSpan ℝ (insert w₀ (X ∩ {x | g x = δ})) := by
    refine le_antisymm ?_ (vectorSpan_mono ℝ (insert_subset hw₀X inter_subset_left))
    rw [← direction_affineSpan, ← direction_affineSpan ℝ (insert w₀ _)]
    exact AffineSubspace.direction_le (affineSpan_le.2 hXA)
  have hle : Module.finrank ℝ (vectorSpan ℝ X) ≤
      Module.finrank ℝ (vectorSpan ℝ (X ∩ {x | g x = δ})) + 1 := by
    rw [hspan]
    exact finrank_vectorSpan_insert_le_set ℝ (X ∩ {x | g x = δ}) w₀
  -- `g` is constant on the section but not on `X`.
  have hlt : Module.finrank ℝ (vectorSpan ℝ (X ∩ {x | g x = δ})) <
      Module.finrank ℝ (vectorSpan ℝ X) := by
    have := hX.finiteDimensional_vectorSpan
    refine Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (vectorSpan_mono ℝ inter_subset_left) fun h ↦ hw₀.ne' ?_)
    have hconst : ∀ x ∈ X ∩ {x | g x = δ}, g x = δ := fun _ hx ↦ hx.2
    have hmem := vectorSpan_le_ker hconst (h ▸ vsub_mem_vectorSpan ℝ hw₀X hp.1)
    rwa [LinearMap.mem_ker, vsub_eq_sub, map_sub, show g p = δ from hp.2, sub_eq_zero] at hmem
  omega

/-! ### (c) and (d): crossing faces correspond to the nonempty faces of the section -/

/-- Part (c): if no vertex of the polytope `X` lies on `{g = δ}`,
every nonempty face `K'` of the section `X ∩ {g = δ}` is `K ∩ {g = δ}` for a crossing face `K`
of `X`. -/
theorem exists_isFaceOf_inter_hyperplane_eq_of_forall_ne (hX : PolytopeSet X)
    (hV : ∀ w ∈ Set.extremePoints ℝ X, g w ≠ δ) {K' : Set E}
    (hK' : IsFaceOf K' (X ∩ {x | g x = δ})) (hne : K'.Nonempty) :
    ∃ K, IsFaceOf K X ∧ ((∃ x ∈ K, g x < δ) ∧ ∃ y ∈ K, δ < g y) ∧
      K ∩ {x | g x = δ} = K' := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ψ, rfl⟩ :=
    hK'.exists_eq_argmax (hX.polytopeSet_inter_hyperplane_of_forall_ne hV) ⟨x₀, hx₀⟩
  have hx₀δ : g x₀ = δ := hx₀.1.2
  -- Some vertex lies below the hyperplane, since `x₀ ∈ X` lies on it.
  set N := {u ∈ Set.extremePoints ℝ X | g u < δ}
  have hNne : N.Nonempty := by
    by_contra hN
    have hsub := subset_of_forall_extremePoints hX (IsFaceOf.self hX.convex)
      (convex_halfSpace_gt g.isLinear δ) fun w _ hw ↦
        (not_lt.1 fun h ↦ hN ⟨w, hw, h⟩).lt_of_ne (hV w hw).symm
    exact (hsub hx₀.1.1).ne' hx₀δ
  -- `κ` is the largest slope `(ψ u - β) / (δ - g u)` over the vertices `u` below the hyperplane.
  set β := ψ x₀
  obtain ⟨u₁, hu₁, hmax⟩ := Set.exists_max_image N (fun u ↦ (ψ u - β) / (δ - g u))
    (hX.extremePoints_finite.subset fun u hu ↦ hu.1) hNne
  set κ := (ψ u₁ - β) / (δ - g u₁)
  have hb : 0 < δ - g u₁ := sub_pos.2 hu₁.2
  have hκ : κ * (δ - g u₁) = ψ u₁ - β := div_mul_cancel₀ _ hb.ne'
  set φ : Module.Dual ℝ E := ψ + κ • g
  have hφ : ∀ y, φ y = ψ y + κ * g y := fun y ↦ rfl
  -- `φ ≤ β + κ δ` on the vertices of `X`, hence on `X`.
  have hle : ∀ y ∈ X, φ y ≤ β + κ * δ := by
    refine fun y hy ↦ subset_of_forall_extremePoints hX (IsFaceOf.self hX.convex)
      (convex_halfSpace_le φ.isLinear (β + κ * δ)) (fun w _ hw ↦ ?_) hy
    change φ w ≤ β + κ * δ
    rw [hφ]
    rcases lt_or_gt_of_ne (hV w hw) with hlt | hgt
    · have := hmax w ⟨hw, hlt⟩
      rw [div_le_iff₀ (sub_pos.2 hlt), mul_sub] at this
      linarith
    · -- Compare with the crossing point of the segment from `w` to `u₁`.
      obtain ⟨h0, h1⟩ := cut_param_mem hgt hu₁.2
      set t := (g w - δ) / (g w - g u₁)
      have hq : AffineMap.lineMap w u₁ t ∈ X ∩ {x | g x = δ} :=
        ⟨hX.convex.lineMap_mem (extremePoints_subset hw) (extremePoints_subset hu₁.1)
          ⟨h0.le, h1.le⟩, apply_lineMap_cut g δ (hu₁.2.trans hgt).ne⟩
      have hψq : ψ (AffineMap.lineMap w u₁ t) = ψ w + t * (ψ u₁ - ψ w) := by
        rw [AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul]
        ring
      have hq' := hx₀.2 _ hq
      rw [hψq] at hq'
      have ht : t * (g w - g u₁) = g w - δ := div_mul_cancel₀ _ (by linarith [hu₁.2])
      have e₁ : (g w - g u₁) * (ψ w + t * (ψ u₁ - ψ w)) ≤ (g w - g u₁) * β :=
        mul_le_mul_of_nonneg_left hq' (by linarith [hu₁.2])
      have e₂ : (g w - g u₁) * (ψ w + t * (ψ u₁ - ψ w)) =
          (g w - g u₁) * ψ w + (g w - δ) * (ψ u₁ - ψ w) := by
        rw [← ht]
        ring
      refine le_of_mul_le_mul_left ?_ hb
      have e₃ : (δ - g u₁) * (ψ w + κ * g w) = (δ - g u₁) * ψ w + (ψ u₁ - β) * g w := by
        rw [← hκ]
        ring
      have e₄ : (δ - g u₁) * (β + κ * δ) = (δ - g u₁) * β + (ψ u₁ - β) * δ := by
        rw [← hκ]
        ring
      rw [e₃, e₄]
      nlinarith
  have hφx₀ : φ x₀ = β + κ * δ := by rw [hφ, hx₀δ]
  have hK := isFaceOf_argmax hX.convex φ
  refine ⟨{x ∈ X | ∀ y ∈ X, φ y ≤ φ x}, hK,
    crossing_of_mem hX hV hK ⟨hx₀.1.1, fun y hy ↦ hφx₀ ▸ hle y hy⟩ hx₀δ, ?_⟩
  ext x
  refine ⟨fun ⟨⟨hxX, hxmax⟩, hxδ⟩ ↦ ⟨⟨hxX, hxδ⟩, fun y hy ↦ ?_⟩,
    fun ⟨⟨hxX, hxδ⟩, hxmax⟩ ↦ ⟨⟨hxX, fun y hy ↦ ?_⟩, hxδ⟩⟩
  · have := hxmax y hy.1
    rw [hφ, hφ, show g y = δ from hy.2, show g x = δ from hxδ] at this
    linarith
  · have h₁ := hxmax x₀ hx₀.1
    have h₂ := hle y hy
    rw [hφ x, show g x = δ from hxδ]
    linarith

/-- Part (d): for faces `K₁, K₂` of `X` with `K₁` crossing the
hyperplane `{g = δ}`, `K₁ ∩ {g = δ} ⊆ K₂ ∩ {g = δ}` iff `K₁ ⊆ K₂`. In particular the crossing
face in (c) is unique, and `K ↦ K ∩ {g = δ}` and its inverse preserve inclusion. Neither a polytope
hypothesis nor the hypothesis that no vertex lies on the hyperplane is needed. -/
theorem inter_hyperplane_subset_iff_of_forall_ne {K₁ K₂ : Set E} (h₁ : IsFaceOf K₁ X)
    (h₂ : IsFaceOf K₂ X) (hK₁ : (∃ x ∈ K₁, g x < δ) ∧ ∃ y ∈ K₁, δ < g y) :
    K₁ ∩ {x | g x = δ} ⊆ K₂ ∩ {x | g x = δ} ↔ K₁ ⊆ K₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ inter_subset_inter_left _ h⟩
  obtain ⟨⟨u₀, hu₀, hgu₀⟩, w₀, hw₀, hgw₀⟩ := hK₁
  -- A point `y ∈ K₁` off the hyperplane is an endpoint of a segment of `K₁` whose crossing point
  -- lies in `K₂`.
  have key : ∀ y ∈ K₁, ∀ z ∈ K₁, (g y < δ ∧ δ < g z ∨ δ < g y ∧ g z < δ) → y ∈ K₂ := by
    intro y hy z hz hyz
    obtain ⟨t, h0, h1, ht⟩ := exists_lineMap_apply_eq hyz
    have hc : AffineMap.lineMap y z t ∈ K₂ := (h ⟨h₁.convex.lineMap_mem hy hz ⟨h0.le, h1.le⟩, ht⟩).1
    exact h₂.isExtreme.left_mem_of_mem_openSegment (h₁.isExtreme.subset hy)
      (h₁.isExtreme.subset hz) hc (lineMap_mem_openSegment ℝ y z ⟨h0, h1⟩)
  intro y hy
  rcases lt_trichotomy (g y) δ with hlt | heq | hgt
  · exact key y hy w₀ hw₀ (Or.inl ⟨hlt, hgw₀⟩)
  · exact (h ⟨hy, heq⟩).1
  · exact key y hy u₀ hu₀ (Or.inr ⟨hgt, hgu₀⟩)

end PolytopeSet

namespace Face

/-- Part (b): for a face `K` of the polytope `X` crossing the
hyperplane `{g = δ}` and the face `K' = K ∩ {g = δ}` of the section, `rk K' + 1 = rk K`. The
hypothesis that no vertex lies on the hyperplane is not needed. -/
theorem rank_inter_hyperplane_add_one_of_forall_ne (hX : PolytopeSet X) (K : Face X)
    (K' : Face (X ∩ {x | g x = δ}))
    (hK : (∃ x ∈ (K : Set E), g x < δ) ∧ ∃ y ∈ (K : Set E), δ < g y)
    (hK' : (K' : Set E) = (K : Set E) ∩ {x | g x = δ}) : K'.rank + 1 = K.rank := by
  obtain ⟨p, hp⟩ := inter_hyperplane_nonempty_of_convex K.isFaceOf.convex hK
  rw [rank_eq_finrank_vectorSpan_add_one K' (hK' ▸ ⟨p, hp⟩),
    rank_eq_finrank_vectorSpan_add_one K ⟨p, hp.1⟩, hK']
  exact congrArg (· + 1)
    ((K.isFaceOf.polytopeSet hX).finrank_vectorSpan_inter_hyperplane_add_one_of_forall_ne hK)

end Face

end KalaiD5
