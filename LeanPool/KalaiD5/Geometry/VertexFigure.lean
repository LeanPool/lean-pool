/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Algebra.BigOperators.Field
public import LeanPool.KalaiD5.Geometry.Exposed

/-!
# Vertex figures I: the cutting functional and the section as a polytope

Let `X` be a polytope in an arbitrary real vector space and `v` a vertex of `X`.
* `PolytopeSet.exists_cutting_functional` (a): there are `g` and `δ` with `g w < δ < g v` for every
  other vertex `w`. This is the exposedness of the face `{v}` (`IsFaceOf.exists_eq_argmax`).
* `PolytopeSet.inter_hyperplane_eq_convexHull` (b): the section `X ∩ {g = δ}` is the convex hull of
  the points `q_w = lineMap v w t_w`, `t_w = (g v - δ) / (g v - g w)`, where the segments `[v, w]`
  cross the hyperplane. Given `p = ∑ λ_y y ∈ X` with `g p = δ`, the weights `μ_w = λ_w / t_w`
  present `p` as a convex combination of the `q_w`.
* `PolytopeSet.polytopeSet_inter_hyperplane`, `PolytopeSet.inter_hyperplane_nonempty_iff`: the
  section is a polytope, empty exactly when `X = {v}`.
* `PolytopeSet.cut_param_mem`, `PolytopeSet.apply_lineMap_cut`: `t_w ∈ (0, 1)` and `q_w` lies on
  the hyperplane; also used by `KalaiD5.Geometry.VertexFigureFaces` for (c) and (d).

Two generic facts about faces, used for (c) of the same lemma:
* `IsFaceOf.lineMap_mem_iff`: for a face `K ∋ v` and `w ∈ X`, an interior point of `[v, w]` lies in
  `K` iff `w` does;
* `IsFaceOf.inter_convex`: intersecting a face and its polytope with a convex set gives a face.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace IsFaceOf

/-- For a face `K` of `X` containing `v` and a point `w ∈ X`, a point of the open segment
`(v, w)` lies in `K` iff `w` does. -/
theorem lineMap_mem_iff {K X : Set E} (hK : IsFaceOf K X) {v w : E} (hv : v ∈ K) (hw : w ∈ X)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : AffineMap.lineMap v w t ∈ K ↔ w ∈ K :=
  ⟨fun h ↦ hK.isExtreme.right_mem_of_mem_openSegment (hK.isExtreme.subset hv) hw h
      (lineMap_mem_openSegment ℝ v w ⟨ht0, ht1⟩),
    fun h ↦ hK.convex.lineMap_mem hv h ⟨ht0.le, ht1.le⟩⟩

/-- Intersecting a face `K` of `X` and `X` itself with a convex set `H` gives a face `K ∩ H` of
`X ∩ H`. -/
theorem inter_convex {K X H : Set E} (hK : IsFaceOf K X) (hH : Convex ℝ H) :
    IsFaceOf (K ∩ H) (X ∩ H) :=
  ⟨hK.convex.inter hH, ⟨inter_subset_inter_left H hK.isExtreme.subset,
    fun _ hx₁ _ hx₂ _ hx hxs ↦
      ⟨hK.isExtreme.left_mem_of_mem_openSegment hx₁.1 hx₂.1 hx.1 hxs, hx₁.2⟩⟩⟩

end IsFaceOf

namespace PolytopeSet

/-- Part (a): a vertex `v` of a polytope is cut off from the other
vertices by a hyperplane `{g = δ}`, with `g w < δ < g v` for every other vertex `w`. -/
theorem exists_cutting_functional {X : Set E} (hX : PolytopeSet X) {v : E}
    (hv : v ∈ Set.extremePoints ℝ X) :
    ∃ (g : Module.Dual ℝ E) (δ : ℝ), δ < g v ∧ ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ := by
  have hface : IsFaceOf {v} X := ⟨convex_singleton v, isExtreme_singleton.2 hv⟩
  obtain ⟨ψ, hψ⟩ := hface.exists_eq_argmax hX (singleton_nonempty v)
  have hvmem : v ∈ {x ∈ X | ∀ y ∈ X, ψ y ≤ ψ x} := hψ ▸ mem_singleton v
  have hvmax : ∀ y ∈ X, ψ y ≤ ψ v := hvmem.2
  -- Every other vertex has a strictly smaller value.
  have hlt : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → ψ w < ψ v := by
    intro w hw hwv
    refine (hvmax w (extremePoints_subset hw)).lt_of_ne fun heq ↦ hwv ?_
    have : w ∈ ({v} : Set E) := hψ ▸ ⟨extremePoints_subset hw, fun y hy ↦ heq ▸ hvmax y hy⟩
    exact this
  set W := Set.extremePoints ℝ X \ {v}
  rcases W.eq_empty_or_nonempty with hW | hW
  · refine ⟨ψ, ψ v - 1, by linarith, fun w hw hwv ↦ ?_⟩
    exact absurd (hW ▸ (⟨hw, hwv⟩ : w ∈ W)) (notMem_empty w)
  · obtain ⟨w₀, hw₀, hmax⟩ := exists_max_image W ψ (hX.extremePoints_finite.subset sdiff_subset) hW
    have h₀ := hlt w₀ hw₀.1 hw₀.2
    refine ⟨ψ, (ψ v + ψ w₀) / 2, by linarith, fun w hw hwv ↦ ?_⟩
    have := hmax w ⟨hw, hwv⟩
    linarith

/-- The parameter `t_w = (g v - δ) / (g v - g w)` of the crossing point lies in `(0, 1)`. -/
theorem cut_param_mem {g : Module.Dual ℝ E} {δ : ℝ} {v w : E} (hδ : δ < g v)
    (hw : g w < δ) : 0 < (g v - δ) / (g v - g w) ∧ (g v - δ) / (g v - g w) < 1 :=
  ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- The point `q_w` of the line through `v` and `w` lies on the hyperplane `{g = δ}`. -/
theorem apply_lineMap_cut (g : Module.Dual ℝ E) (δ : ℝ) {v w : E} (hvw : g w ≠ g v) :
    g (AffineMap.lineMap v w ((g v - δ) / (g v - g w))) = δ := by
  have : g v - g w ≠ 0 := sub_ne_zero.2 hvw.symm
  rw [AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul]
  field_simp
  ring

/-- Part (b): the vertex figure `X ∩ {g = δ}` is the convex hull of the
points `q_w = lineMap v w ((g v - δ) / (g v - g w))` where the segments from `v` to the other
vertices `w` cross the cutting hyperplane. -/
theorem inter_hyperplane_eq_convexHull {X : Set E} (hX : PolytopeSet X) {v : E}
    (hv : v ∈ Set.extremePoints ℝ X) {g : Module.Dual ℝ E} {δ : ℝ} (hδ : δ < g v)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) :
    X ∩ {x | g x = δ} = convexHull ℝ ((fun w => AffineMap.lineMap v w ((g v - δ) / (g v - g w))) ''
      (Set.extremePoints ℝ X \ {v})) := by
  classical
  set q : E → E := fun w => AffineMap.lineMap v w ((g v - δ) / (g v - g w)) with hq
  have hconv : Convex ℝ (X ∩ {x | g x = δ}) :=
    hX.convex.inter (convex_hyperplane g.isLinear δ)
  refine subset_antisymm ?_ (convexHull_min ?_ hconv)
  swap
  · rintro _ ⟨w, ⟨hw, hwv⟩, rfl⟩
    have hgw := hW w hw hwv
    obtain ⟨h0, h1⟩ := cut_param_mem hδ hgw
    exact ⟨hX.convex.lineMap_mem (extremePoints_subset hv) (extremePoints_subset hw)
      ⟨h0.le, h1.le⟩, apply_lineMap_cut g δ (by linarith)⟩
  -- Write `p = ∑ l_y y` over the vertices and reweight by `μ_w = l_w / t_w`.
  rintro p ⟨hpX, hpδ⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset E, (V : Set E) = Set.extremePoints ℝ X :=
    ⟨_, hX.extremePoints_finite.coe_toFinset⟩
  rw [← hX.convexHull_extremePoints, ← hV, Finset.mem_convexHull'] at hpX
  obtain ⟨l, hl0, hl1, hlp⟩ := hpX
  have hWmem : ∀ w ∈ V.erase v, w ∈ Set.extremePoints ℝ X \ {v} := fun w hw ↦
    ⟨hV ▸ Finset.mem_coe.2 (Finset.mem_of_mem_erase hw), Finset.ne_of_mem_erase hw⟩
  have ha : 0 < g v - δ := sub_pos.2 hδ
  have hd : ∀ w ∈ V.erase v, 0 < g v - g w := fun w hw ↦ by
    have := hW w (hWmem w hw).1 (hWmem w hw).2
    linarith
  set μ : E → ℝ := fun w ↦ l w * (g v - g w) / (g v - δ) with hμ
  have hsum : ∑ w ∈ V.erase v, l w * (g v - g w) = g v - δ := by
    rw [Finset.sum_erase V (by simp : l v * (g v - g v) = 0)]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hl1, one_mul]
    rw [← hpδ, ← hlp, map_sum]
    simp [smul_eq_mul]
  have hμ1 : ∑ w ∈ V.erase v, μ w = 1 := by
    rw [hμ, ← Finset.sum_div, hsum, div_self ha.ne']
  have hμq : ∀ w ∈ V.erase v, μ w • q w = μ w • v + l w • (w - v) := by
    intro w hw
    simp only [hμ, hq, AffineMap.lineMap_apply_module', smul_add, smul_smul]
    rw [add_comm]
    congr 2
    field_simp [(hd w hw).ne', ha.ne']
  have hp : ∑ w ∈ V.erase v, μ w • q w = p := by
    rw [Finset.sum_congr rfl hμq, Finset.sum_add_distrib, ← Finset.sum_smul, hμ1, one_smul,
      Finset.sum_erase V (f := fun x ↦ l x • (x - v)) (by simp)]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hl1, one_smul, hlp]
    abel
  rw [← hp]
  refine (convex_convexHull ℝ _).sum_mem (fun w hw ↦ ?_) hμ1
    (fun w hw ↦ subset_convexHull ℝ _ ⟨w, hWmem w hw, rfl⟩)
  exact div_nonneg (mul_nonneg (hl0 w (Finset.mem_of_mem_erase hw)) (hd w hw).le) ha.le

/-- Part (b): the vertex figure `X ∩ {g = δ}` is a polytope. -/
theorem polytopeSet_inter_hyperplane {X : Set E} (hX : PolytopeSet X) {v : E}
    (hv : v ∈ Set.extremePoints ℝ X) {g : Module.Dual ℝ E} {δ : ℝ} (hδ : δ < g v)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) :
    PolytopeSet (X ∩ {x | g x = δ}) := by
  have hfin := (hX.extremePoints_finite.subset (sdiff_subset (t := {v}))).image
    (fun w ↦ AffineMap.lineMap v w ((g v - δ) / (g v - g w)))
  exact ⟨hfin.toFinset, by rw [hfin.coe_toFinset, hX.inter_hyperplane_eq_convexHull hv hδ hW]⟩

/-- Part (b): the vertex figure `X ∩ {g = δ}` is empty iff `X = {v}`. -/
theorem inter_hyperplane_nonempty_iff {X : Set E} (hX : PolytopeSet X) {v : E}
    (hv : v ∈ Set.extremePoints ℝ X) {g : Module.Dual ℝ E} {δ : ℝ} (hδ : δ < g v)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) :
    (X ∩ {x | g x = δ}).Nonempty ↔ X ≠ {v} := by
  refine ⟨?_, fun hXv ↦ ?_⟩
  · rintro ⟨x, hxX, hxδ⟩ rfl
    rw [mem_singleton_iff.1 hxX] at hxδ
    exact hδ.ne hxδ.symm
  · rw [hX.inter_hyperplane_eq_convexHull hv hδ hW, convexHull_nonempty_iff, image_nonempty]
    by_contra hW'
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hW'
    refine hXv (subset_antisymm ?_ (singleton_subset_iff.2 (extremePoints_subset hv)))
    rw [← hX.convexHull_extremePoints]
    exact convexHull_min hW' (convex_singleton v)

end PolytopeSet

end KalaiD5
