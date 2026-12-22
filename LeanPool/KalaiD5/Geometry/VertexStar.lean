/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.VertexFigureFaces
public import LeanPool.KalaiD5.Geometry.FaceInputs
public import LeanPool.KalaiD5.Rigidity.Induced

/-!
# Vertex stars span; the edge graph is connected

Setting of `KalaiD5.Geometry.VertexFigureFaces`: `X` is a polytope in a real vector space `E` (no
finite-dimension assumption), `v` a vertex, and `g w < δ < g v` for every other vertex `w`. With
`q_w = lineMap v w ((g v - δ) / (g v - g w))` and `N = {w | IsEdge X v w}`:
* `PolytopeSet.extremePoints_inter_hyperplane`: `V(X ∩ {g = δ}) = {q_w | w ∈ N}`, from the rank-`1`
  faces of `X/v` being the sections of the rank-`2` faces of `X` through `v`;
* `PolytopeSet.affineSpan_insert_setOf_isEdge`: `N ∪ {v}` affinely spans `aff X`;
* `IsFaceOf.affineSpan_insert_setOf_isEdge`: for every face `F ∋ v` (not only facets), the
  neighbours of `v` inside `F` together with `v` affinely span `aff F`;
* `PolytopeSet.reflTransGen_isEdge`: any two vertices are joined by a path of edges.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {v : E} {g : Module.Dual ℝ E}
  {δ : ℝ}

/-- The far endpoint of an edge `[v, w]` of `X` is a vertex of `X`. -/
theorem IsEdge.mem_extremePoints_right {w : E} (h : IsEdge X v w) :
    w ∈ Set.extremePoints ℝ X := by
  obtain ⟨-, hf⟩ := isEdge_iff_isFaceOf_segment.1 h
  have : w ∈ Set.extremePoints ℝ (segment ℝ v w) := by
    rw [extremePoints_segment]
    exact mem_insert_of_mem _ (mem_singleton w)
  exact (hf.extremePoints_eq ▸ this).2

namespace PolytopeSet

/-- The crossing point `q_w` of `[v, w]` lies on the segment `[v, w]` and on `{g = δ}`. -/
private theorem lineMap_cut_mem_segment_inter (hδ : δ < g v) {w : E} (hgw : g w < δ) :
    AffineMap.lineMap v w ((g v - δ) / (g v - g w)) ∈ segment ℝ v w ∩ {x | g x = δ} := by
  obtain ⟨h0, h1⟩ := cut_param_mem hδ hgw
  exact ⟨lineMap_mem_segment ℝ v w ⟨h0.le, h1.le⟩, apply_lineMap_cut g δ (hgw.trans hδ).ne⟩

/-- A vertex of `X ∩ {g = δ}` is the crossing point `q_w` of some edge `[v, w]` of `X`. -/
private theorem exists_isEdge_of_mem_extremePoints (hX : PolytopeSet X)
    (hv : v ∈ Set.extremePoints ℝ X) (hδ : δ < g v)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) {p : E}
    (hp : p ∈ Set.extremePoints ℝ (X ∩ {x | g x = δ})) :
    ∃ w, IsEdge X v w ∧ AffineMap.lineMap v w ((g v - δ) / (g v - g w)) = p := by
  have hface : IsFaceOf {p} (X ∩ {x | g x = δ}) := ⟨convex_singleton p, isExtreme_singleton.2 hp⟩
  obtain ⟨K, hK, hvK, hKp⟩ := hX.exists_isFaceOf_inter_hyperplane_eq hv hδ hW hface
  have hrank := Face.rank_inter_hyperplane_add_one hX hv hδ hW ⟨K, hK⟩ ⟨{p}, hface⟩ hvK hKp.symm
  have h1 : (⟨{p}, hface⟩ : Face (X ∩ {x | g x = δ})).rank = 1 :=
    (Face.rank_eq_one_iff (hX.polytopeSet_inter_hyperplane hv hδ hW) _).2 ⟨p, hp, rfl⟩
  obtain ⟨a, ha, b, hb, hab, hKab⟩ :=
    (Face.rank_eq_two_iff hX (⟨K, hK⟩ : Face X)).1 (by omega)
  change K = segment ℝ a b at hKab
  have hvab : v ∈ Set.extremePoints ℝ (segment ℝ a b) := by
    rw [← hKab, hK.extremePoints_eq]
    exact ⟨hvK, hv⟩
  rw [extremePoints_segment] at hvab
  -- Orient the segment so that `v` is its first endpoint.
  obtain ⟨w, hw, hvw, hKvw⟩ : ∃ w ∈ Set.extremePoints ℝ X, v ≠ w ∧ K = segment ℝ v w := by
    rcases hvab with rfl | rfl
    · exact ⟨b, hb, hab, hKab⟩
    · exact ⟨a, ha, hab.symm, hKab.trans (segment_symm ℝ _ _)⟩
  have hgw := hW w hw hvw.symm
  have hq := lineMap_cut_mem_segment_inter hδ hgw
  rw [← hKvw, hKp] at hq
  exact ⟨w, isEdge_iff_isFaceOf_segment.2 ⟨hvw, hKvw ▸ hK⟩, mem_singleton_iff.1 hq⟩

/-- The crossing point `q_w` of an edge `[v, w]` of `X` is a vertex of `X ∩ {g = δ}`. -/
private theorem lineMap_cut_mem_extremePoints (hX : PolytopeSet X)
    (hv : v ∈ Set.extremePoints ℝ X) (hδ : δ < g v)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) {w : E} (hw : IsEdge X v w) :
    AffineMap.lineMap v w ((g v - δ) / (g v - g w)) ∈
      Set.extremePoints ℝ (X ∩ {x | g x = δ}) := by
  obtain ⟨hvw, hseg⟩ := isEdge_iff_isFaceOf_segment.1 hw
  have hgw := hW w hw.mem_extremePoints_right hvw.symm
  have hq := lineMap_cut_mem_segment_inter hδ hgw
  have hKface : IsFaceOf (segment ℝ v w ∩ {x | g x = δ}) (X ∩ {x | g x = δ}) :=
    hseg.inter_convex (convex_hyperplane g.isLinear δ)
  let K : Face X := ⟨segment ℝ v w, hseg⟩
  let K' : Face (X ∩ {x | g x = δ}) := ⟨_, hKface⟩
  have hrank := Face.rank_inter_hyperplane_add_one hX hv hδ hW K K'
    (left_mem_segment ℝ v w) rfl
  have h2 : K.rank = 2 := (K.rank_eq_two_iff_of_coe_eq_segment rfl).2 hvw
  obtain ⟨u, hu, hK'u⟩ := (Face.rank_eq_one_iff (hX.polytopeSet_inter_hyperplane hv hδ hW) K').1
    (by omega)
  have : AffineMap.lineMap v w ((g v - δ) / (g v - g w)) = u := by
    have hmem : AffineMap.lineMap v w ((g v - δ) / (g v - g w)) ∈ (K' : Set E) := hq
    rwa [hK'u, mem_singleton_iff] at hmem
  exact this ▸ hu

/-- (1) The vertices of the vertex figure `X / v = X ∩ {g = δ}` are the sections
`q_w = lineMap v w ((g v - δ) / (g v - g w))` of the edges `[v, w]` of `X` at `v`
(the description of the vertex figure used below). -/
theorem extremePoints_inter_hyperplane (hX : PolytopeSet X) (hv : v ∈ Set.extremePoints ℝ X)
    (hδ : δ < g v) (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) :
    Set.extremePoints ℝ (X ∩ {x | g x = δ}) =
      (fun w => AffineMap.lineMap v w ((g v - δ) / (g v - g w))) '' {w | IsEdge X v w} := by
  ext p
  constructor
  · intro hp
    obtain ⟨w, hw, rfl⟩ := exists_isEdge_of_mem_extremePoints hX hv hδ hW hp
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact lineMap_cut_mem_extremePoints hX hv hδ hW hw

/-- The vertex figure is the convex hull of the sections of the edges at `v`. -/
theorem inter_hyperplane_eq_convexHull_isEdge (hX : PolytopeSet X)
    (hv : v ∈ Set.extremePoints ℝ X) (hδ : δ < g v)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) :
    X ∩ {x | g x = δ} = convexHull ℝ
      ((fun w => AffineMap.lineMap v w ((g v - δ) / (g v - g w))) '' {w | IsEdge X v w}) := by
  rw [← hX.extremePoints_inter_hyperplane hv hδ hW,
    (hX.polytopeSet_inter_hyperplane hv hδ hW).convexHull_extremePoints]

/-- Every vertex of `X` lies in the affine span of `v` and its neighbours. -/
private theorem mem_affineSpan_insert_setOf_isEdge (hX : PolytopeSet X)
    (hv : v ∈ Set.extremePoints ℝ X) {w : E} (hw : w ∈ Set.extremePoints ℝ X) :
    w ∈ affineSpan ℝ (insert v {w | IsEdge X v w}) := by
  obtain ⟨g, δ, hδ, hW⟩ := hX.exists_cutting_functional hv
  set S := insert v {w | IsEdge X v w}
  have hvS : v ∈ affineSpan ℝ S := subset_affineSpan ℝ S (mem_insert v _)
  have hq : ∀ w' ∈ {w | IsEdge X v w},
      AffineMap.lineMap v w' ((g v - δ) / (g v - g w')) ∈ affineSpan ℝ S := fun w' hw' ↦
    AffineMap.lineMap_mem _ hvS (subset_affineSpan ℝ S (mem_insert_of_mem v hw'))
  by_cases hwv : w = v
  · rwa [hwv]
  obtain ⟨h0, -⟩ := cut_param_mem hδ (hW w hw hwv)
  set t := (g v - δ) / (g v - g w)
  have hqX : AffineMap.lineMap v w t ∈ X ∩ {x | g x = δ} :=
    ⟨hX.convex.lineMap_mem (extremePoints_subset hv) (extremePoints_subset hw)
      ⟨h0.le, (cut_param_mem hδ (hW w hw hwv)).2.le⟩,
      apply_lineMap_cut g δ ((hW w hw hwv).trans hδ).ne⟩
  rw [hX.inter_hyperplane_eq_convexHull_isEdge hv hδ hW] at hqX
  have hqS : AffineMap.lineMap v w t ∈ affineSpan ℝ S :=
    convexHull_min (by rintro _ ⟨w', hw', rfl⟩; exact hq w' hw') (affineSpan ℝ S).convex hqX
  have hw' : w = AffineMap.lineMap v (AffineMap.lineMap v w t) t⁻¹ := by
    rw [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ h0.ne', AffineMap.lineMap_apply_one]
  rw [hw']
  exact AffineMap.lineMap_mem _ hvS hqS

/-- (2) A vertex `v` of a polytope `X` and its neighbours affinely span
`aff X`. -/
theorem affineSpan_insert_setOf_isEdge (hX : PolytopeSet X) (hv : v ∈ Set.extremePoints ℝ X) :
    affineSpan ℝ (insert v {w | IsEdge X v w}) = affineSpan ℝ X := by
  refine le_antisymm (affineSpan_mono ℝ (insert_subset (extremePoints_subset hv) ?_))
    (affineSpan_le.2 ?_)
  · exact fun w hw ↦ hw.mem_and_mem.2
  · exact hX.convexHull_extremePoints.symm.subset.trans
      (convexHull_min (fun w hw ↦ mem_affineSpan_insert_setOf_isEdge hX hv hw)
        (affineSpan ℝ _).convex)

end PolytopeSet

namespace IsFaceOf

/-- (3) For every face `F ∋ v` (not only facets), the
neighbours of `v` in `F` and `v` affinely span `aff F`. -/
theorem affineSpan_insert_setOf_isEdge (hX : PolytopeSet X) {F : Set E} (hF : IsFaceOf F X)
    (hv : v ∈ Set.extremePoints ℝ X) (hvF : v ∈ F) :
    affineSpan ℝ (insert v {w | IsEdge X v w ∧ w ∈ F}) = affineSpan ℝ F := by
  have hvF' : v ∈ Set.extremePoints ℝ F := hF.extremePoints_eq ▸ ⟨hvF, hv⟩
  rw [← (hF.polytopeSet hX).affineSpan_insert_setOf_isEdge hvF']
  congr 2
  ext w
  refine ⟨fun ⟨hw, hwF⟩ ↦ ?_, fun hw ↦ ⟨?_, hw.mem_and_mem.2⟩⟩
  · exact (isEdge_face_iff ⟨F, hF⟩ hvF hwF).2 hw
  · exact (isEdge_face_iff ⟨F, hF⟩ hvF hw.mem_and_mem.2).1 hw

end IsFaceOf

namespace PolytopeSet

/-- A vertex `v` of `X` with a vertex `u` of larger `μ`-value has a neighbour `w` with
`μ v < μ w`. -/
theorem exists_isEdge_lt (hX : PolytopeSet X) (hv : v ∈ Set.extremePoints ℝ X)
    (μ : Module.Dual ℝ E) {u : E} (hu : u ∈ Set.extremePoints ℝ X) (huv : μ v < μ u) :
    ∃ w, IsEdge X v w ∧ μ v < μ w := by
  obtain ⟨g, δ, hδ, hW⟩ := hX.exists_cutting_functional hv
  have hne : u ≠ v := fun h ↦ huv.ne (by rw [h])
  have hgu := hW u hu hne
  obtain ⟨h0, h1⟩ := cut_param_mem hδ hgu
  set t := (g v - δ) / (g v - g u)
  have hqX : AffineMap.lineMap v u t ∈ X ∩ {x | g x = δ} :=
    ⟨hX.convex.lineMap_mem (extremePoints_subset hv) (extremePoints_subset hu) ⟨h0.le, h1.le⟩,
      apply_lineMap_cut g δ (hgu.trans hδ).ne⟩
  have hμ : ∀ w, μ (AffineMap.lineMap v w ((g v - δ) / (g v - g w))) =
      μ v + (g v - δ) / (g v - g w) * (μ w - μ v) := fun w ↦ by
    rw [AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul]
    ring
  rw [hX.inter_hyperplane_eq_convexHull_isEdge hv hδ hW] at hqX
  by_contra! hall
  have hsub : (fun w => AffineMap.lineMap v w ((g v - δ) / (g v - g w))) ''
      {w | IsEdge X v w} ⊆ {x | μ x ≤ μ v} := by
    rintro _ ⟨w, hw, rfl⟩
    have hgw := hW w hw.mem_extremePoints_right (isEdge_iff_isFaceOf_segment.1 hw).1.symm
    obtain ⟨hw0, -⟩ := cut_param_mem hδ hgw
    have := hall w hw
    change μ _ ≤ μ v
    rw [hμ w]
    nlinarith
  have := convexHull_min hsub (convex_halfSpace_le μ.isLinear (μ v)) hqX
  have h2 : μ (AffineMap.lineMap v u t) ≤ μ v := this
  rw [hμ u] at h2
  nlinarith

/-- (4) Any two vertices of a polytope are joined by a path along its
edges. -/
theorem reflTransGen_isEdge (hX : PolytopeSet X) {v w : E} (hv : v ∈ Set.extremePoints ℝ X)
    (hw : w ∈ Set.extremePoints ℝ X) : Relation.ReflTransGen (IsEdge X) v w := by
  classical
  have hfin := hX.extremePoints_finite
  obtain ⟨μ, hμ⟩ := exists_dual_injOn_of_finite hfin
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ μ hfin ⟨v, hv⟩
  -- every vertex is joined to the top vertex `m`
  have key : ∀ n : ℕ, ∀ u ∈ Set.extremePoints ℝ X,
      (hfin.toFinset.filter (fun x ↦ μ u < μ x)).card = n →
      Relation.ReflTransGen (IsEdge X) u m := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u hu hn
      by_cases hum : u = m
      · rw [hum]
      have hlt : μ u < μ m := lt_of_le_of_ne (hmax u hu) fun h ↦ hum (hμ hu hm h)
      obtain ⟨w, hedge, huw⟩ := exists_isEdge_lt hX hu μ hm hlt
      have hwX := hedge.mem_extremePoints_right
      refine Relation.ReflTransGen.head hedge (ih _ ?_ w hwX rfl)
      rw [← hn]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx ↦ ?_).2 ⟨w, ?_, ?_⟩)
      · simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, huw.trans hx.2⟩
      · simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨hwX, huw⟩
      · simp
  have : Std.Symm (IsEdge X) := ⟨fun _ _ h ↦ h.symm⟩
  exact (key _ v hv rfl).trans (symm_of (Relation.ReflTransGen (IsEdge X)) (key _ w hw rfl))

end PolytopeSet

end KalaiD5
