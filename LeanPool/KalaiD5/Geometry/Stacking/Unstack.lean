/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import LeanPool.KalaiD5.Counting.DegreeBounds
public import LeanPool.KalaiD5.Geometry.Stacking
public import LeanPool.KalaiD5.Geometry.VertexRemoval
public import LeanPool.KalaiD5.Geometry.VertexStar

/-!
# Unstacking a simple vertex: edge coordinates and the cut

The first half of the unstacking lemma: this file proves steps (1)–(6) and
`KalaiD5/Geometry/Stacking/UnstackFacets.lean` steps (7)–(9). One chooses edge coordinates at `w`
in which `w = 0` and its neighbours are the coordinate unit vectors; the tangent cone is the
nonnegative orthant; every vertex other than `w` and its neighbours has coordinate sum greater than
one; cutting at coordinate sum one introduces no new vertices.

Let `X` be a polytope in a real vector space `E` (no topology, no finite dimension), `d = dim X`,
`w` a vertex of `X` lying in exactly `d` edges (`hsimple`), `N = {u | IsEdge X w u}` its
neighbours and `Y = conv (V(X) \ {w})`. The hypothesis `hns` says that `X` does not have `d + 1`
vertices.
* (1) `PolytopeSet.ncard_setOf_isEdge_of_simple`: `|N| = d`.
* (2)–(4), (6) `PolytopeSet.exists_unstack_coords`: affine edge coordinates `μ` with `μ w = 0`
  and `μ u = e_u` for `u ∈ N`, which recover every point of `aff X`; `μ ≥ 0` on `X` (the tangent
  cone, via the vertex figure); the neighbour functional `φ = c + 1 - Σ_u μ_u` on `aff X`, with
  `φ w = c + 1` and `φ = c` on `N`; `φ < c` at the other vertices; and the cut
  `X ∩ {φ ≤ c} = Y`.
* (5) `PolytopeSet.affineSpan_convexHull_diff_singleton_of_simple` (`aff Y = aff X`),
  `PolytopeSet.exists_simplex_convexHull_setOf_isEdge` (`conv N` is a simplex),
  `PolytopeSet.exists_facet_convexHull_setOf_isEdge` (`conv N` is a facet of `Y`) and
  `PolytopeSet.exists_beyond_convexHull_setOf_isEdge` (`φ` exposes `conv N` in `Y` and is larger
  at `w`: the field `IsStacking.beyond`).

The coordinates come from the basis `u - w`, `u ∈ N`, of `vectorSpan ℝ X` (`d` vectors spanning a
`d`-dimensional space, `basisOfTopLeSpanOfCardEqFinrank`), extended linearly from `vectorSpan ℝ X`
to `E` (`LinearMap.exists_extend`). The vertices of `Y` are `V(X) \ {w}`
(`PolytopeSet.extremePoints_convexHull_diff_singleton`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {w : E}

/-! ### Convex combinations relative to a base point -/

/-- `w + Σ a_i (p_i - w)` with nonnegative weights of sum one lies in `conv (range p)`. -/
private theorem add_sum_smul_sub_mem_convexHull {ι : Type*} [Fintype ι] (p : ι → E) (w : E)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) :
    w + ∑ i, a i • (p i - w) ∈ convexHull ℝ (range p) := by
  have h : w + ∑ i, a i • (p i - w) = ∑ i, a i • p i := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul]
    abel
  rw [h]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ ha i) hs
    fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩

/-- `w + Σ a_i (p_i - w)` with nonnegative weights of sum at most one lies in
`conv ({w} ∪ range p)`. -/
private theorem add_sum_smul_sub_mem_convexHull_insert {ι : Type*} [Fintype ι] (p : ι → E)
    (w : E) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i ≤ 1) :
    w + ∑ i, a i • (p i - w) ∈ convexHull ℝ (insert w (range p)) := by
  let q : Option ι → E := fun o ↦ o.elim w p
  let b : Option ι → ℝ := fun o ↦ o.elim (1 - ∑ i, a i) a
  have h : w + ∑ i, a i • (p i - w) = ∑ o, b o • q o := by
    rw [Fintype.sum_option]
    simp only [b, q, Option.elim_none, Option.elim_some, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, sub_smul, one_smul]
    abel
  rw [h]
  refine (convex_convexHull ℝ _).sum_mem (fun o _ ↦ ?_) ?_ fun o _ ↦ ?_
  · cases o with
    | none => exact sub_nonneg.2 hs
    | some i => exact ha i
  · rw [Fintype.sum_option]
    simp [b]
  · cases o with
    | none => exact subset_convexHull ℝ _ (mem_insert w _)
    | some i => exact subset_convexHull ℝ _ (mem_insert_of_mem w ⟨i, rfl⟩)

/-- The affine map `x ↦ L (x - w)`. -/
private def subCoords {F : Type*} [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (w : E) :
    E →ᵃ[ℝ] F where
  toFun x := L (x - w)
  linear := L
  map_vadd' p v := by simp [vadd_eq_add, add_sub_assoc, map_add]

namespace PolytopeSet

/-! ### Step (1): the number of neighbours -/

/-- Step (1) of the unstacking lemma: a vertex `w` lying in exactly `d = dim X` edges has `d`
neighbours, since the faces of rank `2` through `w` are the segments `[w, u]`, `u ∈ N`, injectively
(`PolytopeSet.natCard_edges_mem_eq_ncard_isEdge`). -/
theorem ncard_setOf_isEdge_of_simple (hX : PolytopeSet X) (hw : w ∈ extremePoints ℝ X)
    (hsimple : Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} =
      finrank ℝ (vectorSpan ℝ X)) :
    {u | IsEdge X w u}.ncard = finrank ℝ (vectorSpan ℝ X) :=
  (hX.natCard_edges_mem_eq_ncard_isEdge hw).symm.trans hsimple

/-- The neighbours of `w` are vertices other than `w`. -/
private theorem setOf_isEdge_subset_diff : {u | IsEdge X w u} ⊆ extremePoints ℝ X \ {w} :=
  fun _ hu ↦ ⟨IsEdge.mem_extremePoints_right hu,
    fun h ↦ (isEdge_iff_isFaceOf_segment.1 hu).1 (mem_singleton_iff.1 h).symm⟩

/-- The neighbours of `w` are finitely many. -/
private theorem finite_setOf_isEdge (hX : PolytopeSet X) : {u | IsEdge X w u}.Finite :=
  hX.extremePoints_finite.subset fun _ hu ↦ IsEdge.mem_extremePoints_right hu

/-- A vertex `w` without neighbours is the only vertex: `aff X = aff {w}`. -/
private theorem eq_of_setOf_isEdge_eq_empty (hX : PolytopeSet X) (hw : w ∈ extremePoints ℝ X)
    (hN : {u | IsEdge X w u} = ∅) {v : E} (hv : v ∈ extremePoints ℝ X) : v = w := by
  have h := hX.affineSpan_insert_setOf_isEdge hw
  rw [hN, insert_empty_eq] at h
  have hv' : v ∈ affineSpan ℝ ({w} : Set E) :=
    h ▸ subset_affineSpan ℝ X (extremePoints_subset hv)
  exact (AffineSubspace.mem_affineSpan_singleton ℝ E).1 hv'

/-! ### Step (2): edge coordinates and the neighbour functional -/

open scoped Classical in
/-- Step (2): the vectors `u - w`, `u ∈ N`, form a basis of `vectorSpan ℝ X`, so some linear map
`L : E → (N → ℝ)` sends `u - w` to `e_u` and recovers every vector of `vectorSpan ℝ X` from its
coordinates; and `φ = -Σ_u L_u` satisfies `φ x = φ w - Σ_u L (x - w) u`. -/
private theorem exists_edgeCoords (hX : PolytopeSet X) (hw : w ∈ extremePoints ℝ X)
    (hsimple : Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} =
      finrank ℝ (vectorSpan ℝ X)) [Fintype {u // IsEdge X w u}] :
    ∃ (L : E →ₗ[ℝ] ({u // IsEdge X w u} → ℝ)) (φ : Module.Dual ℝ E),
      (∀ u v : {u // IsEdge X w u}, L ((u : E) - w) v = if u = v then 1 else 0) ∧
      (∀ x ∈ vectorSpan ℝ X, x = ∑ u, L x u • ((u : E) - w)) ∧
      ∀ x, φ x = φ w - ∑ u, L (x - w) u := by
  set W := vectorSpan ℝ X with hW
  have hmem : ∀ u : {u // IsEdge X w u}, (u : E) - w ∈ W := fun u ↦
    vsub_mem_vectorSpan ℝ (extremePoints_subset u.property.mem_extremePoints_right)
      (extremePoints_subset hw)
  let b : {u // IsEdge X w u} → W := fun u ↦ ⟨(u : E) - w, hmem u⟩
  have hspan : Submodule.span ℝ (range fun u : {u // IsEdge X w u} ↦ (u : E) - w) = W := by
    rw [hW, ← direction_affineSpan, ← hX.affineSpan_insert_setOf_isEdge hw, direction_affineSpan,
      vectorSpan_eq_span_vsub_set_right ℝ (mem_insert w _), image_insert_eq, vsub_self,
      Submodule.span_insert_zero]
    congr 1
    ext x
    simp [vsub_eq_sub]
  have hle : ⊤ ≤ Submodule.span ℝ (range b) := by
    refine le_of_eq (Submodule.map_injective_of_injective W.injective_subtype ?_)
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← range_comp]
    exact hspan.symm
  have hcard : Fintype.card {u // IsEdge X w u} = finrank ℝ W := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_coe_set_eq {u | IsEdge X w u}).trans
      (ncard_setOf_isEdge_of_simple hX hw hsimple)
  let B := basisOfTopLeSpanOfCardEqFinrank b hle hcard
  have hB : ∀ u, (B u : E) = (u : E) - w := fun u ↦ by
    simp [B, coe_basisOfTopLeSpanOfCardEqFinrank, b]
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (Finsupp.lcoeFun ∘ₗ B.repr.toLinearMap)
  have hgW : ∀ x : W, g x = B.repr x := fun x ↦ LinearMap.congr_fun hg x
  refine ⟨g, -∑ u, (LinearMap.proj u).comp g, fun u v ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have h : (u : E) - w = (B u : W) := (hB u).symm
    rw [h, hgW, B.repr_self, Finsupp.single_apply]
    simp only [eq_comm]
  · calc x = ((∑ u, B.repr ⟨x, hx⟩ u • B u : W) : E) := by rw [B.sum_repr]
      _ = ∑ u, g x u • ((u : E) - w) := by
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Submodule.coe_smul, hB, show g x = B.repr ⟨x, hx⟩ from hgW ⟨x, hx⟩]
  · simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, map_sub, Pi.sub_apply, Finset.sum_sub_distrib]
    ring

/-! ### Steps (3), (4) and (6): the tangent cone, the far vertices and the cut -/

section Coords

variable [DecidableEq E] [Fintype {u // IsEdge X w u}] {L : E →ₗ[ℝ] ({u // IsEdge X w u} → ℝ)}
  (hX : PolytopeSet X) (hw : w ∈ extremePoints ℝ X)
  (hL : ∀ u v : {u // IsEdge X w u}, L ((u : E) - w) v = if u = v then 1 else 0)
  (hrepr : ∀ x ∈ vectorSpan ℝ X, x = ∑ u, L x u • ((u : E) - w))

include hL in
/-- The coordinate sum of a neighbour is one. -/
private theorem sum_edgeCoords_neighbour (u : {u // IsEdge X w u}) :
    ∑ v, L ((u : E) - w) v = 1 := by
  simp [hL]

include hX hw hL

omit [Fintype {u // IsEdge X w u}] in
/-- Step (3), the tangent cone: the edge coordinates `L (x - w)` are nonnegative on `X`. The
vertex figure `X ∩ {g = δ}` is the convex hull of points `w + t_u (u - w)`, `0 < t_u < 1`, with
coordinates `t_u e_u ≥ 0`; and each vertex `v ≠ w` is `w + (q_v - w) / s` for a point `q_v` of the
vertex figure and some `s > 0`. -/
private theorem edgeCoords_nonneg {x : E} (hx : x ∈ X) : 0 ≤ L (x - w) := by
  obtain ⟨g, δ, hδ, hW⟩ := hX.exists_cutting_functional hw
  have hconv : Convex ℝ {x : E | 0 ≤ L (x - w)} := (convex_Ici 0).affine_preimage (subCoords L w)
  have hlm : ∀ (v : E) (t : ℝ), L (AffineMap.lineMap w v t - w) = t • L (v - w) := fun v t ↦ by
    rw [show AffineMap.lineMap w v t - w = t • (v - w) from AffineMap.lineMap_vsub_left w v t,
      map_smul]
  have hfig : X ∩ {x | g x = δ} ⊆ {x : E | 0 ≤ L (x - w)} := by
    rw [hX.inter_hyperplane_eq_convexHull_isEdge hw hδ hW]
    refine convexHull_min ?_ hconv
    rintro _ ⟨u, hu, rfl⟩
    have ht := (cut_param_mem hδ (hW u (IsEdge.mem_extremePoints_right hu)
      (isEdge_iff_isFaceOf_segment.1 hu).1.symm)).1
    rw [mem_ofPred_eq, hlm]
    refine smul_nonneg ht.le (Pi.le_def.2 fun v ↦ ?_)
    rw [Pi.zero_apply, show u = ((⟨u, hu⟩ : {u // IsEdge X w u}) : E) from rfl, hL]
    split_ifs <;> norm_num
  rw [← hX.convexHull_extremePoints] at hx
  refine convexHull_min (fun v hv ↦ ?_) hconv hx
  by_cases hvw : v = w
  · rw [mem_ofPred_eq, hvw, sub_self, map_zero]
  have hgv := hW v hv hvw
  obtain ⟨hs0, hs1⟩ := cut_param_mem hδ hgv
  have hq : AffineMap.lineMap w v ((g w - δ) / (g w - g v)) ∈ X ∩ {x | g x = δ} :=
    ⟨hX.convex.lineMap_mem (extremePoints_subset hw) (extremePoints_subset hv) ⟨hs0.le, hs1.le⟩,
      apply_lineMap_cut g δ (hgv.trans hδ).ne⟩
  have h := hfig hq
  rw [mem_ofPred_eq, hlm] at h
  exact Pi.le_def.2 fun u ↦ (mul_nonneg_iff_of_pos_left hs0).1 (by simpa using Pi.le_def.1 h u)

include hrepr

/-- Step (4): a vertex `v ∉ N ∪ {w}` has coordinate sum greater than one; otherwise `v` is a convex
combination of `N ∪ {w}`, hence one of these points, being a vertex of `X`. -/
private theorem one_lt_sum_edgeCoords {v : E} (hv : v ∈ extremePoints ℝ X) (hvw : v ≠ w)
    (hvN : ¬ IsEdge X w v) : 1 < ∑ u, L (v - w) u := by
  by_contra! hle
  have hnn := edgeCoords_nonneg hX hw hL (extremePoints_subset hv)
  have hmem := add_sum_smul_sub_mem_convexHull_insert (fun u : {u // IsEdge X w u} ↦ (u : E)) w
    (fun u ↦ Pi.le_def.1 hnn u) hle
  rw [← hrepr (v - w) (vsub_mem_vectorSpan ℝ (extremePoints_subset hv) (extremePoints_subset hw)),
    add_sub_cancel, Subtype.range_coe_subtype] at hmem
  have hsub : convexHull ℝ (insert w {u | IsEdge X w u}) ⊆ X :=
    convexHull_min (insert_subset (extremePoints_subset hw)
      fun u hu ↦ extremePoints_subset (IsEdge.mem_extremePoints_right hu)) hX.convex
  rcases extremePoints_convexHull_subset
      (inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hmem, hv⟩) with h | h
  · exact hvw h
  · exact hvN h

/-- For `x ∈ X` with coordinate sum `σ > 0`, the point `w + (x - w) / σ` of the ray from `w`
through `x` has nonnegative coordinates of sum one, so it lies in `conv N`. -/
private theorem lineMap_inv_mem_convexHull {x : E} (hx : x ∈ X) (hσ : 0 < ∑ u, L (x - w) u) :
    AffineMap.lineMap w x (∑ u, L (x - w) u)⁻¹ ∈ convexHull ℝ {u | IsEdge X w u} := by
  have hnn := edgeCoords_nonneg hX hw hL hx
  set σ := ∑ u, L (x - w) u
  have h := add_sum_smul_sub_mem_convexHull (fun u : {u // IsEdge X w u} ↦ (u : E)) w
    (a := fun u ↦ σ⁻¹ * L (x - w) u)
    (fun u ↦ mul_nonneg (inv_nonneg.2 hσ.le) (Pi.le_def.1 hnn u))
    (by rw [← Finset.mul_sum, inv_mul_cancel₀ hσ.ne'])
  rw [Subtype.range_coe_subtype] at h
  convert h using 1
  conv_lhs => rw [AffineMap.lineMap_apply_module',
    hrepr (x - w) (vsub_mem_vectorSpan ℝ hx (extremePoints_subset hw))]
  rw [Finset.smul_sum, add_comm]
  simp only [smul_smul]

/-- Step (6), the cut: `X ∩ {φ ≤ φ w - 1} = Y`. For `x ∈ X` with `φ x ≤ φ w - 1`, write
`x ∈ [w, y]` with `y ∈ Y`; the point `z = w + (x - w) / σ(x)` lies in `conv N ⊆ Y`, between `w`
and `x`, so `x ∈ [z, y] ⊆ Y`. -/
private theorem inter_le_eq_convexHull {φ : Module.Dual ℝ E}
    (hφ : ∀ x, φ x = φ w - ∑ u, L (x - w) u) :
    X ∩ {x | φ x ≤ φ w - 1} = convexHull ℝ (extremePoints ℝ X \ {w}) := by
  set Y := convexHull ℝ (extremePoints ℝ X \ {w})
  have hle : ∀ v ∈ extremePoints ℝ X \ {w}, φ v ≤ φ w - 1 := by
    rintro v ⟨hv, hvw⟩
    rw [hφ]
    by_cases hvN : IsEdge X w v
    · linarith [sum_edgeCoords_neighbour hL ⟨v, hvN⟩]
    · linarith [one_lt_sum_edgeCoords hX hw hL hrepr hv hvw hvN]
  refine Subset.antisymm ?_ (subset_inter (hX.convexHull_diff_singleton_subset w)
    (convexHull_min hle (convex_halfSpace_le φ.isLinear _)))
  rintro x ⟨hx, hxφ⟩
  have hσ : 1 ≤ ∑ u, L (x - w) u := by
    rw [mem_ofPred_eq, hφ] at hxφ
    linarith
  have hz := convexHull_mono setOf_isEdge_subset_diff
    (lineMap_inv_mem_convexHull hX hw hL hrepr hx (zero_lt_one.trans_le hσ))
  have hXY : X ⊆ convexHull ℝ (insert w Y) := by
    refine hX.convexHull_extremePoints.symm.subset.trans (convexHull_mono fun v hv ↦ ?_)
    by_cases hvw : v = w
    · exact hvw ▸ mem_insert v Y
    · exact mem_insert_of_mem w (subset_convexHull ℝ _ ⟨hv, hvw⟩)
  obtain ⟨y, hy, a, b, ha, hb, hab, hxy⟩ :=
    exists_mem_segment (convex_convexHull ℝ _) ⟨_, hz⟩ (hXY hx)
  have hwxy : Wbtw ℝ w x y := mem_segment_iff_wbtw.1 ⟨a, b, ha, hb, hab, hxy⟩
  have hwzx : Wbtw ℝ w (AffineMap.lineMap w x (∑ u, L (x - w) u)⁻¹) x :=
    wbtw_lineMap_iff.2 (Or.inr ⟨inv_nonneg.2 (zero_le_one.trans hσ), inv_le_one_of_one_le₀ hσ⟩)
  exact (convex_convexHull ℝ _).mem_of_wbtw (hwxy.trans_left_right hwzx) hz hy

end Coords

open scoped Classical in
/-- Steps (2)–(4) and (6) of the unstacking lemma, the edge coordinates. There are an affine map
`μ : E → (N → ℝ)`, a functional `φ` and a level `c` such that: `μ w = 0` and `μ u = e_u` for every
neighbour `u`; `μ ≥ 0` on `X` (the tangent cone is the nonnegative orthant); `μ` recovers every
point of `aff X`; on `aff X`, `φ = c + 1 - Σ_u μ_u`, so the neighbour hyperplane `{φ = c}` is
coordinate sum one, and `φ w = c + 1`; every vertex other than `w` and its neighbours has `φ < c`
(coordinate sum greater than one); and the cut at `φ = c` leaves exactly `Y = conv (V(X) \ {w})`. -/
theorem exists_unstack_coords (hX : PolytopeSet X) (hw : w ∈ extremePoints ℝ X)
    (hsimple : Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} =
      finrank ℝ (vectorSpan ℝ X)) :
    ∃ (μ : E →ᵃ[ℝ] ({u // IsEdge X w u} → ℝ)) (φ : Module.Dual ℝ E) (c : ℝ),
      μ w = 0 ∧
      (∀ u v : {u // IsEdge X w u}, μ (u : E) v = if u = v then 1 else 0) ∧
      (∀ x ∈ X, ∀ u, 0 ≤ μ x u) ∧
      (∀ x ∈ affineSpan ℝ X, x = w + ∑ᶠ u, μ x u • ((u : E) - w)) ∧
      (∀ x ∈ affineSpan ℝ X, φ x = c + 1 - ∑ᶠ u, μ x u) ∧
      φ w = c + 1 ∧
      (∀ v ∈ extremePoints ℝ X, v ≠ w → ¬ IsEdge X w v → φ v < c) ∧
      X ∩ {x | φ x ≤ c} = convexHull ℝ (extremePoints ℝ X \ {w}) := by
  have : Finite {u // IsEdge X w u} := (finite_setOf_isEdge hX).to_subtype
  have := Fintype.ofFinite {u // IsEdge X w u}
  obtain ⟨L, φ, hL, hrepr, hφ⟩ := exists_edgeCoords hX hw hsimple
  refine ⟨subCoords L w, φ, φ w - 1, show L (w - w) = 0 by rw [sub_self, map_zero], hL,
    fun x hx u ↦ Pi.le_def.1 (edgeCoords_nonneg hX hw hL hx) u, fun x hx ↦ ?_, fun x _ ↦ ?_,
    by ring, fun v hv hvw hvN ↦ ?_, inter_le_eq_convexHull hX hw hL hrepr hφ⟩
  · have hxw : x - w ∈ vectorSpan ℝ X := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ X (extremePoints_subset hw))
    rw [finsum_eq_sum_of_fintype]
    exact (add_sub_cancel w x).symm.trans (congrArg (w + ·) (hrepr _ hxw))
  · rw [finsum_eq_sum_of_fintype, hφ x]
    change φ w - ∑ u, L (x - w) u = φ w - 1 + 1 - ∑ u, L (x - w) u
    ring
  · rw [hφ v]
    linarith [one_lt_sum_edgeCoords hX hw hL hrepr hv hvw hvN]

/-! ### Step (5): `Y`, `conv N` and the beyond condition -/

section Five

variable (hX : PolytopeSet X) (hns : (extremePoints ℝ X).ncard ≠ finrank ℝ (vectorSpan ℝ X) + 1)
  (hw : w ∈ extremePoints ℝ X)
  (hsimple : Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} = finrank ℝ (vectorSpan ℝ X))

include hX hw hsimple

include hns in
/-- `X` has a vertex `v ∉ N ∪ {w}`, since `|N ∪ {w}| = d + 1 ≠ f_0(X)`. -/
private theorem exists_far_vertex : ∃ v ∈ extremePoints ℝ X, v ≠ w ∧ ¬ IsEdge X w v := by
  by_contra! h
  refine hns ?_
  have hV : extremePoints ℝ X = insert w {u | IsEdge X w u} := by
    refine Subset.antisymm (fun v hv ↦ ?_) (insert_subset hw fun u hu ↦ hu.mem_extremePoints_right)
    by_cases hvw : v = w
    · exact hvw ▸ mem_insert v _
    · exact mem_insert_of_mem w (h v hv hvw)
  rw [hV, ncard_insert_of_notMem (fun h ↦ (setOf_isEdge_subset_diff h).2 rfl)
    (finite_setOf_isEdge hX), ncard_setOf_isEdge_of_simple hX hw hsimple]

include hns in
/-- `w` has a neighbour: otherwise `X = {w}` has `0 + 1` vertices. -/
private theorem setOf_isEdge_nonempty : {u | IsEdge X w u}.Nonempty := by
  obtain ⟨v, hv, hvw, -⟩ := exists_far_vertex hX hns hw hsimple
  exact ne_empty_iff_nonempty.1 fun h ↦ hvw (eq_of_setOf_isEdge_eq_empty hX hw h hv)

/-- `N ∪ {w}` is affinely independent: it has `d + 1` points and affinely spans `aff X`. -/
private theorem affineIndependent_insert_setOf_isEdge :
    AffineIndependent ℝ (fun x ↦ x : ↥(insert w {u | IsEdge X w u}) → E) := by
  have := ((finite_setOf_isEdge hX (w := w)).insert w).fintype
  have hcard : Fintype.card ↥(insert w {u | IsEdge X w u}) =
      finrank ℝ (vectorSpan ℝ X) + 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      ncard_insert_of_notMem (fun h ↦ (setOf_isEdge_subset_diff h).2 rfl)
        (finite_setOf_isEdge hX), ncard_setOf_isEdge_of_simple hX hw hsimple]
  have hspan : vectorSpan ℝ (insert w {u | IsEdge X w u}) = vectorSpan ℝ X := by
    rw [← direction_affineSpan, hX.affineSpan_insert_setOf_isEdge hw, direction_affineSpan]
  rw [affineIndependent_iff_le_finrank_vectorSpan ℝ _ hcard, Subtype.range_coe, hspan]

include hns in
/-- `conv N` has dimension `d - 1`: `N` is `d` affinely independent points, `d ≥ 1`. -/
private theorem finrank_vectorSpan_convexHull_setOf_isEdge :
    finrank ℝ (vectorSpan ℝ (convexHull ℝ {u | IsEdge X w u})) + 1 =
      finrank ℝ (vectorSpan ℝ X) := by
  have hind := (affineIndependent_insert_setOf_isEdge hX hw hsimple).mono (subset_insert w _)
  have := (finite_setOf_isEdge hX (w := w)).fintype
  have hN := ncard_setOf_isEdge_of_simple hX hw hsimple
  have hpos : 0 < {u | IsEdge X w u}.ncard :=
    (ncard_pos (finite_setOf_isEdge hX)).2 (setOf_isEdge_nonempty hX hns hw hsimple)
  have hcard : Fintype.card {u | IsEdge X w u} = finrank ℝ (vectorSpan ℝ X) - 1 + 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    omega
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
    ← Subtype.range_coe (s := {u | IsEdge X w u}), hind.finrank_vectorSpan hcard]
  omega

end Five

/-- Step (5) of the unstacking lemma: `aff Y = aff X` for `Y = conv (V(X) \ {w})`. A vertex
`v ∉ N ∪ {w}` (it exists by `hns`) has coordinate sum `σ > 1`, so `w` is an affine combination of
`v` and the point `w + (v - w) / σ` of `conv N`, both in `Y`; and `N ∪ {w}` spans `aff X`. -/
theorem affineSpan_convexHull_diff_singleton_of_simple (hX : PolytopeSet X)
    (hns : (extremePoints ℝ X).ncard ≠ finrank ℝ (vectorSpan ℝ X) + 1)
    (hw : w ∈ extremePoints ℝ X)
    (hsimple : Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} =
      finrank ℝ (vectorSpan ℝ X)) :
    affineSpan ℝ (convexHull ℝ (extremePoints ℝ X \ {w})) = affineSpan ℝ X := by
  classical
  have : Finite {u // IsEdge X w u} := (finite_setOf_isEdge hX).to_subtype
  have := Fintype.ofFinite {u // IsEdge X w u}
  obtain ⟨L, -, hL, hrepr, -⟩ := exists_edgeCoords hX hw hsimple
  obtain ⟨v, hv, hvw, hvN⟩ := exists_far_vertex hX hns hw hsimple
  set Y := convexHull ℝ (extremePoints ℝ X \ {w})
  have hσ := one_lt_sum_edgeCoords hX hw hL hrepr hv hvw hvN
  set σ := ∑ u, L (v - w) u
  have hzY : AffineMap.lineMap w v σ⁻¹ ∈ affineSpan ℝ Y :=
    subset_affineSpan ℝ Y (convexHull_mono setOf_isEdge_subset_diff
      (lineMap_inv_mem_convexHull hX hw hL hrepr (extremePoints_subset hv) (zero_lt_one.trans hσ)))
  have hvY : v ∈ affineSpan ℝ Y := subset_affineSpan ℝ Y (subset_convexHull ℝ _ ⟨hv, hvw⟩)
  have hs : 1 - σ⁻¹ ≠ 0 := sub_ne_zero.2 (inv_lt_one_of_one_lt₀ hσ).ne'
  have hwY : w ∈ affineSpan ℝ Y := by
    have h := AffineMap.lineMap_mem (1 - σ⁻¹)⁻¹ hvY hzY
    rwa [← AffineMap.lineMap_apply_one_sub v w σ⁻¹, AffineMap.lineMap_lineMap_right,
      inv_mul_cancel₀ hs, AffineMap.lineMap_apply_one] at h
  refine le_antisymm (affineSpan_mono ℝ (hX.convexHull_diff_singleton_subset w)) ?_
  rw [← hX.affineSpan_insert_setOf_isEdge hw, affineSpan_le]
  exact insert_subset hwY fun u hu ↦
    subset_affineSpan ℝ Y (subset_convexHull ℝ _ (setOf_isEdge_subset_diff hu))

/-- Step (5) of the unstacking lemma: `G = conv N` is the closed interior of an affine simplex,
since the `d` neighbours of `w` are affinely independent. The hypothesis `hns` excludes
`X = {w}`, the only case with `N = ∅`. -/
theorem exists_simplex_convexHull_setOf_isEdge (hX : PolytopeSet X)
    (hns : (extremePoints ℝ X).ncard ≠ finrank ℝ (vectorSpan ℝ X) + 1)
    (hw : w ∈ extremePoints ℝ X)
    (hsimple : Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} =
      finrank ℝ (vectorSpan ℝ X)) :
    ∃ (m : ℕ) (s : Affine.Simplex ℝ E m), convexHull ℝ {u | IsEdge X w u} = s.closedInterior := by
  have hind := (affineIndependent_insert_setOf_isEdge hX hw hsimple).mono (subset_insert w _)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    ((ncard_pos (finite_setOf_isEdge hX)).2 (setOf_isEdge_nonempty hX hns hw hsimple)).ne'
  have := (finite_setOf_isEdge hX (w := w)).to_subtype
  let e : Fin (m + 1) ≃ {u | IsEdge X w u} :=
    (Finite.equivFinOfCardEq ((Nat.card_coe_set_eq _).trans hm)).symm
  refine ⟨m, ⟨fun i ↦ (e i : E), hind.comp_embedding e.toEmbedding⟩, ?_⟩
  rw [← Affine.Simplex.convexHull_eq_closedInterior]
  congr 1
  ext x
  refine ⟨fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩, ?_⟩
  rintro ⟨i, rfl⟩
  exact (e i).property

/-- Step (5) of the unstacking lemma, the beyond condition (the field `IsStacking.beyond`), with
the actual neighbour functional `φ` of `PolytopeSet.exists_unstack_coords`: `φ = c` on `N`, `φ < c`
at the other vertices of `Y`, so `φ` exposes `conv N` in `Y` (`PolytopeSet.argmax_eq_convexHull`),
and `φ w = c + 1 > φ` on `Y`. -/
theorem exists_beyond_convexHull_setOf_isEdge (hX : PolytopeSet X) (hw : w ∈ extremePoints ℝ X)
    (hsimple : Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} =
      finrank ℝ (vectorSpan ℝ X)) :
    ∃ φ : Module.Dual ℝ E, convexHull ℝ {u | IsEdge X w u} =
        {y ∈ convexHull ℝ (extremePoints ℝ X \ {w}) |
          ∀ y' ∈ convexHull ℝ (extremePoints ℝ X \ {w}), φ y' ≤ φ y} ∧
      ∀ y ∈ convexHull ℝ (extremePoints ℝ X \ {w}), φ y < φ w := by
  classical
  have : Finite {u // IsEdge X w u} := (finite_setOf_isEdge hX).to_subtype
  have := Fintype.ofFinite {u // IsEdge X w u}
  obtain ⟨L, φ, hL, hrepr, hφ⟩ := exists_edgeCoords hX hw hsimple
  have hcut := inter_le_eq_convexHull hX hw hL hrepr hφ
  set Y := convexHull ℝ (extremePoints ℝ X \ {w})
  have hYle : ∀ y ∈ Y, φ y ≤ φ w - 1 := fun y hy ↦ (hcut.symm ▸ hy : y ∈ X ∩ _).2
  have hφN : ∀ u ∈ {u | IsEdge X w u}, u ∈ {x | φ x = φ w - 1} := fun u hu ↦ by
    rw [mem_ofPred_eq, hφ]
    linarith [sum_edgeCoords_neighbour hL ⟨u, hu⟩]
  refine ⟨φ, Subset.antisymm (fun y hy ↦ ?_) ?_, fun y hy ↦ by linarith [hYle y hy]⟩
  · have hyc : φ y = φ w - 1 := convexHull_min hφN (convex_hyperplane φ.isLinear _) hy
    exact ⟨convexHull_mono setOf_isEdge_subset_diff hy, fun y' hy' ↦ hyc ▸ hYle y' hy'⟩
  · rw [(hX.polytopeSet_convexHull_diff_singleton w).argmax_eq_convexHull φ]
    refine convexHull_mono fun v ⟨hv, hvmax⟩ ↦ ?_
    rw [hX.extremePoints_convexHull_diff_singleton hw] at hv
    by_contra hvN
    have hlt := one_lt_sum_edgeCoords hX hw hL hrepr hv.1 hv.2 hvN
    obtain ⟨u, hu⟩ : {u | IsEdge X w u}.Nonempty :=
      ne_empty_iff_nonempty.1 fun h ↦ hv.2 (eq_of_setOf_isEdge_eq_empty hX hw h hv.1)
    have hle := hvmax u (subset_convexHull ℝ _ (setOf_isEdge_subset_diff hu))
    rw [show φ u = φ w - 1 from hφN u hu, hφ v] at hle
    linarith

/-- Step (5) of the unstacking lemma: `G = conv N` is a facet of `Y = conv (V(X) \ {w})`, a face
of rank `dim Y`. It is the face of `Y` exposed by the neighbour functional, of rank
`dim (conv N) + 1 = d = dim Y`. False for simplices, which `hns` excludes. -/
theorem exists_facet_convexHull_setOf_isEdge (hX : PolytopeSet X)
    (hns : (extremePoints ℝ X).ncard ≠ finrank ℝ (vectorSpan ℝ X) + 1)
    (hw : w ∈ extremePoints ℝ X)
    (hsimple : Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} =
      finrank ℝ (vectorSpan ℝ X)) :
    ∃ K : Face (convexHull ℝ (extremePoints ℝ X \ {w})),
      (K : Set E) = convexHull ℝ {u | IsEdge X w u} ∧
        K.rank = finrank ℝ (vectorSpan ℝ (convexHull ℝ (extremePoints ℝ X \ {w}))) := by
  obtain ⟨φ, hφ, -⟩ := hX.exists_beyond_convexHull_setOf_isEdge hw hsimple
  have hface : IsFaceOf (convexHull ℝ {u | IsEdge X w u})
      (convexHull ℝ (extremePoints ℝ X \ {w})) :=
    hφ ▸ isFaceOf_argmax (convex_convexHull ℝ _) φ
  obtain ⟨u, hu⟩ := setOf_isEdge_nonempty hX hns hw hsimple
  refine ⟨⟨_, hface⟩, rfl, ?_⟩
  rw [Face.rank_eq_finrank_vectorSpan_add_one _ ⟨u, subset_convexHull ℝ _ hu⟩]
  change finrank ℝ (vectorSpan ℝ (convexHull ℝ {u | IsEdge X w u})) + 1 = _
  rw [finrank_vectorSpan_convexHull_setOf_isEdge hX hns hw hsimple,
    ← direction_affineSpan (k := ℝ) (s := convexHull ℝ (extremePoints ℝ X \ {w})),
    affineSpan_convexHull_diff_singleton_of_simple hX hns hw hsimple, direction_affineSpan]

end PolytopeSet

end KalaiD5
