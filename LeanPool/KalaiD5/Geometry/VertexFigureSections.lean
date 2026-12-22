/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.VertexStar

/-!
# Vertex figures III: edges and faces at a vertex as sections

Setting of `KalaiD5.Geometry.VertexStar`: `X` is a polytope in a real vector space, `v` a vertex
of `X`, and `g w < δ < g v` for every other vertex `w`. Write `Π = {x | g x = δ}` and
`q_w = lineMap v w s_w` with `s_w = (g v - δ) / (g v - g w) ∈ (0, 1)`.
* `PolytopeSet.finrank_vectorSpan_inter_hyperplane_add_one`: a nonempty vertex figure `X ∩ Π`
  has dimension `dim X - 1`;
* `PolytopeSet.injOn_lineMap_cut`: `w ↦ q_w` is injective on the neighbours of `v`. With
  `PolytopeSet.extremePoints_inter_hyperplane` it is a bijection from the neighbours of `v` onto
  the vertices of `X ∩ Π`;
* `add_smul_lineMap_cut_sub`: sliding `q_w` along the ray from `v` by the factor `1 / s_w` gives
  back `w`;
* `notMem_affineSpan_inter_hyperplane`: `v ∉ aff (X ∩ Π)`, since `aff (X ∩ Π) ⊆ Π`;
* `PolytopeSet.exists_face_lift`: every face `K'` of `X ∩ Π` is `K ∩ Π` for a face `K ∋ v` of
  `X` with `rk K = rk K' + 1`, and for every other vertex `w` of `X`, `q_w ∈ K'` iff `w ∈ K`.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {v : E} {g : Module.Dual ℝ E}
  {δ : ℝ}

/-- Sliding the crossing point `q_w = lineMap v w s_w` along the ray from `v` by the factor
`1 / s_w = (g v - g w) / (g v - δ)` gives back `w`. -/
theorem add_smul_lineMap_cut_sub {w : E} (hδ : δ ≠ g v) (hw : g w ≠ g v) :
    v + ((g v - g w) / (g v - δ)) • (AffineMap.lineMap v w ((g v - δ) / (g v - g w)) - v) =
      w := by
  have h1 : g v - δ ≠ 0 := sub_ne_zero.2 hδ.symm
  have h2 : g v - g w ≠ 0 := sub_ne_zero.2 hw.symm
  rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, smul_smul,
    show (g v - g w) / (g v - δ) * ((g v - δ) / (g v - g w)) = 1 by field_simp, one_smul,
    add_sub_cancel]

/-- A point off the hyperplane `{g = δ}` is not in the affine span of any subset of it; in
particular `v ∉ aff (X ∩ {g = δ})` for the vertex `v` cut off by `{g = δ}`. -/
theorem notMem_affineSpan_inter_hyperplane (S : Set E) {v : E} (hv : g v ≠ δ) :
    v ∉ affineSpan ℝ (S ∩ {x | g x = δ}) := fun h => hv <| by
  have hle : affineSpan ℝ (S ∩ {x | g x = δ}) ≤
      (affineSpan ℝ ({δ} : Set ℝ)).comap g.toAffineMap :=
    affineSpan_le.2 fun x hx => AffineSubspace.mem_comap.2
      ((AffineSubspace.mem_affineSpan_singleton ℝ ℝ).2 hx.2)
  exact (AffineSubspace.mem_affineSpan_singleton ℝ ℝ).1 (AffineSubspace.mem_comap.1 (hle h))

namespace PolytopeSet

/-- A nonempty vertex figure `X ∩ {g = δ}` has dimension one less than `X` -/
theorem finrank_vectorSpan_inter_hyperplane_add_one (hX : PolytopeSet X)
    (hv : v ∈ Set.extremePoints ℝ X) (hδ : δ < g v)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) (hne : (X ∩ {x | g x = δ}).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (X ∩ {x | g x = δ})) + 1 =
      Module.finrank ℝ (vectorSpan ℝ X) := by
  have h := Face.rank_inter_hyperplane_add_one hX hv hδ hW ⟨X, IsFaceOf.self hX.convex⟩
    ⟨X ∩ {x | g x = δ}, IsFaceOf.self (hX.polytopeSet_inter_hyperplane hv hδ hW).convex⟩
    (extremePoints_subset hv) rfl
  rw [Face.rank_eq_finrank_vectorSpan_add_one _ hne,
    Face.rank_eq_finrank_vectorSpan_add_one _ ⟨v, extremePoints_subset hv⟩] at h
  exact Nat.add_right_cancel h

/-- The crossing point map `w ↦ q_w = lineMap v w ((g v - δ) / (g v - g w))` is injective on the
neighbours of `v`: if `q_{w'} = q_w`, then `q_{w'}` is an interior point of `[v, w']` lying in the
edge `[v, w]`, so `w' ∈ [v, w]`, and `w'` is a vertex of that edge other than `v`. -/
theorem injOn_lineMap_cut (hδ : δ < g v)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) :
    Set.InjOn (fun w => AffineMap.lineMap v w ((g v - δ) / (g v - g w))) {w | IsEdge X v w} := by
  intro w hw w' hw' h
  obtain ⟨hvw, hseg⟩ := isEdge_iff_isFaceOf_segment.1 (show IsEdge X v w from hw)
  have hvw' := (isEdge_iff_isFaceOf_segment.1 (show IsEdge X v w' from hw')).1
  have hw'X := IsEdge.mem_extremePoints_right (show IsEdge X v w' from hw')
  obtain ⟨h0, h1⟩ := cut_param_mem hδ (hW w (IsEdge.mem_extremePoints_right hw) hvw.symm)
  obtain ⟨h0', h1'⟩ := cut_param_mem hδ (hW w' hw'X hvw'.symm)
  have hq : AffineMap.lineMap v w' ((g v - δ) / (g v - g w')) ∈ segment ℝ v w := by
    rw [← show AffineMap.lineMap v w ((g v - δ) / (g v - g w)) =
      AffineMap.lineMap v w' ((g v - δ) / (g v - g w')) from h]
    exact lineMap_mem_segment ℝ v w ⟨h0.le, h1.le⟩
  have hw'seg : w' ∈ segment ℝ v w :=
    (hseg.lineMap_mem_iff (left_mem_segment ℝ v w) (extremePoints_subset hw'X) h0' h1').1 hq
  have hext : w' ∈ Set.extremePoints ℝ (segment ℝ v w) := hseg.extremePoints_eq ▸ ⟨hw'seg, hw'X⟩
  rw [extremePoints_segment, mem_insert_iff, mem_singleton_iff] at hext
  exact (hext.resolve_left hvw'.symm).symm

/-- Every face
`K'` of the vertex figure `X ∩ {g = δ}` is `K ∩ {g = δ}` for a face `K` of `X` containing `v`,
with `rk K = rk K' + 1`, and for every vertex `w ≠ v` of `X` the crossing point `q_w` lies in `K'`
iff `w` lies in `K`. -/
theorem exists_face_lift (hX : PolytopeSet X) (hv : v ∈ Set.extremePoints ℝ X) (hδ : δ < g v)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ v → g w < δ) (K' : Face (X ∩ {x | g x = δ})) :
    ∃ K : Face X, v ∈ (K : Set E) ∧ (K : Set E) ∩ {x | g x = δ} = K' ∧ K.rank = K'.rank + 1 ∧
      ∀ w ∈ Set.extremePoints ℝ X, w ≠ v →
        (AffineMap.lineMap v w ((g v - δ) / (g v - g w)) ∈ (K' : Set E) ↔ w ∈ (K : Set E)) := by
  obtain ⟨K, hK, hvK, hKK'⟩ := hX.exists_isFaceOf_inter_hyperplane_eq hv hδ hW K'.isFaceOf
  refine ⟨⟨K, hK⟩, hvK, hKK',
    (Face.rank_inter_hyperplane_add_one hX hv hδ hW ⟨K, hK⟩ K' hvK hKK'.symm).symm,
    fun w hw hwv => ?_⟩
  have hgw := hW w hw hwv
  obtain ⟨h0, h1⟩ := cut_param_mem hδ hgw
  change _ ↔ w ∈ K
  rw [show (K' : Set E) = K ∩ {x | g x = δ} from hKK'.symm, mem_inter_iff,
    hK.lineMap_mem_iff hvK (extremePoints_subset hw) h0 h1]
  exact and_iff_left (apply_lineMap_cut g δ (hgw.trans hδ).ne)

end PolytopeSet

end KalaiD5
