/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.VertexFigureSections
public import LeanPool.KalaiD5.Rigidity.Cone
public import LeanPool.KalaiD5.Rigidity.DehnAlexandrov
public import LeanPool.KalaiD5.Rigidity.Induced
public import LeanPool.KalaiD5.Rigidity.PolygonIsostatic
public import LeanPool.KalaiD5.Rigidity.Slide

/-!
# Vertex stars are rigid

`PolytopeSet.eqLoads_vertexStar_le_rowspace`: let `R` be a polytope with `dim R = d + 1`, `a` an
apex choice on `R`, `v` a vertex and `N[v]` the set of `v` and its neighbours. If
`Row(B_Q) = Eq(V(Q))` for every polytope `Q` of dimension `d` and every apex choice on `Q` (the
induction hypothesis of Whiteley's rigidity theorem), then `Eq(N[v]) ≤ Row(B_R)`. The dimension is
written `d + 1` here, to avoid natural subtraction.

Proof:
1. Cut off `v` by `Π = {g = δ}` (`PolytopeSet.exists_cutting_functional`). The vertex figure
   `Q = R ∩ Π` is a polytope of dimension `d`
   (`PolytopeSet.finrank_vectorSpan_inter_hyperplane_add_one`) whose vertices are the sections
   `q_w` of the edges `[v, w]` (`PolytopeSet.extremePoints_inter_hyperplane`), with `w ↦ q_w`
   injective (`PolytopeSet.injOn_lineMap_cut`). Give `Q` an arbitrary apex choice and apply the
   hypothesis.
2. Cone `B_Q` over `v ∉ Π ⊇ aff Q` (`rowspace_twoSkeleton_cone`,
   `notMem_affineSpan_inter_hyperplane`).
3. Slide each `q_w` back to `w` with `t = 1 / s_w` (`rowspace_slide_eq_eqLoads`,
   `add_smul_lineMap_cut_sub`); the slid framework has rowspace `Eq(N[v])`.
4. Each slid bar has its row in `Row(B_R)`. A cone bar `{v, w}` is an edge of `R`. A bar
   `{q_w, q_{w'}}` of `B_Q` lies in an edge or a 2-face `K'` of `Q`
   (`exists_face_of_mem_twoSkeleton`); `K' = K ∩ Π` for a 2-face or 3-face `K ∋ v` of `R`
   containing `w` and `w'` (`PolytopeSet.exists_face_lift`), and
   `ρ_{ww'} ∈ Eq(V(K)) = Row(B_K) ≤ Row(B_R)` (`barRow_mem_rowspace_twoSkeleton_of_face`, by
   the isostaticity of polygons or the row form of the Dehn–Alexandrov theorem, and the
   induced-framework lemma).
-/

@[expose] public section

open Module Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Every bar of the triangulated two-skeleton lies in a face of rank `2` (an edge, for an edge
bar) or of rank `3` (a 2-face, for a fan diagonal). -/
theorem exists_face_of_mem_twoSkeleton {P : Set E} {a : ApexChoice P} {e : Sym2 E}
    (he : e ∈ twoSkeleton P a) :
    ∃ K : Face P, (K.rank = 2 ∨ K.rank = 3) ∧ ∀ z ∈ e, z ∈ (K : Set E) := by
  obtain ⟨x, y, rfl, ⟨G, hG, hGxy⟩ | ⟨C, hC, rfl, hy, -, -⟩⟩ := he
  · refine ⟨G, Or.inl hG, fun z hz => ?_⟩
    rw [hGxy]
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  · refine ⟨C, Or.inr hC, fun z hz => ?_⟩
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact (a.apex_mem C hC).1
    · exact hy.1

/-- The row of two vertices `w, w'` of a 2-face or 3-face `K` of a polytope `R` (a face of rank
`3` or `4`) lies in `Row(B_R)`: `ρ_{ww'} ∈ Eq(V(K))`, which is
`Row(B_K)` for the induced apex choice by the isostaticity of polygons or the row form of
the Dehn–Alexandrov theorem, and `B_K ⊆ B_R`. -/
theorem barRow_mem_rowspace_twoSkeleton_of_face {R : Set E} (hR : PolytopeSet R)
    (a : ApexChoice R) (K : Face R) (hK : K.rank = 3 ∨ K.rank = 4) {w w' : E}
    (hw : w ∈ (K : Set E) ∩ Set.extremePoints ℝ R)
    (hw' : w' ∈ (K : Set E) ∩ Set.extremePoints ℝ R) :
    barRow s(w, w') ∈ rowspace (twoSkeleton R a) := by
  have hKp : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hR
  have hrank := Face.rank_eq_finrank_vectorSpan_add_one K ⟨w, hw.1⟩
  have hrow : rowspace (twoSkeleton (K : Set E) (a.restrict K)) =
      eqLoads (Set.extremePoints ℝ (K : Set E)) := by
    rcases hK with hK | hK
    · exact hKp.rowspace_twoSkeleton_of_finrank_eq_two (by omega) _
    · exact hKp.rowspace_twoSkeleton_of_finrank_eq_three (by omega) _
  have hmem : barRow s(w, w') ∈ rowspace (twoSkeleton (K : Set E) (a.restrict K)) := by
    have hV : Set.extremePoints ℝ (K : Set E) = (K : Set E) ∩ Set.extremePoints ℝ R :=
      K.isFaceOf.extremePoints_eq
    rw [hrow, hV]
    exact barRow_mem_eqLoads hw hw'
  rw [twoSkeleton_restrict hR a K] at hmem
  exact rowspace_mono inter_subset_left hmem

/-- **Vertex stars are rigid.** Let `R` be a polytope of dimension
`d + 1` with an apex choice `a`, and `v` a vertex of `R`. Assume `Row(B_Q) = Eq(V(Q))` for every
polytope `Q` of dimension `d` and every apex choice on `Q` (the induction hypothesis of
Whiteley's rigidity theorem). Then the equilibrium loads on `v` and its neighbours lie in
`Row(B_R)`.

The hypothesis `3 ≤ d` (that is, `dim R ≥ 4`) records the range in which the lemma is used; the
proof does not need it. -/
theorem PolytopeSet.eqLoads_vertexStar_le_rowspace {R : Set E} (hR : PolytopeSet R) {d : ℕ}
    (_hd : 3 ≤ d) (hdim : Module.finrank ℝ (vectorSpan ℝ R) = d + 1)
    (ih : ∀ Q : Set E, PolytopeSet Q → Module.finrank ℝ (vectorSpan ℝ Q) = d →
      ∀ a : ApexChoice Q, rowspace (twoSkeleton Q a) = eqLoads (Set.extremePoints ℝ Q))
    (a : ApexChoice R) {v : E} (hv : v ∈ Set.extremePoints ℝ R) :
    eqLoads (insert v {w | IsEdge R v w}) ≤ rowspace (twoSkeleton R a) := by
  classical
  -- (1) The vertex figure `Q = R ∩ Π`, of dimension `d`, with an arbitrary apex choice.
  obtain ⟨g, δ, hδ, hW⟩ := hR.exists_cutting_functional hv
  have hQ : PolytopeSet (R ∩ {x | g x = δ}) := hR.polytopeSet_inter_hyperplane hv hδ hW
  have hQne : (R ∩ {x | g x = δ}).Nonempty := by
    refine (hR.inter_hyperplane_nonempty_iff hv hδ hW).2 fun hRv => ?_
    rw [hRv, vectorSpan_singleton, finrank_bot] at hdim
    omega
  have hQdim : finrank ℝ (vectorSpan ℝ (R ∩ {x | g x = δ})) = d := by
    have := hR.finrank_vectorSpan_inter_hyperplane_add_one hv hδ hW hQne
    omega
  obtain ⟨aQ⟩ := ApexChoice.nonempty hQ
  -- (2) Coning `B_Q` over `v`, which is not in `aff Q ⊆ Π`.
  have hcone := rowspace_twoSkeleton_cone hQ aQ (ih _ hQ hQdim aQ)
    (notMem_affineSpan_inter_hyperplane R hδ.ne')
  -- (3) Sliding each section `q_w` back to the neighbour `w`, with `t (q_w) = 1 / s_w`.
  set q : E → E := fun w => AffineMap.lineMap v w ((g v - δ) / (g v - g w))
  have hVQ : Set.extremePoints ℝ (R ∩ {x | g x = δ}) = q '' {w | IsEdge R v w} :=
    hR.extremePoints_inter_hyperplane hv hδ hW
  have hφ : ∀ w ∈ {w | IsEdge R v w}, Function.invFunOn q {w | IsEdge R v w} (q w) = w :=
    (injOn_lineMap_cut hδ hW).leftInvOn_invFunOn
  set t : E → ℝ := fun y => (g v - g (Function.invFunOn q {w | IsEdge R v w} y)) / (g v - δ)
    with ht
  have hgN : ∀ w ∈ {w | IsEdge R v w}, g w < δ := fun w hw =>
    hW w (IsEdge.mem_extremePoints_right hw)
      (isEdge_iff_isFaceOf_segment.1 (show IsEdge R v w from hw)).1.symm
  have hslid : ∀ w ∈ {w | IsEdge R v w}, v + t (q w) • (q w - v) = w := fun w hw => by
    simp only [ht, hφ w hw]
    exact add_smul_lineMap_cut_sub hδ.ne ((hgN w hw).trans hδ).ne
  have htpos : ∀ y ∈ Set.extremePoints ℝ (R ∩ {x | g x = δ}), 0 < t y := by
    rw [hVQ]
    rintro _ ⟨w, hw, rfl⟩
    simp only [ht, hφ w hw]
    exact div_pos (by linarith [hgN w hw]) (by linarith)
  have hinj :
      Set.InjOn (fun y => v + t y • (y - v)) (Set.extremePoints ℝ (R ∩ {x | g x = δ})) := by
    rw [hVQ]
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
    simp only [hslid w hw, hslid w' hw'] at h
    rw [h]
  have hvVQ : v ∉ Set.extremePoints ℝ (R ∩ {x | g x = δ}) := fun h =>
    hδ.ne' (extremePoints_subset h).2
  have hslide := rowspace_slide_eq_eqLoads hQ.extremePoints_finite hvVQ
    (fun e he z hz => mem_extremePoints_of_mem_twoSkeleton he hz) htpos hinj hcone
  have himage : (fun y => v + t y • (y - v)) '' Set.extremePoints ℝ (R ∩ {x | g x = δ}) =
      {w | IsEdge R v w} := by
    rw [hVQ, Set.image_image, Set.image_congr hslid, Set.image_id']
  rw [himage] at hslide
  rw [← hslide]
  -- (4) Each slid bar has its row in `Row(B_R)`.
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨e, he, rfl⟩ | ⟨y, hy, rfl⟩, rfl⟩
  · -- The slid image `{w, w'}` of a bar `{q_w, q_{w'}}` of `B_Q`.
    obtain ⟨K', hK', hK'e⟩ := exists_face_of_mem_twoSkeleton he
    obtain ⟨K, -, -, hrank, hmem⟩ := hR.exists_face_lift hv hδ hW K'
    have hlift : ∀ z ∈ e, ∃ w ∈ (K : Set E) ∩ Set.extremePoints ℝ R,
        v + t z • (z - v) = w := by
      intro z hz
      have hzV : z ∈ q '' {w | IsEdge R v w} :=
        hVQ ▸ mem_extremePoints_of_mem_twoSkeleton he hz
      obtain ⟨w, hw, rfl⟩ := hzV
      have hwV := IsEdge.mem_extremePoints_right (show IsEdge R v w from hw)
      have hwv := (isEdge_iff_isFaceOf_segment.1 (show IsEdge R v w from hw)).1.symm
      exact ⟨w, ⟨(hmem w hwV hwv).1 (hK'e _ hz), hwV⟩, hslid w hw⟩
    induction e using Sym2.ind with
    | mk x y =>
      obtain ⟨w, hw, hxw⟩ := hlift x (Sym2.mem_mk_left x y)
      obtain ⟨w', hw', hyw'⟩ := hlift y (Sym2.mem_mk_right x y)
      rw [Sym2.map_mk, hxw, hyw']
      exact barRow_mem_rowspace_twoSkeleton_of_face hR a K (by omega) hw hw'
  · -- A cone bar `{v, w}`: an edge of `R`.
    rw [hVQ] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [hslid w hw]
    exact Submodule.subset_span ⟨s(v, w), ⟨v, w, rfl, Or.inl hw⟩, rfl⟩

end KalaiD5
