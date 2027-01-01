/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.CombType
public import LeanPool.KalaiD5.Geometry.FewFacets

/-!
# Vertex–facet incidence determines the face poset

A facet of a polytope `X` is a face of rank `Module.finrank ℝ (vectorSpan ℝ X)`, as in
`KalaiD5.Geometry.Facet`.

* `IsFaceOf.eq_sInter_facets`: every proper face `G` of a polytope `X` is the intersection of the
  facets containing it (the first step of the proof of `combEquiv_of_incidence`). The intersection
  `K` is a face above `G`. If `G < K`, the interval `[G, X]` is the face poset of a polytope `Y`
  (`PolytopeSet.exists_orderIso_Icc`), `K` corresponds to a nonempty face of `Y`, and a facet of
  `Y` avoiding one of its vertices (`PolytopeSet.exists_facet_notMem`) corresponds to a facet of
  `X` containing `G` but not `K`. This covers `G = ∅` and `G` a facet as well.
* `combEquiv_of_incidence`: bijections `ν : V(X) ≃ V(Y)` and `φ` between the facets that preserve
  incidence give `CombEquiv X Y`. The map is `G ↦ Y ∩ ⋂ {φ R | R a facet of X, G ⊆ R}`. It is
  monotone, and its vertex set is `ν (V(G))`, because `G = X ∩ ⋂ {R | G ⊆ R}` for every face `G`
  (by the first statement if `G ≠ X`, trivially if `G = X`). The same construction from `Y` is
  inverse to it, since a face of a polytope is the convex hull of its vertices.

No hypotheses `X.Nonempty` or `dim X = dim Y` are needed. The definition used
here treats every face uniformly, including `X` itself and the case `X = ∅` (then `V(Y) = ∅` and
`Y = ∅`).

Everything here is general: real vector spaces, no finite dimension, no topology.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The trace on a convex set `X` of the intersection of any family of faces of `X` is a face
of `X`. -/
private theorem isFaceOf_inter_biInter {ι : Type*} {X : Set E} (hX : Convex ℝ X)
    (f : ι → Face X) (s : Set ι) : IsFaceOf (X ∩ ⋂ i ∈ s, (f i : Set E)) X := by
  refine ⟨hX.inter (convex_iInter₂ fun i _ ↦ (f i).isFaceOf.convex), inter_subset_left,
    fun x₁ hx₁ x₂ hx₂ z hz hzs ↦ ?_⟩
  exact mem_inter hx₁ (mem_iInter₂.2 fun i hi ↦
    (f i).isFaceOf.isExtreme.left_mem_of_mem_openSegment hx₁ hx₂ (mem_iInter₂.1 hz.2 i hi) hzs)

/-- Every proper face `G` of a polytope `X` is the intersection of the facets of `X` containing it
(the first step of the proof of `combEquiv_of_incidence`). For `G = ∅` this says that
no point lies in every facet; for a single point `X = {x}` the only facet is `∅`. -/
theorem IsFaceOf.eq_sInter_facets {X : Set E} (hX : PolytopeSet X) (G : Face X)
    (hG : (G : Set E) ≠ X) :
    (G : Set E) = ⋂ F ∈ {F : Face X | F.rank = finrank ℝ (vectorSpan ℝ X) ∧ (G : Set E) ⊆ F},
      (F : Set E) := by
  set S := {F : Face X | F.rank = finrank ℝ (vectorSpan ℝ X) ∧ (G : Set E) ⊆ F}
  refine Subset.antisymm (fun x hx ↦ mem_iInter₂.2 fun F hF ↦ hF.2 hx) ?_
  obtain ⟨F₀, hGF₀, hF₀⟩ := Face.exists_le_rank_eq_finrank hX G hG
  -- The face `K = X ∩ ⋂ S` lies above `G`.
  set K : Face X := ⟨X ∩ ⋂ F ∈ S, (F : Set E), isFaceOf_inter_biInter hX.convex id S⟩
  have hGK : G ≤ K := fun x hx ↦ ⟨G.isFaceOf.isExtreme.subset hx, mem_iInter₂.2 fun F hF ↦ hF.2 hx⟩
  intro x hx
  have hxK : x ∈ (K : Set E) := ⟨F₀.isFaceOf.isExtreme.subset (mem_iInter₂.1 hx F₀ ⟨hF₀, hGF₀⟩), hx⟩
  by_contra hxG
  have hGK' : G < K := lt_of_le_of_ne hGK fun h ↦ hxG (h ▸ hxK)
  set T : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  have hKT : K ≤ T := K.isFaceOf.isExtreme.subset
  obtain ⟨Y, hY, Ψ, hΨ⟩ := hX.exists_orderIso_Icc (hGK.trans hKT)
  set K' : Set.Icc G T := ⟨K, hGK, hKT⟩
  set T' : Set.Icc G T := ⟨T, hGK.trans hKT, le_rfl⟩
  -- `K` corresponds to a nonempty face of `Y`; pick a vertex `w` of it.
  have hrK := hΨ K'
  have hlt := Face.rank_strictMono hX hGK'
  obtain ⟨y, hy⟩ : ((Ψ K' : Face Y) : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff]
    change (Ψ K').rank + G.rank = K.rank at hrK
    omega
  obtain ⟨w, hw⟩ := ((Ψ K').isFaceOf.polytopeSet hY).extremePoints_nonempty ⟨y, hy⟩
  rw [(Ψ K').isFaceOf.extremePoints_eq] at hw
  -- `X` corresponds to `Y` itself, so ranks shift by `rk G`.
  have hYT : ((Ψ T' : Face Y) : Set E) = Y := by
    refine Subset.antisymm (Ψ T').isFaceOf.isExtreme.subset ?_
    have : (⟨Y, IsFaceOf.self hY.convex⟩ : Face Y) ≤ Ψ T' :=
      Ψ.symm_apply_le.1 (Ψ.symm _).property.2
    exact this
  have hYne : Y.Nonempty := ⟨y, (Ψ K').isFaceOf.isExtreme.subset hy⟩
  have hXne : X.Nonempty := ⟨x, hxK.1⟩
  have hrΨT : (Ψ T').rank = finrank ℝ (vectorSpan ℝ Y) + 1 := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one _ (by rw [hYT]; exact hYne), hYT]
  have hrT : T.rank = finrank ℝ (vectorSpan ℝ X) + 1 :=
    Face.rank_eq_finrank_vectorSpan_add_one T hXne
  have hrT' : (Ψ T').rank + G.rank = T.rank := hΨ T'
  -- A facet of `Y` avoiding `w` comes from a facet of `X` containing `G` but not `K`.
  obtain ⟨R, hR, hwR⟩ := hY.exists_facet_notMem hw.2
  have hrR : R.rank + G.rank = ((Ψ.symm R : Set.Icc G T) : Face X).rank := by
    simpa only [Ψ.apply_symm_apply] using hΨ (Ψ.symm R)
  have hRS : ((Ψ.symm R : Set.Icc G T) : Face X) ∈ S := ⟨by omega, (Ψ.symm R).property.1⟩
  have hKR : K' ≤ Ψ.symm R := fun z hz ↦ mem_iInter₂.1 hz.2 _ hRS
  exact hwR ((Ψ.le_symm_apply.1 hKR) hw.1)

section Incidence

variable {X : Set E} {Y : Set F}

/-- The face of `Y` attached to a face `G` of `X` by a bijection `ef` of the facets: the trace on
`Y` of the images of the facets of `X` containing `G`. -/
private def incFace (hY : Convex ℝ Y)
    (ef : {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)} ≃
      {G : Face Y // G.rank = finrank ℝ (vectorSpan ℝ Y)}) (G : Face X) : Face Y :=
  ⟨Y ∩ ⋂ R ∈ {R : {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)} | (G : Set E) ⊆ R.val},
    ((ef R).val : Set F), isFaceOf_inter_biInter hY (fun R ↦ (ef R).val) _⟩

private theorem mem_incFace {hY : Convex ℝ Y}
    {ef : {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)} ≃
      {G : Face Y // G.rank = finrank ℝ (vectorSpan ℝ Y)}} {G : Face X} {y : F} :
    y ∈ (incFace hY ef G : Set F) ↔ y ∈ Y ∧ ∀ R : {G : Face X // G.rank =
      finrank ℝ (vectorSpan ℝ X)}, (G : Set E) ⊆ R.val → y ∈ ((ef R).val : Set F) := by
  change y ∈ Y ∩ _ ↔ _
  simp only [mem_inter_iff, mem_iInter₂, mem_ofPred_eq]

private theorem incFace_mono (hY : Convex ℝ Y)
    (ef : {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)} ≃
      {G : Face Y // G.rank = finrank ℝ (vectorSpan ℝ Y)}) : Monotone (incFace hY ef) :=
  fun _ _ hGG' _ hy ↦ mem_incFace.2
    ⟨(mem_incFace.1 hy).1, fun R hR ↦ (mem_incFace.1 hy).2 R (hGG'.trans hR)⟩

/-- Every face `G` of a polytope `X`, proper or not, is the trace on `X` of the facets containing
it. -/
private theorem inter_biInter_facets (hX : PolytopeSet X) (G : Face X) :
    X ∩ ⋂ R ∈ {R : {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)} | (G : Set E) ⊆ R.val},
      (R.val : Set E) = G := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    fun x hx ↦ ⟨G.isFaceOf.isExtreme.subset hx, mem_iInter₂.2 fun R hR ↦ hR hx⟩
  by_cases hG : (G : Set E) = X
  · rw [hG]
    exact hx.1
  · rw [IsFaceOf.eq_sInter_facets hX G hG]
    exact mem_iInter₂.2 fun F hF ↦ mem_iInter₂.1 hx.2 ⟨F, hF.1⟩ hF.2

/-- An incidence-preserving pair of bijections carries the vertices of `G` to the vertices of
`incFace ef G`. -/
private theorem coe_mem_incFace_iff (hX : PolytopeSet X) (hY : PolytopeSet Y)
    (ev : extremePoints ℝ X ≃ extremePoints ℝ Y)
    (ef : {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)} ≃
      {G : Face Y // G.rank = finrank ℝ (vectorSpan ℝ Y)})
    (hinc : ∀ (v : extremePoints ℝ X) (G : {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)}),
      (v : E) ∈ (G.val : Set E) ↔ (ev v : F) ∈ ((ef G).val : Set F))
    (G : Face X) (v : extremePoints ℝ X) :
    (ev v : F) ∈ (incFace hY.convex ef G : Set F) ↔ (v : E) ∈ (G : Set E) := by
  rw [mem_incFace]
  conv_rhs => rw [← inter_biInter_facets hX G]
  simp only [mem_inter_iff, mem_iInter₂, mem_ofPred_eq, ← hinc]
  exact and_congr (iff_of_true (extremePoints_subset (ev v).property)
      (extremePoints_subset v.property))
    Iff.rfl

private theorem hinc_symm
    (ev : extremePoints ℝ X ≃ extremePoints ℝ Y)
    (ef : {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)} ≃
      {G : Face Y // G.rank = finrank ℝ (vectorSpan ℝ Y)})
    (hinc : ∀ (v : extremePoints ℝ X) (G : {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)}),
      (v : E) ∈ (G.val : Set E) ↔ (ev v : F) ∈ ((ef G).val : Set F))
    (w : extremePoints ℝ Y) (H : {G : Face Y // G.rank = finrank ℝ (vectorSpan ℝ Y)}) :
    (w : F) ∈ (H.val : Set F) ↔ (ev.symm w : E) ∈ ((ef.symm H).val : Set E) := by
  rw [hinc, ev.apply_symm_apply, ef.apply_symm_apply]

/-- The construction from `Y` inverts the construction from `X`. -/
private theorem incFace_symm_incFace (hX : PolytopeSet X) (hY : PolytopeSet Y)
    (ev : extremePoints ℝ X ≃ extremePoints ℝ Y)
    (ef : {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)} ≃
      {G : Face Y // G.rank = finrank ℝ (vectorSpan ℝ Y)})
    (hinc : ∀ (v : extremePoints ℝ X) (G : {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)}),
      (v : E) ∈ (G.val : Set E) ↔ (ev v : F) ∈ ((ef G).val : Set F))
    (G : Face X) : incFace hX.convex ef.symm (incFace hY.convex ef G) = G := by
  refine SetLike.coe_injective ?_
  set H := incFace hX.convex ef.symm (incFace hY.convex ef G)
  have h₁ : convexHull ℝ ((H : Set E) ∩ extremePoints ℝ X) = H :=
    IsFaceOf.convexHull_inter_extremePoints hX H.isFaceOf
  have h₂ : convexHull ℝ ((G : Set E) ∩ extremePoints ℝ X) = G :=
    IsFaceOf.convexHull_inter_extremePoints hX G.isFaceOf
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  congr 1
  ext x
  refine and_congr_left fun hx ↦ ?_
  have h := coe_mem_incFace_iff hY hX ev.symm ef.symm (hinc_symm ev ef hinc)
    (incFace hY.convex ef G) (ev ⟨x, hx⟩)
  rw [ev.symm_apply_apply] at h
  exact h.trans (coe_mem_incFace_iff hX hY ev ef hinc G ⟨x, hx⟩)

/-- Vertex–facet incidence determines the face poset:
bijections between the vertices and between the facets of two polytopes that preserve incidence
give a combinatorial equivalence. Neither `X.Nonempty` nor equality of dimensions is assumed. -/
theorem combEquiv_of_incidence (hX : PolytopeSet X) (hY : PolytopeSet Y)
    (ev : extremePoints ℝ X ≃ extremePoints ℝ Y)
    (ef : {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)} ≃
      {G : Face Y // G.rank = finrank ℝ (vectorSpan ℝ Y)})
    (hinc : ∀ (v : extremePoints ℝ X) (G : {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)}),
      (v : E) ∈ (G.val : Set E) ↔ (ev v : F) ∈ ((ef G).val : Set F)) :
    CombEquiv X Y :=
  ⟨Equiv.toOrderIso
    ⟨incFace hY.convex ef, incFace hX.convex ef.symm, incFace_symm_incFace hX hY ev ef hinc,
      incFace_symm_incFace hY hX ev.symm ef.symm (hinc_symm ev ef hinc)⟩
    (incFace_mono hY.convex ef) (incFace_mono hX.convex ef.symm)⟩

end Incidence

end KalaiD5
