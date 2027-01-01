/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FaceInputs
public import LeanPool.KalaiD5.Geometry.VertexFigureFaces

/-!
# Face intervals and the diamond property

Let `X` be a polytope in a real vector space (no finite-dimension assumption) and `F ≤ G` faces of
`X`, ordered by inclusion.
* `PolytopeSet.exists_orderIso_Icc`: the order interval `[F, G]` of
  `Face X` is order isomorphic to the face poset of an actual polytope `Y ⊆ E`, shifting ranks by
  `rk F`. By induction on `rk F`: if `F = ∅` take `Y = G`
  (`Face.exists_orderIso_Icc_of_coe_eq_empty`, where `Ψ` keeps the underlying sets); otherwise pick
  a vertex `v` of `F`, cut `G` by a hyperplane `{g = δ}` separating `v` from the other vertices of
  `G`, and map `H ↦ H ∩ {g = δ}` onto the interval `[F ∩ {g = δ}, G ∩ {g = δ}]` of faces of the
  vertex figure, which lowers ranks by one.
* `Face.ncard_Ioo_eq_two`: if `rk G = rk F + 2`, exactly two faces lie
  strictly between `F` and `G`, both of rank `rk F + 1`. The polytope `Y` has rank `2`, so it is a
  segment and has exactly two faces of rank `1`, its endpoints.
* `Face.ncard_covers_eq_two_of_rank_add_two`: the case `G = X`. A face of corank two lies in
  exactly two faces of corank one: every ridge lies in exactly two facets, and every edge of a
  `3`-polytope lies in exactly two `2`-faces. That an edge has exactly two vertices is
  `Face.rank_eq_two_iff`, or `Face.ncard_Ioo_eq_two` with `F = ∅`.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace Face

/-- The rank of a face depends only on its underlying set, not on the ambient polytope. -/
theorem rank_eq_of_coe_eq {P Q : Set E} {K : Face P} {L : Face Q} (h : (K : Set E) = L) :
    K.rank = L.rank := by
  unfold rank
  rw [h]

/-- The case `F = ∅`: the interval `[F, G]` of faces of `X` is order
isomorphic to the face poset of the polytope `G`, by the identity on underlying sets. -/
theorem exists_orderIso_Icc_of_coe_eq_empty {X : Set E} {F G : Face X}
    (hF : (F : Set E) = ∅) :
    ∃ Ψ : Set.Icc F G ≃o Face (G : Set E),
      ∀ H, ((Ψ H : Face (G : Set E)) : Set E) = ((H : Face X) : Set E) := by
  refine ⟨RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun H ↦ (⟨H.val, H.val.isFaceOf.of_subset G.isFaceOf H.property.2⟩ : Face (G : Set E)))
    fun _ _ ↦ Iff.rfl) fun K ↦ ⟨⟨G.ofFace K, ?_, K.isFaceOf.isExtreme.subset⟩, rfl⟩,
    fun _ ↦ rfl⟩
  change (F : Set E) ⊆ K
  rw [hF]
  exact empty_subset _

end Face

/-- The inductive step: for faces `F ≤ G` of `X`, a vertex `v ∈ F` of
`G` and a hyperplane `{g = δ}` cutting `v` off from the other vertices of `G`, the map
`H ↦ H ∩ {g = δ}` is an order isomorphism from `[F, G]` onto an interval of faces of the vertex
figure `G ∩ {g = δ}`. -/
private theorem exists_orderIso_Icc_inter_hyperplane {X : Set E} (hX : PolytopeSet X)
    {F G : Face X} (hFG : F ≤ G) {v : E} (hvF : v ∈ (F : Set E)) {g : Module.Dual ℝ E} {δ : ℝ}
    (hv : v ∈ Set.extremePoints ℝ (G : Set E)) (hδ : δ < g v)
    (hW : ∀ w ∈ Set.extremePoints ℝ (G : Set E), w ≠ v → g w < δ) :
    ∃ F' G' : Face ((G : Set E) ∩ {x | g x = δ}), F' ≤ G' ∧
      (F' : Set E) = (F : Set E) ∩ {x | g x = δ} ∧
      ∃ Φ : Set.Icc F G ≃o Set.Icc F' G',
        ∀ H, ((Φ H).val : Set E) = ((H : Face X) : Set E) ∩ {x | g x = δ} := by
  have hG := G.isFaceOf.polytopeSet hX
  have hface : ∀ H : Set.Icc F G, IsFaceOf ((H : Face X) : Set E) (G : Set E) := fun H ↦
    H.val.isFaceOf.of_subset G.isFaceOf H.property.2
  have hvH : ∀ H : Set.Icc F G, v ∈ ((H : Face X) : Set E) := fun H ↦ H.property.1 hvF
  let cut : Set.Icc F G → Face ((G : Set E) ∩ {x | g x = δ}) := fun H ↦
    ⟨_, (hface H).inter_convex (convex_hyperplane g.isLinear δ)⟩
  have hmono : ∀ H₁ H₂ : Set.Icc F G, cut H₁ ≤ cut H₂ ↔ H₁ ≤ H₂ := fun H₁ H₂ ↦
    hG.inter_hyperplane_subset_iff hv hδ hW (hface H₁) (hface H₂) (hvH H₁) (hvH H₂)
  refine ⟨cut ⟨F, le_rfl, hFG⟩, cut ⟨G, hFG, le_rfl⟩, (hmono _ _).2 hFG, rfl,
    RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
      (fun H ↦ ⟨cut H, (hmono _ _).2 H.property.1,
          (hmono _ _).2 H.property.2⟩) fun H₁ H₂ ↦ hmono H₁ H₂) ?_,
    fun _ ↦ rfl⟩
  -- Surjectivity: every face `K'` of the vertex figure is `K ∩ {g = δ}` for a face `K ∋ v` of `G`.
  rintro ⟨K', hFK', hK'G⟩
  obtain ⟨K, hK, hvK, hKK'⟩ := hG.exists_isFaceOf_inter_hyperplane_eq hv hδ hW K'.isFaceOf
  have hFK : (F : Set E) ⊆ K := (hG.inter_hyperplane_subset_iff hv hδ hW
    (hface ⟨F, le_rfl, hFG⟩) hK hvF hvK).1 (hKK' ▸ hFK')
  exact ⟨⟨G.ofFace ⟨K, hK⟩, hFK, hK.isExtreme.subset⟩, Subtype.ext (SetLike.coe_injective hKK')⟩

/-- For faces `F ≤ G` of a polytope `X`, the order interval `[F, G]` of
`Face X` is order isomorphic to the face poset of a polytope `Y`, and the isomorphism lowers ranks
by `rk F`. In particular `rk Y + rk F = rk G`. -/
theorem PolytopeSet.exists_orderIso_Icc {X : Set E} (hX : PolytopeSet X) {F G : Face X}
    (hFG : F ≤ G) :
    ∃ Y : Set E, PolytopeSet Y ∧ ∃ Ψ : Set.Icc F G ≃o Face Y,
      ∀ H : Set.Icc F G, (Ψ H).rank + F.rank = (H : Face X).rank := by
  induction hn : F.rank generalizing X F G with
  | zero =>
    obtain ⟨Ψ, hΨ⟩ := Face.exists_orderIso_Icc_of_coe_eq_empty (G := G)
      ((Face.rank_eq_zero_iff F).1 hn)
    exact ⟨G, G.isFaceOf.polytopeSet hX, Ψ, fun H ↦ Face.rank_eq_of_coe_eq (hΨ H)⟩
  | succ n ih =>
    have hFne : (F : Set E).Nonempty := ne_empty_iff_nonempty.1 fun h ↦ by
      simp [(Face.rank_eq_zero_iff F).2 h] at hn
    have hG := G.isFaceOf.polytopeSet hX
    have hFG' : IsFaceOf (F : Set E) G := F.isFaceOf.of_subset G.isFaceOf hFG
    obtain ⟨v, hvF⟩ := (hFG'.polytopeSet hG).extremePoints_nonempty hFne
    have hv : v ∈ Set.extremePoints ℝ (G : Set E) := (hFG'.extremePoints_eq ▸ hvF).2
    obtain ⟨g, δ, hδ, hW⟩ := hG.exists_cutting_functional hv
    obtain ⟨F', G', hF'G', hF', Φ, hΦ⟩ :=
      exists_orderIso_Icc_inter_hyperplane hX hFG hvF.1 hv hδ hW
    -- Cutting by the hyperplane lowers ranks by one (vertex figure).
    have hrk : ∀ H : Set.Icc F G, ∀ K' : Face ((G : Set E) ∩ {x | g x = δ}),
        (K' : Set E) = ((H : Face X) : Set E) ∩ {x | g x = δ} →
          K'.rank + 1 = (H : Face X).rank := fun H K' hK' ↦
      (Face.rank_inter_hyperplane_add_one hG hv hδ hW
        ⟨_, H.val.isFaceOf.of_subset G.isFaceOf H.property.2⟩ K' (H.property.1 hvF.1) hK').trans
        (Face.rank_eq_of_coe_eq rfl)
    have hF'rk : F'.rank = n := by
      have : F'.rank + 1 = F.rank := hrk ⟨F, le_rfl, hFG⟩ F' hF'
      omega
    obtain ⟨Y, hY, Ψ, hΨ⟩ := ih (hG.polytopeSet_inter_hyperplane hv hδ hW) hF'G' hF'rk
    refine ⟨Y, hY, Φ.trans Ψ, fun H ↦ ?_⟩
    have h1 := hΨ (Φ H)
    have h2 := hrk H _ (hΦ H)
    rw [OrderIso.trans_apply]
    omega

/-- A polytope `Y` of rank `2` (a segment) has exactly two faces of rank `1`, its endpoints. -/
theorem PolytopeSet.ncard_rank_eq_one_of_rank_eq_two {Y : Set E} (hY : PolytopeSet Y)
    (h : (⟨Y, IsFaceOf.self hY.convex⟩ : Face Y).rank = 2) :
    {K : Face Y | K.rank = 1}.ncard = 2 := by
  obtain ⟨v, hv, w, hw, hvw, hYs⟩ := (Face.rank_eq_two_iff hY _).1 h
  change Y = segment ℝ v w at hYs
  have hext : Set.extremePoints ℝ Y = {v, w} := by rw [hYs, extremePoints_segment]
  have hvertex : ∀ u ∈ Set.extremePoints ℝ Y, ∃ K : Face Y, K.rank = 1 ∧ (K : Set E) = {u} :=
    fun u hu ↦ ⟨⟨{u}, convex_singleton u, isExtreme_singleton.2 hu⟩,
      (Face.rank_eq_one_iff hY _).2 ⟨u, hu, rfl⟩, rfl⟩
  rw [← ncard_image_of_injective _ SetLike.coe_injective]
  have himage : (SetLike.coe '' {K : Face Y | K.rank = 1} : Set (Set E)) = {{v}, {w}} := by
    ext s
    refine ⟨?_, ?_⟩
    · rintro ⟨K, hK, rfl⟩
      obtain ⟨u, hu, hKu⟩ := (Face.rank_eq_one_iff hY K).1 hK
      rw [hext] at hu
      rcases hu with rfl | rfl
      · exact Or.inl hKu
      · exact Or.inr hKu
    · rintro (rfl | rfl)
      · exact hvertex v hv
      · exact hvertex w hw
  rw [himage, ncard_pair (by simpa using hvw)]

namespace Face

/-- Diamond property: if `F ≤ G` are faces of a polytope with `rk G = rk F + 2`, exactly two
faces lie strictly between `F` and `G`, and both have rank `rk F + 1`. -/
theorem ncard_Ioo_eq_two {X : Set E} (hX : PolytopeSet X) {F G : Face X} (hFG : F ≤ G)
    (hr : G.rank = F.rank + 2) :
    (Set.Ioo F G).ncard = 2 ∧ ∀ H ∈ Set.Ioo F G, H.rank = F.rank + 1 := by
  have hmid : ∀ H ∈ Set.Ioo F G, H.rank = F.rank + 1 := fun H hH ↦ by
    have h1 := rank_strictMono hX hH.1
    have h2 := rank_strictMono hX hH.2
    omega
  refine ⟨?_, hmid⟩
  obtain ⟨Y, hY, Ψ, hΨ⟩ := hX.exists_orderIso_Icc hFG
  -- The faces strictly between `F` and `G` correspond to the faces of rank `1` of `Y`.
  have himage : Set.Ioo F G = (fun K ↦ (Ψ.symm K : Face X)) '' {K | K.rank = 1} := by
    ext H
    refine ⟨fun hH ↦ ⟨Ψ ⟨H, hH.1.le, hH.2.le⟩, ?_, by simp⟩, ?_⟩
    · have h1 : (Ψ ⟨H, hH.1.le, hH.2.le⟩).rank + F.rank = H.rank := hΨ _
      have h2 := hmid H hH
      change _ = 1
      omega
    · rintro ⟨K, hK, rfl⟩
      have h1 := hΨ (Ψ.symm K)
      rw [Ψ.apply_symm_apply] at h1
      change K.rank = 1 at hK
      change F < (Ψ.symm K).val ∧ (Ψ.symm K).val < G
      refine ⟨lt_of_le_of_ne (Ψ.symm K).property.1 fun h ↦ ?_,
          lt_of_le_of_ne (Ψ.symm K).property.2 fun h ↦ ?_⟩
      · rw [← h] at h1
        omega
      · rw [h] at h1
        omega
  rw [himage, ncard_image_of_injective _ (f := fun K ↦ (Ψ.symm K : Face X))
    (Subtype.val_injective.comp Ψ.symm.injective)]
  -- `Y` has rank `2`: it is the image of `G`.
  refine hY.ncard_rank_eq_one_of_rank_eq_two ?_
  set T : Face Y := ⟨Y, IsFaceOf.self hY.convex⟩
  have hTG : T = Ψ ⟨G, hFG, le_rfl⟩ :=
    le_antisymm (Ψ.symm_apply_le.1 (Ψ.symm T).property.2) (Ψ ⟨G, hFG,
        le_rfl⟩).isFaceOf.isExtreme.subset
  have := hΨ ⟨G, hFG, le_rfl⟩
  rw [hTG]
  change (Ψ ⟨G, hFG, le_rfl⟩).rank + F.rank = G.rank at this
  omega

/-- Diamond property for `G = X`: a face `F` of corank two lies in exactly two faces of rank
`rk F + 1`. Every ridge lies in exactly two facets; every edge of a `3`-polytope lies in exactly
two `2`-faces. -/
theorem ncard_covers_eq_two_of_rank_add_two {X : Set E} (hX : PolytopeSet X) (F : Face X)
    (hr : F.rank + 2 = (⟨X, IsFaceOf.self hX.convex⟩ : Face X).rank) :
    {H : Face X | F < H ∧ H.rank = F.rank + 1}.ncard = 2 := by
  set T : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  obtain ⟨h2, hmid⟩ := ncard_Ioo_eq_two hX (show F ≤ T from F.isFaceOf.isExtreme.subset) hr.symm
  convert h2 using 2
  ext H
  refine ⟨fun ⟨hFH, hH⟩ ↦ ⟨hFH, lt_of_le_of_ne (show H ≤ T from H.isFaceOf.isExtreme.subset)
    fun h ↦ ?_⟩, fun hH ↦ ⟨hH.1, hmid H hH⟩⟩
  rw [h] at hH
  omega

end Face

end KalaiD5
