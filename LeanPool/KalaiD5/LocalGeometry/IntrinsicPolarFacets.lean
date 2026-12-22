/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.IntrinsicPolar

/-!
# The intrinsic polar of a four-polytope: faces, facets and edges

Let `X` be a polytope of dimension `4` in an arbitrary real vector space `E`. As in
`KalaiD5/LocalGeometry/IntrinsicPolar.lean` the witness is `Y = polar (T ⁻¹' X)`, where
`T : vectorSpan ℝ X →ᵃ[ℝ] E` is the injective affine map of
`PolytopeSet.exists_injective_core_preimage`, with core point `0` of `Q = T ⁻¹' X`. The
facet of `Y` attached to a vertex `w` of `X` is `Φ w`, the image of the face `{T⁻¹ w}` of `Q`
under `polarFaceEquiv`; for `w` not a vertex `Φ w` is the empty face.

* `PolytopeSet.exists_polar_vertexFacets`: `Y` is a polytope of dimension `4` with `f_0(Y) =
f_3(X)`;
  `w ↦ Φ w` is a bijection from the vertices of `X` onto the facets of `Y`; and
  `(f_0, f_1, f_2)(Φ w) = (β_w + 4, α_w + β_w + 6, α_w + 4)`. Every edge `[w, w']` of `X` has a
  `2`-face `C` of `Y` (a face of rank `3`) inside `Φ w ∩ Φ w'` with `δ_{ww'} + 3` vertices.

The proof is carried out for an arbitrary injective affine `T` and a polytope `Q` with core point
`0` in a four-dimensional space, `X = T '' Q` (`exists_polar_vertexFacets_aux`). The face lattices
are transported along `T` (`Face.mapOfInjective`, `Face.rank_image_of_injective`); the interval
counts of the polar come from `natCard_le_polarFaceEquiv` and `rank_add_rank_polarFaceEquiv`, the
faces of the face `Φ w` from `Face.natCard_rank_eq`, its vertices from `natCard_rank_eq_one`, and
the number of faces of rank `3` through `w` from `natCard_twoFaces_mem_eq`.

The only hypotheses are `PolytopeSet X` and `finrank ℝ (vectorSpan ℝ X) = 4`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

section Aux

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- **Part (b)-(d), for a polytope with core point `0`.** Let `Q` be a polytope
in a four-dimensional space `W` with core point `0`, and `T : W → E` an injective affine map with
`T '' Q = X`, where `X` has dimension `4`. Then `Y = polar Q` and
`Φ w = (T⁻¹ {w})^◇` have the properties of `PolytopeSet.exists_polar_vertexFacets`. -/
private theorem exists_polar_vertexFacets_aux (T : W →ᵃ[ℝ] E) (hT : Function.Injective T) {Q :
    Set W}
    (hQ : PolytopeSet Q) (hcore : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ Q)
    (hW : finrank ℝ W = 4) (hQX : T '' Q = X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ∃ (Y : Set (Module.Dual ℝ W)) (Φ : E → Face Y),
      PolytopeSet Y ∧ finrank ℝ (vectorSpan ℝ Y) = 4
      ∧ (extremePoints ℝ Y).ncard = Nat.card {K : Face X // K.rank = 4}
      ∧ (∀ H : Face Y, H.rank = 4 → ∃ w ∈ extremePoints ℝ X, Φ w = H)
      ∧ (∀ w ∈ extremePoints ℝ X, ∀ w' ∈ extremePoints ℝ X, Φ w = Φ w' → w = w')
      ∧ (∀ w ∈ extremePoints ℝ X,
          (Φ w).rank = 4
          ∧ ((extremePoints ℝ (Φ w : Set (Module.Dual ℝ W))).ncard : ℤ) = facetExcess X w + 4
          ∧ (Nat.card {K : Face (Φ w : Set (Module.Dual ℝ W)) // K.rank = 2} : ℤ) =
              degreeExcess X w + facetExcess X w + 6
          ∧ (Nat.card {K : Face (Φ w : Set (Module.Dual ℝ W)) // K.rank = 3} : ℤ) =
              degreeExcess X w + 4)
      ∧ ∀ w w', IsEdge X w w' → ∃ C : Face Y, C.rank = 3 ∧
          (C : Set (Module.Dual ℝ W)) ⊆
            (Φ w : Set (Module.Dual ℝ W)) ∩ (Φ w' : Set (Module.Dual ℝ W))
          ∧ ((extremePoints ℝ (C : Set (Module.Dual ℝ W))).ncard : ℤ) =
              edgeDefect X (segment ℝ w w') + 3 := by
  classical
  subst hQX
  have hX : PolytopeSet (T '' Q) := hQ.image T
  set e := Face.mapOfInjective T hT Q with he
  have herank : ∀ K : Face Q, (e K).rank = K.rank := fun K ↦
    Face.rank_image_of_injective T hT K _
  have herank_symm : ∀ G : Face (T '' Q), (e.symm G).rank = G.rank := fun G ↦ by
    rw [← herank, OrderIso.apply_symm_apply]
  set P := polarFaceEquiv hQ hcore with hP
  have hdim : finrank ℝ W + 1 = 5 := by omega
  -- the polar face map, as a map `Face Q → Face (polar Q)`
  let D : Face Q → Face (polar Q) := fun K ↦ OrderDual.ofDual (P K)
  have hDinj : Function.Injective D := fun K L h ↦ P.injective (OrderDual.ofDual.injective h)
  have hDrank : ∀ K, (D K).rank + K.rank = 5 := fun K ↦ by
    have h := rank_add_rank_polarFaceEquiv hQ hcore K
    change K.rank + (D K).rank = finrank ℝ W + 1 at h
    omega
  have hDle : ∀ K L : Face Q, K ≤ L → D L ≤ D K := fun K L h ↦
    OrderDual.ofDual_le_ofDual.2 (P.monotone h)
  have hDsurj : ∀ H : Face (polar Q), ∃ K, D K = H := fun H ↦ ⟨P.symm (OrderDual.toDual H), by
    simp [D]⟩
  -- the vertex facet
  let Φ : E → Face (polar Q) := fun w ↦
    if hw : w ∈ extremePoints ℝ (T '' Q) then D (e.symm (Face.ofExtremePoint hw))
    else ⟨∅, IsFaceOf.empty⟩
  have hΦ : ∀ (w : E) (hw : w ∈ extremePoints ℝ (T '' Q)),
      Φ w = D (e.symm (Face.ofExtremePoint hw)) :=
    fun w hw ↦ by simp [Φ, hw]
  have hpolY : PolytopeSet (polar Q) := hQ.polytopeSet_polar hcore
  -- interval counts of the polar, in terms of the faces of `X`
  have hint : ∀ (K₀ : Face (T '' Q)) {j k : ℕ}, j + k = 5 →
      Nat.card {H : Face (polar Q) // H ≤ D (e.symm K₀) ∧ H.rank = k} =
        Nat.card {G : Face (T '' Q) // K₀ ≤ G ∧ G.rank = j} := by
    intro K₀ j k hjk
    rw [show D (e.symm K₀) = OrderDual.ofDual (P (e.symm K₀)) from rfl,
      natCard_le_polarFaceEquiv hQ hcore (e.symm K₀) (j := j) (k := k) (by omega)]
    refine Nat.card_congr (e.toEquiv.subtypeEquiv fun K ↦ ?_)
    rw [OrderIso.coe_toEquiv, herank, ← e.le_iff_le, OrderIso.apply_symm_apply]
  -- the faces of the face `D K₀`, counted inside the polar
  have hfaces : ∀ (K₀ : Face (T '' Q)) (n : ℕ),
      Nat.card {K : Face (D (e.symm K₀) : Set (Module.Dual ℝ W)) // K.rank = n} =
        Nat.card {H : Face (polar Q) // H ≤ D (e.symm K₀) ∧ H.rank = n} := fun K₀ n ↦
    Face.natCard_rank_eq (D (e.symm K₀)) n
  -- vertices of `D K₀`
  have hverts : ∀ K₀ : Face (T '' Q), (extremePoints ℝ (D (e.symm K₀) : Set (Module.Dual ℝ
    W))).ncard =
      Nat.card {G : Face (T '' Q) // K₀ ≤ G ∧ G.rank = 4} := fun K₀ ↦ by
    have hpol : PolytopeSet (D (e.symm K₀) : Set (Module.Dual ℝ W)) :=
      (D (e.symm K₀)).isFaceOf.polytopeSet hpolY
    rw [← hpol.natCard_rank_eq_one, hfaces]
    exact hint K₀ (j := 4) (k := 1) (by omega)
  -- the faces of rank `j` through the vertex `w`
  have hmem : ∀ (w : E) (hw : w ∈ extremePoints ℝ (T '' Q)) (j : ℕ),
      Nat.card {G : Face (T '' Q) // Face.ofExtremePoint hw ≤ G ∧ G.rank = j} =
        Nat.card {G : Face (T '' Q) // G.rank = j ∧ w ∈ (G : Set E)} := fun w hw j ↦
    Nat.card_congr (Equiv.subtypeEquivRight fun G ↦ by
      rw [Face.ofExtremePoint_le_iff, and_comm])
  have hfinr : (extremePoints ℝ (polar Q)).ncard = Nat.card {K : Face (T '' Q) // K.rank = 4} := by
    rw [← hpolY.natCard_rank_eq_one, natCard_rank_polar hQ hcore (j := 4) (k := 1) (by omega),
      natCard_rank_image_of_injective T hT Q 4]
  have hrankΦ : ∀ (w : E) (hw : w ∈ extremePoints ℝ (T '' Q)), (Φ w).rank = 4 := fun w hw ↦ by
    have h1 := hDrank (e.symm (Face.ofExtremePoint hw))
    have h2 : (e.symm (Face.ofExtremePoint hw)).rank = 1 := by
      rw [herank_symm]
      exact Face.rank_ofExtremePoint hw
    rw [hΦ w hw]
    omega
  refine ⟨polar Q, Φ, hpolY, ?_, hfinr, ?_, ?_, ?_, ?_⟩
  · rw [vectorSpan_eq_top_of_core hQ.core_polar, finrank_top, Subspace.dual_finrank_eq, hW]
  · intro H hH
    obtain ⟨K, rfl⟩ := hDsurj H
    have hK : K.rank = 1 := by
      have := hDrank K
      omega
    obtain ⟨v, hv, hKv⟩ := (Face.rank_eq_one_iff hQ K).1 hK
    have hTv : T v ∈ extremePoints ℝ (T '' Q) := by
      rw [extremePoints_image_of_injective T hT]
      exact mem_image_of_mem T hv
    refine ⟨T v, hTv, ?_⟩
    rw [hΦ _ hTv]
    congr 1
    refine SetLike.coe_injective ?_
    change T ⁻¹' {T v} = (K : Set W)
    rw [hKv, ← image_singleton, hT.preimage_image]
  · intro w hw w' hw' h
    rw [hΦ w hw, hΦ w' hw'] at h
    have := e.symm.injective (hDinj h)
    exact singleton_eq_singleton_iff.1 (congrArg (fun G : Face (T '' Q) ↦ (G : Set E)) this)
  · intro w hw
    have hn : ∀ n, Nat.card {K : Face (Φ w : Set (Module.Dual ℝ W)) // K.rank = n} =
        Nat.card {H : Face (polar Q) // H ≤ D (e.symm (Face.ofExtremePoint hw)) ∧ H.rank = n} := by
      intro n
      rw [hΦ w hw]
      exact hfaces _ n
    refine ⟨hrankΦ w hw, ?_, ?_, ?_⟩
    · rw [hΦ w hw, hverts, hmem w hw 4, facetExcess]
      ring
    · rw [hn 2, hint _ (j := 3) (k := 2) (by omega), hmem w hw 3,
        hX.natCard_twoFaces_mem_eq h4 hw]
    · rw [hn 3, hint _ (j := 2) (k := 3) (by omega), hmem w hw 2, degreeExcess]
      ring
  · intro w w' hww
    have hw : w ∈ extremePoints ℝ (T '' Q) := hww.symm.mem_extremePoints_right
    have hw' : w' ∈ extremePoints ℝ (T '' Q) := hww.mem_extremePoints_right
    obtain ⟨G, hG2, hG⟩ := hww
    have hle : ∀ (a : E) (ha : a ∈ extremePoints ℝ (T '' Q)), a ∈ (G : Set E) →
        D (e.symm G) ≤ Φ a := fun a ha haG ↦ by
      rw [hΦ a ha]
      refine hDle _ _ (e.symm.monotone ?_)
      change {a} ⊆ (G : Set E)
      exact singleton_subset_iff.2 haG
    refine ⟨D (e.symm G), ?_, ?_, ?_⟩
    · have := hDrank (e.symm G)
      rw [herank_symm] at this
      omega
    · exact subset_inter (hle w hw (hG ▸ left_mem_segment ℝ w w'))
        (hle w' hw' (hG ▸ right_mem_segment ℝ w w'))
    · rw [hverts, edgeDefect]
      have : Nat.card {G' : Face (T '' Q) // G ≤ G' ∧ G'.rank = 4} =
          Nat.card {G' : Face (T '' Q) // G'.rank = 4 ∧ segment ℝ w w' ⊆ (G' : Set E)} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun G' ↦ by
          change (G : Set E) ⊆ G' ∧ _ ↔ _
          rw [hG, and_comm])
      rw [this]
      ring

end Aux

/-- **Part (b)-(d), faces, facets and edges of the intrinsic polar.** A polytope
`X` of dimension `4` in an arbitrary real vector space has a four-dimensional polytope `Y` with
`f_0(Y) = f_3(X)` and a map `Φ` from the vertices of `X` onto the facets (faces of rank `4`) of `Y`,
injective on the vertices, such that for a vertex `w` the facet `Φ w` has `β_w + 4` vertices,
`α_w + β_w + 6` faces of rank `2`, and `α_w + 4` faces of rank `3`; and for every edge `[w, w']`
of `X` there is a face `C` of `Y` of rank `3` inside `Φ w ∩ Φ w'` with `δ_{ww'} + 3` vertices.

The witness is `Y = polar (T ⁻¹' X)` for the injective affine map `T` of
`PolytopeSet.exists_injective_core_preimage`, whose preimage `T ⁻¹' X` has core point `0`,
as in `PolytopeSet.exists_polar_signature`; `Φ w` is the image of the face `{T⁻¹ w}` of
`T ⁻¹' X` under `polarFaceEquiv`, and `C` is the image of the edge under it. The statement
is existential so that no consumer depends on the choice. -/
theorem exists_polar_vertexFacets (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ∃ (Y : Set (Module.Dual ℝ (vectorSpan ℝ X))) (Φ : E → Face Y),
      PolytopeSet Y ∧ finrank ℝ (vectorSpan ℝ Y) = 4
      ∧ (extremePoints ℝ Y).ncard = Nat.card {K : Face X // K.rank = 4}
      ∧ (∀ H : Face Y, H.rank = 4 → ∃ w ∈ extremePoints ℝ X, Φ w = H)
      ∧ (∀ w ∈ extremePoints ℝ X, ∀ w' ∈ extremePoints ℝ X, Φ w = Φ w' → w = w')
      ∧ (∀ w ∈ extremePoints ℝ X,
          (Φ w).rank = 4
          ∧ ((extremePoints ℝ (Φ w : Set (Module.Dual ℝ (vectorSpan ℝ X)))).ncard : ℤ) =
              facetExcess X w + 4
          ∧ (Nat.card {K : Face (Φ w : Set (Module.Dual ℝ (vectorSpan ℝ X))) // K.rank = 2} : ℤ) =
              degreeExcess X w + facetExcess X w + 6
          ∧ (Nat.card {K : Face (Φ w : Set (Module.Dual ℝ (vectorSpan ℝ X))) // K.rank = 3} : ℤ) =
              degreeExcess X w + 4)
      ∧ ∀ w w', IsEdge X w w' → ∃ C : Face Y, C.rank = 3 ∧
          (C : Set (Module.Dual ℝ (vectorSpan ℝ X))) ⊆
            (Φ w : Set (Module.Dual ℝ (vectorSpan ℝ X))) ∩
              (Φ w' : Set (Module.Dual ℝ (vectorSpan ℝ X)))
          ∧ ((extremePoints ℝ (C : Set (Module.Dual ℝ (vectorSpan ℝ X)))).ncard : ℤ) =
              edgeDefect X (segment ℝ w w') + 3 := by
  have hne : X.Nonempty := nonempty_iff_ne_empty.2 fun h0 ↦ by
    rw [h0, vectorSpan_empty, finrank_bot] at h4
    exact absurd h4 (by norm_num)
  obtain ⟨T, hTinj, himage, hS, hcore⟩ := hX.exists_injective_core_preimage hne
  have hfin : FiniteDimensional ℝ (vectorSpan ℝ X) :=
    Module.finite_of_finrank_pos (by rw [h4]; norm_num)
  exact exists_polar_vertexFacets_aux T hTinj hS hcore h4 himage h4

end PolytopeSet

end KalaiD5
