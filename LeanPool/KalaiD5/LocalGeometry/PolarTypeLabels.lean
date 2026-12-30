/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.IntrinsicCore
public import LeanPool.KalaiD5.LocalGeometry.IntrinsicPolarFacets
public import LeanPool.KalaiD5.Geometry.Stacking.CombEquiv
public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv

/-!
# The polar-type dictionary: facet labels, vertex points and their incidence

* `exists_polarType_labels`: let `H` be a polytope with core point `0` in a space `W` of
  dimension `4` and `X'` a polytope (in any space `E`) combinatorially equivalent to `polar H`.
  Then `X'` is the image of a polytope `X'' = T ⁻¹' X'` with core point `0` in `vectorSpan ℝ X'`,
  of dimension `4`, under an injective affine map `T`; there is a bijection `lab` from the facets
  of `X''` onto the vertices of `H`, a bijection `R ↦ pt R` from the facets of `H` onto the
  vertices of `X''`, and `pt R ∈ G ↔ lab G ∈ R`.

This is the shared polar-type dictionary. It is the transport of the proof of
`coverFacetPairs_le_natCard_isStrictlyAntipodal_of_combEquiv_polar` up to its points `pt`
and its membership lemma, with `lab G` the vertex `v` with `Θ G = {v}` for the inclusion-reversing
bijection `Θ` from the faces of `X''` to those of `H` built from the combinatorial equivalence and
`polarFaceEquiv`. `pt` is the inverse direction of the map `Φ` of
`exists_vertexFacets_of_combEquiv_polar` (where the facets of the core polytope are
indexed by the vertices of the polytope of polar type), `lab` is the dual bijection on the facets of
`X''`, and the incidence `pt R ∈ G ↔ lab G ∈ R` is what that lemma does not state. This file does
not
import `CoverPairsStrict.lean`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-- **Part (a), the polar-type dictionary.** Let `H` be a polytope with core
point `0` in a space `W` of dimension `4`, and `X'` (in any space `E`) a polytope combinatorially
equivalent to `polar H`. There is an injective affine map `T : vectorSpan ℝ X' →ᵃ[ℝ] E` with
`T '' (T ⁻¹' X') = X'`, whose preimage `X'' = T ⁻¹' X'` is a polytope with core point `0` and
`finrank ℝ (vectorSpan ℝ X') = 4`; a bijection `lab` from the facets of `X''` onto the vertices of
`H`; and a map `pt` that is a bijection from the facets (rank `4` faces) of `H` onto the vertices of
`X''`, such that `pt R ∈ G ↔ lab G ∈ R` for every facet `R` of `H` and every facet `G` of `X''`.

This is the shared polar-type dictionary: `pt` is the inverse direction of the map `Φ` of
`exists_vertexFacets_of_combEquiv_polar`, and `lab` is the dual bijection on the facets of
`X''`. -/
theorem exists_polarType_labels
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {H : Set W}
    (hH : PolytopeSet H) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ H) (hW : finrank ℝ W = 4)
    {E : Type*} [AddCommGroup E] [Module ℝ E] {X' : Set E}
    (hX' : PolytopeSet X') (hX'H : CombEquiv X' (polar H)) :
    ∃ T : vectorSpan ℝ X' →ᵃ[ℝ] E, Function.Injective T ∧ T '' (T ⁻¹' X') = X' ∧
      PolytopeSet (T ⁻¹' X') ∧ (∀ x, ∃ t : ℝ, 0 < t ∧ t • x ∈ T ⁻¹' X') ∧
      finrank ℝ (vectorSpan ℝ X') = 4 ∧
      ∃ (lab : {G : Face (T ⁻¹' X') // G.rank = finrank ℝ (vectorSpan ℝ X')} → W)
        (pt : Face H → vectorSpan ℝ X'),
        Function.Injective lab ∧ Set.range lab = extremePoints ℝ H ∧
        (∀ R : Face H, R.rank = 4 → pt R ∈ extremePoints ℝ (T ⁻¹' X')) ∧
        (∀ x ∈ extremePoints ℝ (T ⁻¹' X'), ∃ R : Face H, R.rank = 4 ∧ pt R = x) ∧
        (∀ R R' : Face H, R.rank = 4 → R'.rank = 4 → pt R = pt R' → R = R') ∧
        ∀ R : Face H, R.rank = 4 →
          ∀ G : {G : Face (T ⁻¹' X') // G.rank = finrank ℝ (vectorSpan ℝ X')},
            pt R ∈ ((G : Face (T ⁻¹' X')) : Set (vectorSpan ℝ X')) ↔ lab G ∈ (R : Set W) := by
  classical
  have hP := hH.polytopeSet_polar h0
  have hne : X'.Nonempty := by
    obtain ⟨φ⟩ := hX'H
    let B : Face H := ⟨∅, IsFaceOf.empty⟩
    have hB : B.rank = 0 := (Face.rank_eq_zero_iff B).2 rfl
    have h1 := rank_add_rank_polarFaceEquiv hH h0 B
    have h2 := Face.rank_orderIso_apply hP hX' φ.symm (OrderDual.ofDual (polarFaceEquiv hH h0 B))
    rw [hB, zero_add] at h1
    rw [h1] at h2
    exact ((φ.symm _).nonempty_of_rank_eq_add_one h2).mono (φ.symm _).isFaceOf.isExtreme.subset
  obtain ⟨T, hTi, himage, hX'', hcore⟩ := hX'.exists_injective_core_preimage hne
  set X'' := T ⁻¹' X' with hX''def
  have hXX : CombEquiv X'' (polar H) := (combEquiv_image_of_injective T hTi X'').trans
    (by rw [himage]; exact hX'H)
  obtain ⟨φ⟩ := hXX
  obtain ⟨-, hdim⟩ := finrank_vectorSpan_eq_of_orderIso hX'' hP ⟨0, zero_mem_polar H⟩ φ
  have hd : finrank ℝ (vectorSpan ℝ X') = 4 := by
    rw [vectorSpan_eq_top_of_core hcore, finrank_top, vectorSpan_eq_top_of_core hH.core_polar,
      finrank_top, Subspace.dual_finrank_eq, hW] at hdim
    exact hdim
  set P := polarFaceEquiv hH h0 with hPdef
  let Θ : Face X'' → Face H := fun K ↦ P.symm (OrderDual.toDual (φ K))
  have hΘsurj : Function.Surjective Θ := fun G ↦
    ⟨φ.symm (OrderDual.ofDual (P G)), by simp [Θ]⟩
  have hΘrank : ∀ K, (Θ K).rank + K.rank = 5 := fun K ↦ by
    have h1 := rank_add_rank_polarFaceEquiv hH h0 (Θ K)
    have h2 : OrderDual.ofDual (P (Θ K)) = φ K := by simp [Θ]
    rw [h2, Face.rank_orderIso_apply hX'' hP φ K, hW] at h1
    omega
  have hΘle : ∀ K L, Θ L ≤ Θ K ↔ K ≤ L := fun K L ↦ by
    simp only [Θ]
    rw [P.symm.le_iff_le, OrderDual.toDual_le_toDual, φ.le_iff_le]
  have hΘinj : Function.Injective Θ := fun K L h ↦
    le_antisymm ((hΘle _ _).1 h.ge) ((hΘle _ _).1 h.le)
  -- the points `pt`
  have hK1 : ∀ R : Face H, R.rank = 4 →
      ∃ p, p ∈ extremePoints ℝ X'' ∧ ∃ K : Face X'', (K : Set (vectorSpan ℝ X')) = {p} ∧ Θ K = R :=
    fun R hR ↦ by
      obtain ⟨K, rfl⟩ := hΘsurj R
      have : K.rank = 1 := by
        have := hΘrank K
        omega
      obtain ⟨p, hp, hKp⟩ := (Face.rank_eq_one_iff hX'' K).1 this
      exact ⟨p, hp, K, hKp, rfl⟩
  have : Nonempty (Face X'') := ⟨⟨∅, IsFaceOf.empty⟩⟩
  choose! pt hpt K₁ hK₁ hΘK₁ using hK1
  -- the labels `lab`
  have hlab1 : ∀ G : {G : Face X'' // G.rank = finrank ℝ (vectorSpan ℝ X')},
      ∃ v, v ∈ extremePoints ℝ H ∧ (Θ G.val : Set W) = {v} := fun G ↦ by
    have h1 : (Θ G.val).rank = 1 := by
      have := hΘrank G.val
      have := G.property
      omega
    exact (Face.rank_eq_one_iff hH _).1 h1
  choose lab hlab hΘlab using hlab1
  refine ⟨T, hTi, himage, hX'', hcore, hd, lab, pt, ?_, ?_, hpt, ?_, ?_, ?_⟩
  · intro G G' h
    refine Subtype.ext (hΘinj (SetLike.coe_injective ?_))
    rw [hΘlab G, hΘlab G', h]
  · refine Set.Subset.antisymm (Set.range_subset_iff.2 hlab) fun v hv ↦ ?_
    let B : Face H := ⟨{v}, convex_singleton _, isExtreme_singleton.2 hv⟩
    have hB : B.rank = 1 := (Face.rank_eq_one_iff hH B).2 ⟨v, hv, rfl⟩
    obtain ⟨K, hK⟩ := hΘsurj B
    have hKr : K.rank = finrank ℝ (vectorSpan ℝ X') := by
      have := hΘrank K
      rw [hK, hB] at this
      omega
    refine ⟨⟨K, hKr⟩, ?_⟩
    have h1 : (Θ K : Set W) = {v} := by rw [hK]; rfl
    have h2 := hΘlab ⟨K, hKr⟩
    rw [h1] at h2
    exact (singleton_eq_singleton_iff.1 h2).symm
  · intro x hx
    let B : Face X'' := ⟨{x}, convex_singleton _, isExtreme_singleton.2 hx⟩
    have hB : B.rank = 1 := (Face.rank_eq_one_iff hX'' B).2 ⟨x, hx, rfl⟩
    have hR : (Θ B).rank = 4 := by
      have := hΘrank B
      omega
    refine ⟨Θ B, hR, ?_⟩
    have h1 : K₁ (Θ B) = B := hΘinj (hΘK₁ _ hR)
    have h2 := hK₁ (Θ B) hR
    rw [h1] at h2
    exact (singleton_eq_singleton_iff.1 h2).symm
  · intro R R' hR hR' h
    rw [← hΘK₁ R hR, ← hΘK₁ R' hR']
    congr 1
    exact SetLike.coe_injective (by rw [hK₁ R hR, hK₁ R' hR', h])
  · intro R hR G
    constructor
    · intro hp
      have h2 : (K₁ R : Set (vectorSpan ℝ X')) ⊆ G.val := by
        rw [hK₁ R hR]
        exact singleton_subset_iff.2 hp
      have h1 : Θ G.val ≤ Θ (K₁ R) := (hΘle _ _).2 h2
      rw [hΘK₁ R hR] at h1
      have h3 : (Θ G.val : Set W) ⊆ R := h1
      rw [hΘlab G] at h3
      exact singleton_subset_iff.1 h3
    · intro hv
      have h1 : Θ G.val ≤ Θ (K₁ R) := by
        rw [hΘK₁ R hR]
        change (Θ G.val : Set W) ⊆ R
        rw [hΘlab G]
        exact singleton_subset_iff.2 hv
      have h2 : (K₁ R : Set (vectorSpan ℝ X')) ⊆ G.val := (hΘle _ _).1 h1
      rw [hK₁ R hR] at h2
      exact singleton_subset_iff.1 h2

end KalaiD5
