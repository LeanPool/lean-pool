/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.CoverMoment
public import LeanPool.KalaiD5.LocalGeometry.ExactZeroSets
public import LeanPool.KalaiD5.LocalGeometry.IntrinsicCore
public import LeanPool.KalaiD5.LocalGeometry.IntrinsicPolarFacets
public import LeanPool.KalaiD5.Geometry.Stacking.CombEquiv
public import LeanPool.KalaiD5.Geometry.FaceCovers

/-!
# Covering pairs of facets give strictly antipodal pairs in a polytope of the polar type

* `coverFacetPairs_le_natCard_isStrictlyAntipodal_of_combEquiv_polar`: if `H` is a polytope with
  core point `0` in a space of dimension `4` and `X'` is a polytope combinatorially equivalent to
  `polar H`, then the number of ordered pairs of facets of `H` covering `V(H)` is at most the
  number of ordered strictly antipodal pairs of `X'`.

The proof follows the plan of
`twenty_eight_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_stackedPrism`: `X'` is
nonempty (the polar of the empty face has rank `5`), `X'` is moved to intrinsic coordinates
`X'' = T ⁻¹' X'` with core point `0`, and the composite inclusion-reversing bijection `Θ`
from the faces of `X''` to the faces of `H` is built from the combinatorial equivalence and
`polarFaceEquiv`. A covering pair `(R, S)` of facets gives vertices `p_R, p_S` of
`X''` with `Θ {p_R} = R`; every facet of `X''` contains `p_R` or `p_S`, so the pair is strictly
antipodal, and `(R, S) ↦ (p_R, p_S)` is injective into a finite type of vertex pairs.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-- The cover pairs strict lemma: if `H` is a polytope with core point `0` in a space of dimension
`4` and `X'` (in any space `E`) is combinatorially equivalent to `polar H`, then the number of
ordered pairs of facets of `H` covering `V(H)` is at most the number of ordered strictly antipodal
pairs of `X'`. -/
theorem coverFacetPairs_le_natCard_isStrictlyAntipodal_of_combEquiv_polar
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {H : Set W}
    (hH : PolytopeSet H) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ H) (hW : finrank ℝ W = 4)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {X' : Set E}
    (hX' : PolytopeSet X') (hX'H : CombEquiv X' (polar H)) :
    coverFacetPairs H ≤ Nat.card {p : E × E // IsStrictlyAntipodal X' p.1 p.2} := by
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
  have hinj : ∀ R R' : Face H, R.rank = 4 → R'.rank = 4 → pt R = pt R' → R = R' :=
    fun R R' hR hR' h ↦ by
      rw [← hΘK₁ R hR, ← hΘK₁ R' hR']
      congr 1
      exact SetLike.coe_injective (by rw [hK₁ R hR, hK₁ R' hR', h])
  have hmemG : ∀ R : Face H, R.rank = 4 → ∀ (G : Face X'') (v : W),
      (Θ G : Set W) = {v} → v ∈ (R : Set W) → pt R ∈ (G : Set (vectorSpan ℝ X')) := by
    intro R hR G v hv hvR
    have h1 : Θ G ≤ Θ (K₁ R) := by
      rw [hΘK₁ R hR]
      change (Θ G : Set W) ⊆ R
      rw [hv]
      exact singleton_subset_iff.2 hvR
    have h2 : (K₁ R : Set (vectorSpan ℝ X')) ⊆ G := (hΘle _ _).1 h1
    rw [hK₁ R hR] at h2
    exact singleton_subset_iff.1 h2
  have := hX''.finite_face
  have := Fintype.ofFinite {G : Face X'' // G.rank = finrank ℝ (vectorSpan ℝ X')}
  let e := Equiv.refl {G : Face X'' // G.rank = finrank ℝ (vectorSpan ℝ X')}
  have hcov : ∀ R S : Face H, R.rank = 4 → S.rank = 4 →
      (∀ w ∈ extremePoints ℝ H, w ∈ (R : Set W) ∨ w ∈ (S : Set W)) →
      ∀ G, pt R ∈ ((e G : Face X'') : Set (vectorSpan ℝ X')) ∨
        pt S ∈ ((e G : Face X'') : Set (vectorSpan ℝ X')) := by
    intro R S hR hS hRS G
    have hG : (G : Face X'').rank = 4 := G.property.trans hd
    have h1 : (Θ G).rank = 1 := by
      have := hΘrank G
      omega
    obtain ⟨v, hv, hGv⟩ := (Face.rank_eq_one_iff hH _).1 h1
    rcases hRS v hv with h | h
    · exact Or.inl (hmemG R hR G v hGv h)
    · exact Or.inr (hmemG S hS G v hGv h)
  have htop : ∀ R : Face H, R.rank = 4 → ∃ v ∈ extremePoints ℝ H, v ∉ (R : Set W) := by
    intro R hR
    let Top : Face H := ⟨H, IsFaceOf.self hH.convex⟩
    have hTop : Top.rank = 5 := by
      rw [Face.rank_eq_finrank_vectorSpan_add_one Top ⟨0, zero_mem_of_core h0⟩]
      change finrank ℝ (vectorSpan ℝ H) + 1 = 5
      rw [vectorSpan_eq_top_of_core h0, finrank_top, hW]
    have hlt : R < Top := lt_of_le_of_ne (fun x hx ↦ R.isFaceOf.isExtreme.subset hx)
      (fun h ↦ by rw [h] at hR; omega)
    obtain ⟨v, hvT, hvR⟩ := Set.exists_of_ssubset (Face.extremePoints_ssubset_of_lt hH hlt)
    refine ⟨v, hvT, fun hv ↦ hvR ?_⟩
    rw [show extremePoints ℝ (R : Set W) = (R : Set W) ∩ extremePoints ℝ H from
      R.isFaceOf.extremePoints_eq]
    exact ⟨hv, hvT⟩
  have hcard := natCard_isStrictlyAntipodal_image T hTi X''
  rw [himage] at hcard
  rw [hcard, PolytopeSet.natCard_isStrictlyAntipodal_eq_natCard_exists_mem_depBody e hX'' hcore]
  let A : vectorSpan ℝ X' × vectorSpan ℝ X' → Prop := fun p ↦
    p.1 ∈ extremePoints ℝ X'' ∧ p.2 ∈ extremePoints ℝ X'' ∧ p.1 ≠ p.2 ∧
      ∃ z ∈ depBody fun i ↦ facetNormal X'' ((e i : Face X'') : Set (vectorSpan ℝ X')),
        {i | z i = 0} = {i | p.1 ∉ ((e i : Face X'') : Set (vectorSpan ℝ X'))} ∩
          {i | p.2 ∉ ((e i : Face X'') : Set (vectorSpan ℝ X'))}
  have hfin : Finite {p // A p} := Set.Finite.to_subtype (s := {p | A p})
    ((hX''.extremePoints_finite.prod hX''.extremePoints_finite).subset fun p hp ↦ ⟨hp.1, hp.2.1⟩)
  change coverFacetPairs H ≤ Nat.card {p // A p}
  unfold coverFacetPairs
  have hmap : ∀ q : {p : Face H × Face H // p.1.rank = 4 ∧ p.2.rank = 4 ∧
      ∀ w ∈ extremePoints ℝ H, w ∈ (p.1 : Set W) ∨ w ∈ (p.2 : Set W)},
      A (pt q.val.1, pt q.val.2) := by
    rintro ⟨⟨R, S⟩, hR, hS, hRS⟩
    have hne : pt R ≠ pt S := by
      intro h
      have hRS' := hinj R S hR hS h
      subst hRS'
      obtain ⟨v, hv, hvR⟩ := htop R hR
      rcases hRS v hv with h' | h' <;> exact hvR h'
    have hst := PolytopeSet.isStrictlyAntipodal_of_forall_mem_or_mem e hX'' hcore (hpt R hR)
      (hpt S hS) hne (hcov R S hR hS hRS)
    exact ⟨hpt R hR, hpt S hS, hne, (PolytopeSet.isStrictlyAntipodal_iff_exists_mem_depBody e hX''
      hcore (hpt R hR) (hpt S hS) hne).1 hst⟩
  refine Nat.card_le_card_of_injective (fun q ↦ ⟨(pt q.val.1, pt q.val.2), hmap q⟩) ?_
  rintro ⟨⟨R, S⟩, hR, hS, hRS⟩ ⟨⟨R', S'⟩, hR', hS', hRS'⟩ h
  simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [Subtype.mk.injEq, hinj R R' hR hR' h1, hinj S S' hS hS' h2]

end KalaiD5
