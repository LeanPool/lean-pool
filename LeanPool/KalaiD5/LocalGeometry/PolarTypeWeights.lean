/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.IntrinsicCore
public import LeanPool.KalaiD5.LocalGeometry.LabelledFacetPairs
public import LeanPool.KalaiD5.LocalGeometry.MissingFacets
public import LeanPool.KalaiD5.LocalGeometry.OmittedPairs
public import LeanPool.KalaiD5.LocalGeometry.PolarTypeLabels
public import LeanPool.KalaiD5.LocalGeometry.PolygonZeroSets

/-!
# The zero-set family of a polytope of the polar type on seven vertices

* `exists_zeroSet_family_of_combEquiv_polar`: let `H` be a polytope with core point `0` in a space
  of dimension `4` with `f₀(H) = 7`, and `X'` a polytope combinatorially equivalent to `polar H`.
  Then there is a finite family `𝓙` of at least three nonempty, pairwise disjoint sets of vertices
  of `H` such that (ii) two vertices of one member are never both omitted by a facet and
  have the same partners among the omitted pairs of `H`; (iii) every vertex of a member lies
  outside a facet whose omitted vertices all lie in members; and (iv)
  `coverFacetPairs H + ∑ J ∈ 𝓙, omitFacetPairs H J` is at most the number of ordered strictly
  antipodal pairs of `X'`.

The proof moves `X'` to intrinsic coordinates `X''` and uses the dictionary
`exists_polarType_labels`
(`lab`, the facets of `X''` as vertices of `H`; `pt`, the facets of `H` as vertices of `X''`),
`exists_polygon_zeroSets` for `X''` with the facets of `X''` as labels, and the minimal positive
circuits `minimal_isPosCircuit_depCoord_iff` (the missing sets of the vertices). The family is the
image of the zero-set family under `lab`; clause (ii) goes through `pair_mem_omittedPairs_iff`; the
count uses the injection `(R, S) ↦ (pt R, pt S)`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-- **Part (b)**: for a polytope `H` with core point `0` and seven vertices in
a space of dimension `4`, and a polytope `X'` combinatorially equivalent to `polar H`, there is a
finite family `𝓙` of at least three nonempty, pairwise disjoint sets of vertices of `H` such that
two vertices of one member are never both omitted by a facet (every facet contains one of them)
and have the same partners in the omitted pairs; every vertex of a member is omitted by a facet
whose omitted vertices all lie in members; and the covering pairs of facets plus the pairs of facets
omitting exactly a member are at most the ordered strictly antipodal pairs of `X'`. -/
theorem exists_zeroSet_family_of_combEquiv_polar
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {H : Set W}
    (hH : PolytopeSet H) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ H) (hW : finrank ℝ W = 4)
    (h7 : (extremePoints ℝ H).ncard = 7)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {X' : Set E}
    (hX' : PolytopeSet X') (hX'H : CombEquiv X' (polar H)) :
    ∃ 𝓙 : Finset (Set W), 3 ≤ 𝓙.card ∧ (∀ J ∈ 𝓙, J.Nonempty ∧ J ⊆ extremePoints ℝ H) ∧
      (∀ J ∈ 𝓙, ∀ J' ∈ 𝓙, J ≠ J' → Disjoint J J') ∧
      (∀ J ∈ 𝓙, ∀ v ∈ J, ∀ v' ∈ J, v ≠ v' →
        (∀ G : Face H, G.rank = 4 → v ∈ (G : Set W) ∨ v' ∈ (G : Set W)) ∧
        ∀ u, ({v, u} : Set W) ∈ omittedPairs H ↔ ({v', u} : Set W) ∈ omittedPairs H) ∧
      (∀ J ∈ 𝓙, ∀ v ∈ J, ∃ G : Face H, G.rank = 4 ∧ v ∉ (G : Set W) ∧
        ∀ u ∈ extremePoints ℝ H, u ∉ (G : Set W) → ∃ J' ∈ 𝓙, u ∈ J') ∧
      coverFacetPairs H + ∑ J ∈ 𝓙, omitFacetPairs H J ≤
        Nat.card {p : E × E // IsStrictlyAntipodal X' p.1 p.2} := by
  classical
  obtain ⟨T, hTi, himage, hX'', hcore, hd, hlabels⟩ := exists_polarType_labels hH h0 hW hX' hX'H
  set X'' := T ⁻¹' X' with hX''def
  obtain ⟨lab, pt, hlabinj, hlabrange, hpt, hptsurj, hptinj, hmem⟩ := hlabels
  have := hX''.finite_face
  have := hH.finite_face
  have := Fintype.ofFinite {G : Face X'' // G.rank = finrank ℝ (vectorSpan ℝ X')}
  let e := Equiv.refl {G : Face X'' // G.rank = finrank ℝ (vectorSpan ℝ X')}
  have hq : Fintype.card {G : Face X'' // G.rank = finrank ℝ (vectorSpan ℝ X')} =
      finrank ℝ (vectorSpan ℝ X') + 3 := by
    rw [Fintype.card_eq_nat_card, ← Nat.card_range_of_injective hlabinj, Nat.card_coe_set_eq,
      hlabrange, h7, hd]
  -- every label is a vertex of `H`
  have hlabV : ∀ l, lab l ∈ extremePoints ℝ H := fun l ↦ by
    rw [← hlabrange]
    exact ⟨l, rfl⟩
  -- the missing set of `pt R`, read through `lab`
  have hA : ∀ R : Face H, R.rank = 4 →
      lab '' {l | pt R ∉ ((e l : Face X'') : Set (vectorSpan ℝ X'))} =
        extremePoints ℝ H \ (R : Set W) := by
    intro R hR
    ext x
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨hlabV l, fun h ↦ hl ((hmem R hR l).2 h)⟩
    · rintro ⟨hx, hxR⟩
      rw [← hlabrange] at hx
      obtain ⟨l, rfl⟩ := hx
      exact ⟨l, fun h ↦ hxR ((hmem R hR l).1 h), rfl⟩
  -- the minimal positive circuits are the missing sets of the points `pt R`
  have hmin : ∀ S, Minimal (IsPosCircuit (depCoord fun i ↦
      facetNormal X'' ((e i : Face X'') : Set (vectorSpan ℝ X')))) S ↔
      ∃ R : Face H, R.rank = 4 ∧ S = {l | pt R ∉ ((e l : Face X'') : Set (vectorSpan ℝ X'))} :=
    fun S ↦ by
      rw [PolytopeSet.minimal_isPosCircuit_depCoord_iff e hX'' hcore S]
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨R, hR, rfl⟩ := hptsurj v hv
        exact ⟨R, hR, rfl⟩
      · rintro ⟨R, hR, rfl⟩
        exact ⟨pt R, hpt R hR, rfl⟩
  -- a set of labels is a minimal circuit iff its image is the set omitted by a facet
  have hmin' : ∀ S, Minimal (IsPosCircuit (depCoord fun i ↦
      facetNormal X'' ((e i : Face X'') : Set (vectorSpan ℝ X')))) S ↔
      ∃ R : Face H, R.rank = 4 ∧ extremePoints ℝ H \ (R : Set W) = lab '' S := fun S ↦ by
    rw [hmin S]
    refine exists_congr fun R ↦ and_congr_right fun hR ↦ ?_
    rw [← hA R hR]
    exact (Set.image_injective.2 hlabinj).eq_iff.symm.trans eq_comm
  -- the facets of `H` omit a vertex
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
  obtain ⟨𝓩, h3, hne, hdisj, hb, hc, hcount⟩ := PolytopeSet.exists_polygon_zeroSets e hX'' hcore hq
  -- the counts
  have hfinN : ∀ J : Set {G : Face X'' // G.rank = finrank ℝ (vectorSpan ℝ X')},
      Finite {p : vectorSpan ℝ X' × vectorSpan ℝ X' // p.1 ∈ extremePoints ℝ X'' ∧
        p.2 ∈ extremePoints ℝ X'' ∧ p.1 ≠ p.2 ∧
        {l | p.1 ∉ ((e l : Face X'') : Set (vectorSpan ℝ X'))} ∩
          {l | p.2 ∉ ((e l : Face X'') : Set (vectorSpan ℝ X'))} = J} := fun J ↦ by
    have hs : Set.Finite {p : vectorSpan ℝ X' × vectorSpan ℝ X' | p.1 ∈ extremePoints ℝ X'' ∧
        p.2 ∈ extremePoints ℝ X'' ∧ p.1 ≠ p.2 ∧
        {l | p.1 ∉ ((e l : Face X'') : Set (vectorSpan ℝ X'))} ∩
          {l | p.2 ∉ ((e l : Face X'') : Set (vectorSpan ℝ X'))} = J} :=
      (hX''.extremePoints_finite.prod hX''.extremePoints_finite).subset fun p hp ↦
        ⟨hp.1, hp.2.1⟩
    exact hs.to_subtype
  have hNle : ∀ J : Set {G : Face X'' // G.rank = finrank ℝ (vectorSpan ℝ X')},
      omitFacetPairs H (lab '' J) ≤
        Nat.card {p : vectorSpan ℝ X' × vectorSpan ℝ X' // p.1 ∈ extremePoints ℝ X'' ∧
          p.2 ∈ extremePoints ℝ X'' ∧ p.1 ≠ p.2 ∧
          {l | p.1 ∉ ((e l : Face X'') : Set (vectorSpan ℝ X'))} ∩
            {l | p.2 ∉ ((e l : Face X'') : Set (vectorSpan ℝ X'))} = J} := by
    intro J
    have := hfinN J
    unfold omitFacetPairs
    have hmap : ∀ q : {p : Face H × Face H // p.1.rank = 4 ∧ p.2.rank = 4 ∧ p.1 ≠ p.2 ∧
        extremePoints ℝ H \ ((p.1 : Set W) ∪ p.2) = lab '' J},
        pt q.val.1 ∈ extremePoints ℝ X'' ∧ pt q.val.2 ∈ extremePoints ℝ X'' ∧
          pt q.val.1 ≠ pt q.val.2 ∧
          {l | pt q.val.1 ∉ ((e l : Face X'') : Set (vectorSpan ℝ X'))} ∩
            {l | pt q.val.2 ∉ ((e l : Face X'') : Set (vectorSpan ℝ X'))} = J := by
      rintro ⟨⟨R, S⟩, hR, hS, hne, hJ⟩
      refine ⟨hpt R hR, hpt S hS, fun h ↦ hne (hptinj R S hR hS h), ?_⟩
      ext l
      have hl : l ∈ J ↔ lab l ∈ extremePoints ℝ H \ ((R : Set W) ∪ S) := by
        rw [hJ]
        exact (hlabinj.mem_set_image).symm
      refine Iff.trans ?_ hl.symm
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨hlabV l, fun h ↦ ?_⟩
        rcases h with h | h
        · exact h1 ((hmem R hR l).2 h)
        · exact h2 ((hmem S hS l).2 h)
      · rintro ⟨-, h⟩
        exact ⟨fun h' ↦ h (Or.inl ((hmem R hR l).1 h')), fun h' ↦ h (Or.inr ((hmem S hS l).1 h'))⟩
    refine Nat.card_le_card_of_injective (fun q ↦ ⟨(pt q.val.1, pt q.val.2), hmap q⟩) ?_
    rintro ⟨⟨R, S⟩, hR, hS, hne, hJ⟩ ⟨⟨R', S'⟩, hR', hS', hne', hJ'⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [Subtype.mk.injEq, hptinj R R' hR hR' h1, hptinj S S' hS hS' h2]
  have hcover : coverFacetPairs H ≤ omitFacetPairs H (lab '' (∅ : Set
      {G : Face X'' // G.rank = finrank ℝ (vectorSpan ℝ X')})) := by
    rw [Set.image_empty]
    unfold coverFacetPairs omitFacetPairs
    refine Nat.card_le_card_of_injective (fun q ↦ ⟨q.val, ?_⟩) ?_
    · obtain ⟨⟨R, S⟩, hR, hS, hRS⟩ := q
      refine ⟨hR, hS, fun heq ↦ ?_, Set.sdiff_eq_empty.2 fun w hw ↦ ?_⟩
      · have heq' : R = S := heq
        subst heq'
        obtain ⟨w, hw, hwG⟩ := htop R hR
        rcases hRS w hw with h | h <;> exact hwG h
      · rcases hRS w hw with h | h
        exacts [Or.inl h, Or.inr h]
    · intro q q' h
      exact Subtype.ext (Subtype.mk.inj h)
  -- the family
  have hinjimg : Function.Injective fun J : Set {G : Face X'' //
      G.rank = finrank ℝ (vectorSpan ℝ X')} ↦ lab '' J := Set.image_injective.2 hlabinj
  refine ⟨𝓩.image fun J ↦ lab '' J, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective _ hinjimg]
  · intro J hJ
    obtain ⟨J₀, hJ₀, rfl⟩ := Finset.mem_image.1 hJ
    exact ⟨(hne J₀ hJ₀).image lab, by
      rintro _ ⟨l, -, rfl⟩
      exact hlabV l⟩
  · intro J hJ J' hJ' hJJ'
    obtain ⟨J₀, hJ₀, rfl⟩ := Finset.mem_image.1 hJ
    obtain ⟨J₀', hJ₀', rfl⟩ := Finset.mem_image.1 hJ'
    exact (Set.disjoint_image_iff hlabinj).2 (hdisj J₀ hJ₀ J₀' hJ₀' fun h ↦ hJJ' (h ▸ rfl))
  · intro J hJ v hv v' hv' hvv'
    obtain ⟨J₀, hJ₀, rfl⟩ := Finset.mem_image.1 hJ
    obtain ⟨i, hi, rfl⟩ := hv
    obtain ⟨j, hj, rfl⟩ := hv'
    have hij : i ≠ j := fun h ↦ hvv' (h ▸ rfl)
    obtain ⟨-, hcirc, hpair⟩ := hb J₀ hJ₀ i hi j hj hij
    refine ⟨fun G hG ↦ ?_, fun u ↦ ?_⟩
    · by_contra hcon
      push Not at hcon
      exact hcirc _ ((hmin _).2 ⟨G, hG, rfl⟩) (fun h ↦ hcon.1 ((hmem G hG i).1 h))
        (fun h ↦ hcon.2 ((hmem G hG j).1 h))
    · by_cases hu : u ∈ extremePoints ℝ H
      · rw [← hlabrange] at hu
        obtain ⟨k, rfl⟩ := hu
        have key : ∀ a : {G : Face X'' // G.rank = finrank ℝ (vectorSpan ℝ X')},
            ({lab a, lab k} : Set W) ∈ omittedPairs H ↔ a ≠ k ∧ Minimal (IsPosCircuit
              (depCoord fun i ↦ facetNormal X'' ((e i : Face X'') : Set (vectorSpan ℝ X'))))
              {a, k} := fun a ↦ by
          rw [PolytopeSet.pair_mem_omittedPairs_iff hH, hlabinj.ne_iff, hmin' {a, k},
            Set.image_pair]
        rw [key i, key j]
        rcases eq_or_ne k i with rfl | hki
        · refine iff_of_false (fun h ↦ h.1 rfl) fun h ↦ ?_
          exact hcirc {j, k} h.2 (by simp) (by simp)
        rcases eq_or_ne k j with rfl | hkj
        · refine iff_of_false (fun h ↦ ?_) (fun h ↦ h.1 rfl)
          exact hcirc {i, k} h.2 (by simp) (by simp)
        rw [hpair k]
        exact and_congr ⟨fun _ ↦ hkj.symm, fun _ ↦ hki.symm⟩ Iff.rfl
      · have hno : ∀ a : {G : Face X'' // G.rank = finrank ℝ (vectorSpan ℝ X')},
            ({lab a, u} : Set W) ∉ omittedPairs H := fun a h ↦ by
          obtain ⟨-, G, -, hG⟩ := (PolytopeSet.pair_mem_omittedPairs_iff hH).1 h
          have hmu : u ∈ ({lab a, u} : Set W) := by simp
          rw [← hG] at hmu
          exact hu hmu.1
        exact iff_of_false (hno i) (hno j)
  · intro J hJ v hv
    obtain ⟨J₀, hJ₀, rfl⟩ := Finset.mem_image.1 hJ
    obtain ⟨i, hi, rfl⟩ := hv
    obtain ⟨S, hS, hiS, hSJ⟩ := hc J₀ hJ₀ i hi
    obtain ⟨G, hG, rfl⟩ := (hmin S).1 hS
    refine ⟨G, hG, fun h ↦ hiS ((hmem G hG i).2 h), fun u hu huG ↦ ?_⟩
    rw [← hlabrange] at hu
    obtain ⟨l, rfl⟩ := hu
    obtain ⟨J', hJ', hlJ'⟩ := hSJ l (fun h ↦ huG ((hmem G hG l).1 h))
    exact ⟨lab '' J', Finset.mem_image_of_mem _ hJ', l, hlJ', rfl⟩
  · have hc2 := natCard_isStrictlyAntipodal_image T hTi X''
    rw [himage] at hc2
    rw [hc2, Finset.sum_image fun J _ J' _ h ↦ hinjimg h]
    exact (add_le_add (hcover.trans (hNle _)) (Finset.sum_le_sum fun J _ ↦ hNle J)).trans hcount

end KalaiD5
