/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.FacetZeroSets
public import LeanPool.KalaiD5.LocalGeometry.IntrinsicCore
public import LeanPool.KalaiD5.LocalGeometry.LabelledFacetPairs
public import LeanPool.KalaiD5.LocalGeometry.MissingFacets

/-!
# The labelled zero-set family on the facets of a four-polytope

* `PolytopeSet.exists_labelled_zeroSet_family_of_facets`: for a polytope `X` of dimension `4` whose
  `n ≥ 6` facets are labelled bijectively by `τ : Fin n → Face X`, and a list `L` whose members are
  exactly the label sets `s_x = {i | x ∈ τ i}` of the vertices `x`, there is a family `𝓙` of at
  least `n - 4` nonempty, pairwise disjoint label sets with the closure properties (ii), (iii) and
  the count (iv) of the facet zero sets lemma (e), stated on `Fin n` and `L` as in
  `exists_labelled_zeroSet_family_of_combEquiv_polar`.

Like `exists_labelled_zeroSet_family_of_combEquiv_polar`, this is a transport lemma for every list
`L` that lists the vertex-facet incidence: `hL`
is a property of the given `X`, not a bound. No polar and no matching hypothesis is used.

Proof. `X` is moved to intrinsic coordinates with core point `0`
(`exists_injective_core_preimage`): `X = T '' Q` for an injective affine `T`. The facets of `Q` are
labelled by
`i ↦ (Face.mapOfInjective T hT Q).symm (τ i)` (ranks by `Face.rank_orderIso_apply`), and the
vertices of `X` are the images of those of `Q` (`extremePoints_image_of_injective`). In this
setting (S) with `q = n ≥ d + 2`, `exists_facet_zeroSets` (FZ) gives the zero sets `𝓩`; the
minimal positive circuits are the missing sets of the vertices
(`minimal_isPosCircuit_depCoord_iff`), that is the complements of the members of `L`. The family is
`𝓙 = {univ.filter (· ∈ J) |
J ∈ 𝓩}`. For the count, `y ↦ s_y` is injective on the vertices of `Q` (`injOn_missing`), so
`(y, y') ↦ (s_y, s_y')` is a bijection from the ordered pairs of distinct vertices whose missing
sets meet in `J` onto the pairs counted by `labelledOmitPairs L J`; the strictly antipodal pairs
of `Q` and `X` correspond by `natCard_isStrictlyAntipodal_image`.

The injectivity of the vertex label sets is taken from
`injOn_missing` instead of `exists_facet_mem_notMem`; both say that two distinct
vertices are separated by a facet. The count bridge `natCard_missing_eq_labelledOmitPairs` is
proved here, as in `omitFacetPairs_image_eq_labelledOmitPairs`, whose labels are the
vertices rather than the facets, so it does not apply directly.
-/

@[expose] public section

open Module Set

namespace KalaiD5.PolytopeSet

section Core

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {F : Set W}
  {n : ℕ} (e : Fin n ≃ {G : Face F // G.rank = finrank ℝ W})

/-- The number `N J` of ordered pairs of distinct vertices of `F` whose missing sets meet exactly
in `J` is the labelled count `labelledOmitPairs L J`, when `L` lists the vertex label sets. -/
private theorem natCard_missing_eq_labelledOmitPairs (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {L : Finset (Finset (Fin n))}
    (hL : ∀ s : Finset (Fin n), s ∈ L ↔
      ∃ y ∈ extremePoints ℝ F, ∀ i, i ∈ s ↔ y ∈ ((e i : Face F) : Set W))
    (J : Finset (Fin n)) :
    Nat.card {p : W × W // p.1 ∈ extremePoints ℝ F ∧ p.2 ∈ extremePoints ℝ F ∧ p.1 ≠ p.2 ∧
      {l | p.1 ∉ ((e l : Face F) : Set W)} ∩ {l | p.2 ∉ ((e l : Face F) : Set W)} = ↑J} =
      labelledOmitPairs L J := by
  classical
  -- the label set of a point
  let lab : W → Finset (Fin n) := fun y ↦ Finset.univ.filter fun i ↦ y ∈ ((e i : Face F) : Set W)
  have hlab : ∀ y i, i ∈ lab y ↔ y ∈ ((e i : Face F) : Set W) := fun y i ↦ by simp [lab]
  have hlabL : ∀ y ∈ extremePoints ℝ F, lab y ∈ L := fun y hy ↦ (hL _).2 ⟨y, hy, hlab y⟩
  have hLlab : ∀ s ∈ L, ∃ y ∈ extremePoints ℝ F, lab y = s := fun s hs ↦ by
    obtain ⟨y, hy, h⟩ := (hL s).1 hs
    exact ⟨y, hy, Finset.ext fun i ↦ (hlab y i).trans (h i).symm⟩
  have hinj : ∀ y ∈ extremePoints ℝ F, ∀ y' ∈ extremePoints ℝ F, lab y = lab y' → y = y' :=
    fun y hy y' hy' h ↦ injOn_missing e hF h0 hy hy' (by
      ext i
      simp only [mem_ofPred_eq, ← hlab, h])
  have hmiss : ∀ y y' : W, ({l | y ∉ ((e l : Face F) : Set W)} ∩
      {l | y' ∉ ((e l : Face F) : Set W)} = ↑J ↔ Finset.univ \ (lab y ∪ lab y') = J) :=
    fun y y' ↦ by
    rw [Set.ext_iff, Finset.ext_iff]
    simp [hlab]
  rw [labelledOmitPairs, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective (fun p ↦ ⟨(lab p.val.1, lab p.val.2), ?_⟩) ⟨?_, ?_⟩)
  · obtain ⟨⟨y, y'⟩, hy, hy', hne, hJ⟩ := p
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hlabL y hy, hlabL y' hy'⟩,
      fun h ↦ hne (hinj y hy y' hy' h), (hmiss y y').1 hJ⟩
  · rintro ⟨⟨y, y'⟩, hy, hy', hyy', hJ⟩ ⟨⟨z, z'⟩, hz, hz', hzz', hJ'⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext (hinj y hy z hz h.1) (hinj y' hy' z' hz' h.2))
  · rintro ⟨⟨s, t⟩, hst⟩
    obtain ⟨hst, hne, hJ⟩ := Finset.mem_filter.1 hst
    obtain ⟨hs, ht⟩ := Finset.mem_product.1 hst
    obtain ⟨y, hy, rfl⟩ := hLlab s hs
    obtain ⟨y', hy', rfl⟩ := hLlab t ht
    exact ⟨⟨(y, y'), hy, hy', fun h ↦ hne (congrArg lab h), (hmiss y y').2 hJ⟩, rfl⟩

/-- Part (e) in the setting (S): for a polytope `F` with core point `0` whose
`n ≥ d + 2` facets are labelled by `e`, and a list `L` of the vertex label sets, the zero sets of
`exists_facet_zeroSets`, read as label sets, have the properties (ii)-(iv). -/
private theorem exists_labelled_zeroSet_family_of_core (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) (hq : finrank ℝ W + 2 ≤ n)
    {L : Finset (Finset (Fin n))}
    (hL : ∀ s : Finset (Fin n), s ∈ L ↔
      ∃ y ∈ extremePoints ℝ F, ∀ i, i ∈ s ↔ y ∈ ((e i : Face F) : Set W)) :
    ∃ 𝓙 : Finset (Finset (Fin n)), n ≤ 𝓙.card + finrank ℝ W ∧ (∀ J ∈ 𝓙, J.Nonempty) ∧
      (∀ J ∈ 𝓙, ∀ J' ∈ 𝓙, J ≠ J' → Disjoint J J') ∧
      (∀ J ∈ 𝓙, ∀ v ∈ J, ∀ v' ∈ J, v ≠ v' → (∀ s ∈ L, v ∈ s ∨ v' ∈ s) ∧
        ∀ u, u ≠ v → u ≠ v' → (Finset.univ \ {v, u} ∈ L ↔ Finset.univ \ {v', u} ∈ L)) ∧
      (∀ J ∈ 𝓙, ∀ v ∈ J, ∃ s ∈ L, v ∉ s ∧ ∀ u ∉ s, ∃ J' ∈ 𝓙, u ∈ J') ∧
      labelledOmitPairs L ∅ + ∑ J ∈ 𝓙, labelledOmitPairs L J ≤
        Nat.card {p : W × W // IsStrictlyAntipodal F p.1 p.2} := by
  classical
  obtain ⟨𝓩, hcard, hne, hdisj, hb, hc, hcount⟩ :=
    exists_facet_zeroSets e hF h0 (by rwa [Fintype.card_fin])
  -- a set of labels is a minimal positive circuit iff it is the complement of a member of `L`
  have hmin : ∀ S : Set (Fin n), Minimal (IsPosCircuit
      (depCoord fun i ↦ facetNormal F ((e i : Face F) : Set W))) S ↔
        ∃ s ∈ L, S = {i | i ∉ s} := by
    intro S
    rw [minimal_isPosCircuit_depCoord_iff e hF h0 S]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨Finset.univ.filter fun i ↦ y ∈ ((e i : Face F) : Set W),
        (hL _).2 ⟨y, hy, fun i ↦ by simp⟩, ?_⟩
      ext i
      simp
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨y, hy, h⟩ := (hL s).1 hs
      refine ⟨y, hy, ?_⟩
      ext i
      simp [h]
  have hpair : ∀ v u : Fin n, Finset.univ \ {v, u} ∈ L ↔ Minimal (IsPosCircuit
      (depCoord fun i ↦ facetNormal F ((e i : Face F) : Set W))) {v, u} := by
    intro v u
    rw [hmin]
    constructor
    · intro h
      refine ⟨_, h, ?_⟩
      ext i
      simp only [mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, Finset.mem_sdiff,
        Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_not]
    · rintro ⟨s, hs, h⟩
      convert hs
      ext i
      have := Set.ext_iff.1 h i
      simp only [mem_insert_iff, mem_singleton_iff, mem_ofPred_eq] at this
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and]
      tauto
  -- the family, read on labels
  let ofSet : Set (Fin n) → Finset (Fin n) := fun J ↦ Finset.univ.filter (· ∈ J)
  have hfin : ∀ J i, i ∈ ofSet J ↔ i ∈ J := fun J i ↦ by simp [ofSet]
  have hfininj : Function.Injective ofSet := fun J J' h ↦ by
    ext i
    rw [← hfin J i, ← hfin J' i, h]
  refine ⟨𝓩.image ofSet, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hfininj]
    rw [Fintype.card_fin] at hcard
    omega
  · intro J hJ
    obtain ⟨J₀, hJ₀, rfl⟩ := Finset.mem_image.1 hJ
    obtain ⟨i, hi⟩ := hne J₀ hJ₀
    exact ⟨i, (hfin J₀ i).2 hi⟩
  · intro J hJ J' hJ' hJJ'
    obtain ⟨J₀, hJ₀, rfl⟩ := Finset.mem_image.1 hJ
    obtain ⟨J₀', hJ₀', rfl⟩ := Finset.mem_image.1 hJ'
    have hne' : J₀ ≠ J₀' := fun h ↦ hJJ' (h ▸ rfl)
    exact Finset.disjoint_left.2 fun i hi hi' ↦ Set.disjoint_left.1
      (hdisj J₀ hJ₀ J₀' hJ₀' hne') ((hfin J₀ i).1 hi) ((hfin J₀' i).1 hi')
  · intro J hJ v hv v' hv' hvv'
    obtain ⟨J₀, hJ₀, rfl⟩ := Finset.mem_image.1 hJ
    obtain ⟨-, hcirc, hpart⟩ := hb J₀ hJ₀ v ((hfin J₀ v).1 hv) v' ((hfin J₀ v').1 hv') hvv'
    refine ⟨fun s hs ↦ ?_, fun u _ _ ↦ ?_⟩
    · by_contra hcon
      push Not at hcon
      exact hcirc _ ((hmin _).2 ⟨s, hs, rfl⟩) hcon.1 hcon.2
    · rw [hpair, hpair]
      exact hpart u
  · intro J hJ v hv
    obtain ⟨J₀, hJ₀, rfl⟩ := Finset.mem_image.1 hJ
    obtain ⟨S, hS, hvS, hSJ⟩ := hc J₀ hJ₀ v ((hfin J₀ v).1 hv)
    obtain ⟨s, hs, rfl⟩ := (hmin S).1 hS
    refine ⟨s, hs, hvS, fun u hu ↦ ?_⟩
    obtain ⟨J', hJ', huJ'⟩ := hSJ u hu
    exact ⟨ofSet J', Finset.mem_image_of_mem ofSet hJ', (hfin J' u).2 huJ'⟩
  · have hcoe : ∀ J, ((ofSet J : Finset (Fin n)) : Set (Fin n)) = J := fun J ↦ by
      ext i
      exact hfin J i
    rw [Finset.sum_image fun J _ J' _ h ↦ hfininj h,
      ← natCard_missing_eq_labelledOmitPairs e hF h0 hL, Finset.coe_empty]
    simp only [← natCard_missing_eq_labelledOmitPairs e hF h0 hL, hcoe]
    exact hcount

end Core

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {X : Set E}

omit [FiniteDimensional ℝ E] in
/-- Part (e) for an injective affine image `X = T '' Q` of a polytope `Q` with
core point `0` in a space of dimension `4`: the facets of `Q` are labelled through
`Face.mapOfInjective`, and the strictly antipodal pairs correspond. -/
private theorem exists_labelled_zeroSet_family_of_image {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {Q : Set W} (hQ : PolytopeSet Q)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ Q) (hW : finrank ℝ W = 4) (T : W →ᵃ[ℝ] E)
    (hT : Function.Injective T) (hQX : T '' Q = X) {n : ℕ} (hn : 6 ≤ n) {τ : Fin n → Face X}
    (hτ : Function.Injective τ) (hτr : ∀ i, (τ i).rank = 4)
    (hτs : ∀ G : Face X, G.rank = 4 → ∃ i, τ i = G) {L : Finset (Finset (Fin n))}
    (hL : ∀ s : Finset (Fin n), s ∈ L ↔
      ∃ x ∈ extremePoints ℝ X, ∀ i, i ∈ s ↔ x ∈ (τ i : Set E)) :
    ∃ 𝓙 : Finset (Finset (Fin n)), n ≤ 𝓙.card + 4 ∧ (∀ J ∈ 𝓙, J.Nonempty) ∧
      (∀ J ∈ 𝓙, ∀ J' ∈ 𝓙, J ≠ J' → Disjoint J J') ∧
      (∀ J ∈ 𝓙, ∀ v ∈ J, ∀ v' ∈ J, v ≠ v' → (∀ s ∈ L, v ∈ s ∨ v' ∈ s) ∧
        ∀ u, u ≠ v → u ≠ v' → (Finset.univ \ {v, u} ∈ L ↔ Finset.univ \ {v', u} ∈ L)) ∧
      (∀ J ∈ 𝓙, ∀ v ∈ J, ∃ s ∈ L, v ∉ s ∧ ∀ u ∉ s, ∃ J' ∈ 𝓙, u ∈ J') ∧
      labelledOmitPairs L ∅ + ∑ J ∈ 𝓙, labelledOmitPairs L J ≤
        Nat.card {p : E × E // IsStrictlyAntipodal X p.1 p.2} := by
  subst hQX
  have hX : PolytopeSet (T '' Q) := hQ.image T
  set M := Face.mapOfInjective T hT Q
  have hrank : ∀ i, (M.symm (τ i)).rank = finrank ℝ W := fun i ↦ by
    rw [Face.rank_orderIso_apply hX hQ M.symm (τ i), hτr, hW]
  -- the facets of `Q`, labelled through `M`
  let e : Fin n ≃ {G : Face Q // G.rank = finrank ℝ W} :=
    Equiv.ofBijective (fun i ↦ ⟨M.symm (τ i), hrank i⟩) ⟨fun i j h ↦ hτ (M.symm.injective
      (congrArg Subtype.val h)), fun G ↦ by
        have hG : (M G.val).rank = 4 := by
          rw [Face.rank_orderIso_apply hQ hX M G.val, G.property, hW]
        obtain ⟨i, hi⟩ := hτs (M G.val) hG
        exact ⟨i, Subtype.ext (by simp only [hi, OrderIso.symm_apply_apply])⟩⟩
  have hmem : ∀ i y, y ∈ ((e i : Face Q) : Set W) ↔ T y ∈ (τ i : Set E) := fun i y ↦ Iff.rfl
  have hL' : ∀ s : Finset (Fin n), s ∈ L ↔
      ∃ y ∈ extremePoints ℝ Q, ∀ i, i ∈ s ↔ y ∈ ((e i : Face Q) : Set W) := by
    intro s
    rw [hL s, extremePoints_image_of_injective T hT Q]
    simp only [hmem, Set.exists_mem_image]
  obtain ⟨𝓙, hcard, hne, hdisj, hb, hc, hcount⟩ :=
    exists_labelled_zeroSet_family_of_core e hQ h0 (by omega) hL'
  refine ⟨𝓙, by omega, hne, hdisj, hb, hc, ?_⟩
  rw [natCard_isStrictlyAntipodal_image T hT Q]
  exact hcount

/-- **Part (e), labelled form (LF)**: let `X` be a polytope of dimension `4`
whose `n ≥ 6` facets are labelled bijectively by `τ : Fin n → Face X`, and `L` a list whose
members are exactly the label sets `{i | x ∈ τ i}` of the vertices `x` of `X`. Then there is a
family `𝓙` of at least `n - 4` nonempty, pairwise disjoint label sets such that (ii) two labels of
one member lie jointly in every member of `L` (one of them each) and have the same partners
`u` with `univ \ {v, u} ∈ L`; (iii) every label of a member lies outside a member `s` of `L`
whose complement lies in the union of the members; and (iv) the labelled counts
`labelledOmitPairs L ∅ + ∑ J ∈ 𝓙, labelledOmitPairs L J` are at most the number of ordered
strictly antipodal pairs of `X`. -/
theorem exists_labelled_zeroSet_family_of_facets (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {n : ℕ} (hn : 6 ≤ n) {τ : Fin n → Face X}
    (hτ : Function.Injective τ) (hτr : ∀ i, (τ i).rank = 4)
    (hτs : ∀ G : Face X, G.rank = 4 → ∃ i, τ i = G) {L : Finset (Finset (Fin n))}
    (hL : ∀ s : Finset (Fin n), s ∈ L ↔
      ∃ x ∈ extremePoints ℝ X, ∀ i, i ∈ s ↔ x ∈ (τ i : Set E)) :
    ∃ 𝓙 : Finset (Finset (Fin n)), n ≤ 𝓙.card + 4 ∧ (∀ J ∈ 𝓙, J.Nonempty) ∧
      (∀ J ∈ 𝓙, ∀ J' ∈ 𝓙, J ≠ J' → Disjoint J J') ∧
      (∀ J ∈ 𝓙, ∀ v ∈ J, ∀ v' ∈ J, v ≠ v' → (∀ s ∈ L, v ∈ s ∨ v' ∈ s) ∧
        ∀ u, u ≠ v → u ≠ v' → (Finset.univ \ {v, u} ∈ L ↔ Finset.univ \ {v', u} ∈ L)) ∧
      (∀ J ∈ 𝓙, ∀ v ∈ J, ∃ s ∈ L, v ∉ s ∧ ∀ u ∉ s, ∃ J' ∈ 𝓙, u ∈ J') ∧
      labelledOmitPairs L ∅ + ∑ J ∈ 𝓙, labelledOmitPairs L J ≤
        Nat.card {p : E × E // IsStrictlyAntipodal X p.1 p.2} := by
  have hne : X.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at h4
    exact absurd h4 (by norm_num)
  obtain ⟨T, hT, himage, hQ, h0⟩ := hX.exists_injective_core_preimage hne
  exact exists_labelled_zeroSet_family_of_image hQ h0 h4 T hT himage hn hτ hτr hτs hL

end KalaiD5.PolytopeSet
