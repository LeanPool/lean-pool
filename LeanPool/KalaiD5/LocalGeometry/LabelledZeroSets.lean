/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.LabelledFacetPairs
public import LeanPool.KalaiD5.LocalGeometry.PolarTypeWeights

/-!
# The polar-type zero-set family read on a labelling and a facet list

* `exists_labelled_zeroSet_family_of_combEquiv_polar`: the family of
  `exists_zeroSet_family_of_combEquiv_polar` (SW2) for a polytope `H` on seven vertices, read on
  a labelling `σ : Fin 7 → W` of its vertices and a list `L` of the vertex label sets of its
  facets. The conditions are stated on `Fin 7` and `L`, and the count with `labelledOmitPairs`.

It is a transport lemma valid for every list `L` that lists the facets: `hL` is a hypothesis about
the given `H`, not a bound. The family is pulled back by `J ↦ {i | σ i ∈ J}`, which is injective
on subsets of `V(H)`; the facet labels come from `hL` and the injectivity of `s ↦ σ '' s`; the
omitted pairs through `pair_mem_omittedPairs_iff`; the counts through
`coverFacetPairs_eq_labelledOmitPairs_empty` and `omitFacetPairs_image_eq_labelledOmitPairs`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-- **Part (b), labelled form**: let `H` be a polytope with core point `0`
in a space of dimension `4`, `σ : Fin 7 → W` an injective enumeration of its vertices, `L` a list
whose members are exactly the vertex label sets of the facets of `H`, and `X'` a polytope
combinatorially equivalent to `polar H`. Then there is a family `𝓙` of at least three nonempty,
pairwise disjoint label sets such that two labels of one member lie jointly in every member of `L`
(one of them each) and have the same partners among the omitted pairs `univ \ {v, u} ∈ L`; every
label of a member is omitted by a member of `L` whose omitted labels all lie in members; and the
labelled counts `labelledOmitPairs L ∅ + ∑ J ∈ 𝓙, labelledOmitPairs L J` are at most the ordered
strictly antipodal pairs of `X'`. -/
theorem exists_labelled_zeroSet_family_of_combEquiv_polar
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {H : Set W}
    (hH : PolytopeSet H) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ H) (hW : finrank ℝ W = 4)
    {σ : Fin 7 → W} (hσ : Function.Injective σ) (hr : Set.range σ = extremePoints ℝ H)
    {L : Finset (Finset (Fin 7))}
    (hL : ∀ S : Set W, (∃ G : Face H, G.rank = 4 ∧ extremePoints ℝ (G : Set W) = S) ↔
      ∃ s ∈ L, S = σ '' ↑s)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {X' : Set E}
    (hX' : PolytopeSet X') (hX'H : CombEquiv X' (polar H)) :
    ∃ 𝓙 : Finset (Finset (Fin 7)), 3 ≤ 𝓙.card ∧ (∀ J ∈ 𝓙, J.Nonempty) ∧
      (∀ J ∈ 𝓙, ∀ J' ∈ 𝓙, J ≠ J' → Disjoint J J') ∧
      (∀ J ∈ 𝓙, ∀ v ∈ J, ∀ v' ∈ J, v ≠ v' → (∀ s ∈ L, v ∈ s ∨ v' ∈ s) ∧
        ∀ u, u ≠ v → u ≠ v' → (Finset.univ \ {v, u} ∈ L ↔ Finset.univ \ {v', u} ∈ L)) ∧
      (∀ J ∈ 𝓙, ∀ v ∈ J, ∃ s ∈ L, v ∉ s ∧ ∀ u ∉ s, ∃ J' ∈ 𝓙, u ∈ J') ∧
      labelledOmitPairs L ∅ + ∑ J ∈ 𝓙, labelledOmitPairs L J ≤
        Nat.card {p : E × E // IsStrictlyAntipodal X' p.1 p.2} := by
  classical
  have h7 : (extremePoints ℝ H).ncard = 7 := by
    rw [← hr, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hσ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have h4 : finrank ℝ (vectorSpan ℝ H) = 4 := by
    rw [vectorSpan_eq_top_of_core h0, finrank_top, hW]
  obtain ⟨𝓙, h3, hsub, hdisj, hii, hiii, hcount⟩ :=
    exists_zeroSet_family_of_combEquiv_polar hH h0 hW h7 hX' hX'H
  -- the labels of a set
  let lab : Set W → Finset (Fin 7) := fun A ↦ Finset.univ.filter fun i ↦ σ i ∈ A
  have hlab : ∀ A i, i ∈ lab A ↔ σ i ∈ A := fun A i ↦ by simp [lab]
  have hV : ∀ i, σ i ∈ extremePoints ℝ H := fun i ↦ hr ▸ ⟨i, rfl⟩
  have himage : ∀ A ⊆ extremePoints ℝ H, σ '' ↑(lab A) = A := by
    intro A hA
    ext x
    refine ⟨fun ⟨i, hi, hx⟩ ↦ hx ▸ (hlab A i).1 hi, fun hx ↦ ?_⟩
    obtain ⟨i, rfl⟩ : x ∈ Set.range σ := hr ▸ hA hx
    exact ⟨i, (hlab A i).2 hx, rfl⟩
  have himage_inj : ∀ s t : Finset (Fin 7), σ '' ↑s = σ '' ↑t → s = t := fun s t h ↦
    Finset.coe_injective ((Set.image_injective.2 hσ) h)
  -- the vertices of a facet, and its labels
  have hVG : ∀ G : Face H, extremePoints ℝ (G : Set W) = σ '' ↑(lab (G : Set W)) := by
    intro G
    have h : extremePoints ℝ (G : Set W) = (G : Set W) ∩ extremePoints ℝ H :=
      G.isFaceOf.extremePoints_eq
    rw [h]
    ext x
    constructor
    · rintro ⟨hxG, hx⟩
      obtain ⟨i, rfl⟩ : x ∈ Set.range σ := hr ▸ hx
      exact ⟨i, (hlab _ i).2 hxG, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(hlab _ i).1 hi, hV i⟩
  have hmemL : ∀ G : Face H, G.rank = 4 → lab (G : Set W) ∈ L := by
    intro G hG
    obtain ⟨s, hs, hGs⟩ := (hL _).1 ⟨G, hG, rfl⟩
    rw [hVG G] at hGs
    rwa [himage_inj _ _ hGs]
  have hexL : ∀ s ∈ L, ∃ G : Face H, G.rank = 4 ∧ lab (G : Set W) = s := by
    intro s hs
    obtain ⟨G, hG, hGs⟩ := (hL _).2 ⟨s, hs, rfl⟩
    exact ⟨G, hG, himage_inj _ _ ((hVG G).symm.trans hGs)⟩
  -- the omitted set of a facet
  have hdiff : ∀ G : Face H, extremePoints ℝ H \ (G : Set W) =
      σ '' ↑(Finset.univ \ lab (G : Set W)) := by
    intro G
    ext x
    constructor
    · rintro ⟨hx, hxG⟩
      obtain ⟨i, rfl⟩ : x ∈ Set.range σ := hr ▸ hx
      exact ⟨i, by simp [hlab, hxG], rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hV i, fun h ↦ by simp [hlab, h] at hi⟩
  -- omitted pairs, read on labels
  have hpair : ∀ i j : Fin 7, i ≠ j →
      (Finset.univ \ {i, j} ∈ L ↔ ({σ i, σ j} : Set W) ∈ omittedPairs H) := by
    intro i j hij
    rw [hH.pair_mem_omittedPairs_iff]
    have hij' : (σ '' ↑({i, j} : Finset (Fin 7)) : Set W) = {σ i, σ j} := by
      rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    constructor
    · intro hs
      obtain ⟨G, hG, hGs⟩ := hexL _ hs
      refine ⟨hσ.ne hij, G, hG, ?_⟩
      rw [hdiff G, hGs, ← hij']
      congr 1
      ext k
      simp
    · rintro ⟨-, G, hG, hGd⟩
      rw [hdiff G, ← hij'] at hGd
      have h1 := himage_inj _ _ hGd
      have h2 : lab (G : Set W) = Finset.univ \ {i, j} := by
        rw [← h1]; ext k; simp
      rw [← h2]
      exact hmemL G hG
  -- the family on labels
  have hinj : Set.InjOn lab ↑𝓙 := fun J hJ J' hJ' h ↦ by
    rw [← himage J (hsub J hJ).2, ← himage J' (hsub J' hJ').2, h]
  refine ⟨𝓙.image lab, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [Finset.card_image_of_injOn hinj]
  · intro J hJ
    obtain ⟨J₀, hJ₀, rfl⟩ := Finset.mem_image.1 hJ
    obtain ⟨x, hx⟩ := (hsub J₀ hJ₀).1
    obtain ⟨i, rfl⟩ : x ∈ Set.range σ := hr ▸ (hsub J₀ hJ₀).2 hx
    exact ⟨i, (hlab _ i).2 hx⟩
  · intro J hJ J' hJ' hne
    obtain ⟨J₀, hJ₀, rfl⟩ := Finset.mem_image.1 hJ
    obtain ⟨J₀', hJ₀', rfl⟩ := Finset.mem_image.1 hJ'
    have hne' : J₀ ≠ J₀' := fun h ↦ hne (h ▸ rfl)
    refine Finset.disjoint_left.2 fun i hi hi' ↦ ?_
    exact Set.disjoint_left.1 (hdisj J₀ hJ₀ J₀' hJ₀' hne') ((hlab _ i).1 hi) ((hlab _ i).1 hi')
  · intro J hJ v hv v' hv' hvv'
    obtain ⟨J₀, hJ₀, rfl⟩ := Finset.mem_image.1 hJ
    obtain ⟨hcov, hpart⟩ := hii J₀ hJ₀ (σ v) ((hlab _ v).1 hv) (σ v') ((hlab _ v').1 hv')
      (hσ.ne hvv')
    refine ⟨fun s hs ↦ ?_, fun u hu hu' ↦ ?_⟩
    · obtain ⟨G, hG, rfl⟩ := hexL s hs
      rcases hcov G hG with h | h
      · exact Or.inl ((hlab _ v).2 h)
      · exact Or.inr ((hlab _ v').2 h)
    · rw [hpair v u (Ne.symm hu), hpair v' u (Ne.symm hu')]
      exact hpart (σ u)
  · intro J hJ v hv
    obtain ⟨J₀, hJ₀, rfl⟩ := Finset.mem_image.1 hJ
    obtain ⟨G, hG, hvG, hcl⟩ := hiii J₀ hJ₀ (σ v) ((hlab _ v).1 hv)
    refine ⟨lab (G : Set W), hmemL G hG, fun h ↦ hvG ((hlab _ v).1 h), fun u hu ↦ ?_⟩
    obtain ⟨J', hJ', huJ'⟩ := hcl (σ u) (hV u) fun h ↦ hu ((hlab _ u).2 h)
    exact ⟨lab J', Finset.mem_image_of_mem _ hJ', (hlab _ u).2 huJ'⟩
  · rw [Finset.sum_image hinj, ← hH.coverFacetPairs_eq_labelledOmitPairs_empty hσ hr hL h4]
    have hsum : ∑ J ∈ 𝓙, labelledOmitPairs L (lab J) = ∑ J ∈ 𝓙, omitFacetPairs H J := by
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      rw [← hH.omitFacetPairs_image_eq_labelledOmitPairs hσ hr hL, himage J (hsub J hJ).2]
    rw [hsum]
    exact hcount

end KalaiD5
