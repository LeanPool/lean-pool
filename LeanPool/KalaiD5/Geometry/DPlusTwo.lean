/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FacetPartition
public import LeanPool.KalaiD5.Geometry.CombModelCounts
public import LeanPool.KalaiD5.Geometry.CombIncidence

/-!
# Two extra facets: a `d`-polytope with `d + 2` facets has type `pyr^h (Δ_p × Δ_q)`

* `PolytopeSet.exists_combEquiv_pyrModel_of_natCard_facets`: a `d`-polytope `X` with `d + 2` facets
  is combinatorially equivalent to `pyrModel h (simplexModel p ×ˢ simplexModel q)` for some
  `p, q ≥ 1` and `h` with `p + q + h = d`. Here `p, q` are one less than the sizes of the two
groups of facets, so that no   subtraction appears in the statement. The ambient space is an
arbitrary real vector space.

The proof is a strong induction on `d`, as follows.
* (i) If `X` is a pyramid over `R` with apex `a`, then `R` is nonempty (a pyramid over `∅` is a
  point, which has one facet, not two), has dimension `d - 1` (`IsPyramid.finrank_vectorSpan`) and
  `(d - 1) + 2` facets (`IsPyramid.natCard_facets`). By induction `R` has the type of
  `pyrModel h' (Δ_p × Δ_q)`. The face poset of `X` is `Face R × Bool`
  (`IsPyramid.exists_orderIso`), that of `pyrModel h B` is `Face B × (Fin h → Bool)`
  (`pyrModel_orderIso`), and `(Fin h' → Bool) × Bool ≃o (Fin (h' + 1) → Bool)` (`Fin.snocOrderIso`),
  so `X` has the type of `pyrModel (h' + 1) (Δ_p × Δ_q)`.
* (ii)-(iv) Otherwise `PolytopeSet.exists_partition_facets` splits the facets into `s` and `sᶜ`.
  Put `p = |s| - 1` and `q = |sᶜ| - 1`; both cardinalities are at least `2`, so the subtraction is
  harmless, and `|s| + |sᶜ| = d + 2` gives `p + q = d`.
* (v) `exists_equiv_of_partition` indexes `s` by `Fin (p + 1)` and `sᶜ` by `Fin (q + 1)` and the
  vertices by the pairs `(i, j)` of avoided facets. The vertices of `Δ_p × Δ_q` are the points
  `(eᵢ, eⱼ)` (`extremePoints_simplexModel_prod`) and its facets are indexed by
  `Fin (p + 1) ⊕ Fin (q + 1)` (`exists_facetEquiv_simplexModel_prod`), with `(eᵢ, eⱼ)` avoiding
  exactly the facets `inl i` and `inr j`. Incidences match, so `combEquiv_of_incidence` gives
  `CombEquiv X (Δ_p × Δ_q)`, and `combEquiv_pyrModel_zero` the case `h = 0`.

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-! ### Indexing the facets and vertices by the partition -/

section Partition

/-- The combinatorial core of step (v). Let the elements of a finite type `α` be split into `s`
and `sᶜ` of sizes `p + 1` and `q + 1`, and let `avoid v G` be a relation between `ν` and `α` such
that every `v` avoids exactly one element of each class and every pair of one element of each
class is avoided by exactly one `v`. Then `α` is indexed by `Fin (p + 1) ⊕ Fin (q + 1)` and `ν` by
`Fin (p + 1) × Fin (q + 1)`, so that `v` avoids `G` iff `G` is the `i`-th of `s` or the `j`-th of
`sᶜ`, where `(i, j)` is the index of `v`. -/
private theorem exists_equiv_of_partition {ν α : Type*} [Finite α] {s : Set α} {p q : ℕ}
    (hs : s.ncard = p + 1) (hsc : sᶜ.ncard = q + 1) (avoid : ν → α → Prop)
    (h₁ : ∀ v, ∃ G₁ ∈ s, ∃ G₂ ∈ sᶜ, ∀ G, avoid v G ↔ G = G₁ ∨ G = G₂)
    (h₂ : ∀ G₁ ∈ s, ∀ G₂ ∈ sᶜ, ∃! v, avoid v G₁ ∧ avoid v G₂) :
    ∃ (ek : α ≃ Fin (p + 1) ⊕ Fin (q + 1)) (ev : ν ≃ Fin (p + 1) × Fin (q + 1)),
      ∀ v G, avoid v G ↔ ek G = Sum.inl (ev v).1 ∨ ek G = Sum.inr (ev v).2 := by
  classical
  have hcs : Nat.card s = p + 1 := by rw [Nat.card_coe_set_eq, hs]
  have hct : Nat.card (sᶜ : Set α) = q + 1 := by rw [Nat.card_coe_set_eq, hsc]
  have : Finite s := inferInstance
  have : Finite (sᶜ : Set α) := inferInstance
  let es : Fin (p + 1) ≃ s := (Finite.equivFinOfCardEq hcs).symm
  let et : Fin (q + 1) ≃ (sᶜ : Set α) := (Finite.equivFinOfCardEq hct).symm
  let ek : α ≃ Fin (p + 1) ⊕ Fin (q + 1) :=
    (Equiv.Set.sumCompl s).symm.trans (Equiv.sumCongr es.symm et.symm)
  have hk₁ : ∀ G i, ek G = Sum.inl i ↔ G = es i := by
    intro G i
    by_cases hG : G ∈ s
    · simp only [ek, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hG,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq, Equiv.symm_apply_eq]
      exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
    · simp only [ek, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_notMem hG,
        Equiv.sumCongr_apply, Sum.map_inr, reduceCtorEq, false_iff]
      exact fun h ↦ hG (h ▸ (es i).property)
  have hk₂ : ∀ G j, ek G = Sum.inr j ↔ G = et j := by
    intro G j
    by_cases hG : G ∈ s
    · simp only [ek, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hG,
        Equiv.sumCongr_apply, Sum.map_inl, reduceCtorEq, false_iff]
      exact fun h ↦ (et j).property (h ▸ hG)
    · simp only [ek, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_notMem hG,
        Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq, Equiv.symm_apply_eq]
      exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  -- a vertex avoiding one element of each class avoids exactly these
  have key : ∀ v, ∀ G₁ ∈ s, ∀ G₂ ∈ sᶜ, avoid v G₁ → avoid v G₂ →
      ∀ G, avoid v G ↔ G = G₁ ∨ G = G₂ := by
    intro v G₁ hG₁ G₂ hG₂ a₁ a₂ G
    obtain ⟨H₁, hH₁, H₂, hH₂, hH⟩ := h₁ v
    have e₁ : G₁ = H₁ := by
      rcases (hH G₁).1 a₁ with h | h
      · exact h
      · exact absurd (h ▸ hG₁) hH₂
    have e₂ : G₂ = H₂ := by
      rcases (hH G₂).1 a₂ with h | h
      · exact absurd (h ▸ hG₂) (not_not.2 hH₁)
      · exact h
    rw [hH, e₁, e₂]
  let g : Fin (p + 1) × Fin (q + 1) → ν := fun ij ↦
    Classical.choose (h₂ (es ij.1) (es ij.1).property (et ij.2) (et ij.2).property).exists
  have hg : ∀ ij, avoid (g ij) (es ij.1) ∧ avoid (g ij) (et ij.2) := fun ij ↦
    Classical.choose_spec (h₂ (es ij.1) (es ij.1).property (et ij.2) (et ij.2).property).exists
  have hbij : Function.Bijective g := by
    constructor
    · intro ij ij' h
      have k := key (g ij) _ (es ij.1).property _ (et ij.2).property (hg ij).1 (hg ij).2
      have k' := hg ij'
      rw [← h] at k'
      refine Prod.ext (es.injective (Subtype.ext ?_)) (et.injective (Subtype.ext ?_))
      · rcases (k _).1 k'.1 with h' | h'
        · exact h'.symm
        · exact absurd (es ij'.1).property (by rw [h']; exact (et ij.2).property)
      · rcases (k _).1 k'.2 with h' | h'
        · exact absurd (es ij.1).property (by rw [← h']; exact (et ij'.2).property)
        · exact h'.symm
    · intro v
      obtain ⟨H₁, hH₁, H₂, hH₂, hH⟩ := h₁ v
      refine ⟨(es.symm ⟨H₁, hH₁⟩, et.symm ⟨H₂, hH₂⟩), ?_⟩
      have := hg (es.symm ⟨H₁, hH₁⟩, et.symm ⟨H₂, hH₂⟩)
      simp only [Equiv.apply_symm_apply] at this
      exact (h₂ H₁ hH₁ H₂ hH₂).unique this
        ⟨(hH H₁).2 (Or.inl rfl), (hH H₂).2 (Or.inr rfl)⟩
  let ev : ν ≃ Fin (p + 1) × Fin (q + 1) := (Equiv.ofBijective g hbij).symm
  refine ⟨ek, ev, fun v G ↦ ?_⟩
  have hv : g (ev v) = v := (Equiv.ofBijective g hbij).apply_symm_apply v
  rw [hk₁, hk₂]
  have k := key (g (ev v)) _ (es (ev v).1).property _ (et (ev v).2).property (hg _).1 (hg _).2 G
  rwa [hv] at k

end Partition

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### The models -/

section Models

/-- `Δ_p × Δ_q` is a polytope. -/
private theorem polytopeSet_simplexModel_prod (p q : ℕ) :
    PolytopeSet (simplexModel p ×ˢ simplexModel q) :=
  (polytopeSet_simplexModel p).prod (polytopeSet_simplexModel q)

/-- Adding one more `Bool` coordinate: `(Fin h → Bool) × Bool ≃o (Fin (h + 1) → Bool)`. -/
private def orderIsoBoolSnoc (h : ℕ) : (Fin h → Bool) × Bool ≃o (Fin (h + 1) → Bool) :=
  OrderIso.prodComm.trans (Fin.snocOrderIso (fun _ ↦ Bool))

/-- If `R` has the type of `pyrModel h B`, then every pyramid `X` over `R` has the type of
`pyrModel (h + 1) B`: step (i) of the proof of `exists_combEquiv_pyrModel_of_natCard_facets`. -/
private theorem combEquiv_pyrModel_succ_of_isPyramid {V : Type*} [AddCommGroup V] [Module ℝ V]
    {X R : Set E} {a : E} {B : Set V} (hB : PolytopeSet B) (h : ℕ) (hX : IsPyramid X R a)
    (hR : CombEquiv R (pyrModel h B)) : CombEquiv X (pyrModel (h + 1) B) := by
  obtain ⟨e₁, -⟩ := hX.exists_orderIso
  obtain ⟨f⟩ := hR
  obtain ⟨g, -⟩ := pyrModel_orderIso hB h
  obtain ⟨g', -⟩ := pyrModel_orderIso hB (h + 1)
  exact ⟨e₁.trans ((orderIsoProdCongr f (OrderIso.refl Bool)).trans
    ((orderIsoProdCongr g (OrderIso.refl Bool)).trans
    ((OrderIso.prodAssoc _ _ _).trans
    ((orderIsoProdCongr (OrderIso.refl _) (orderIsoBoolSnoc h)).trans g'.symm))))⟩

end Models

/-! ### The theorem -/

namespace PolytopeSet

variable {X : Set E} {d : ℕ}

/-- A pyramid over the empty set is a point, which has one facet and not two. -/
private theorem false_of_isPyramid_empty {a : E} (hX : PolytopeSet X) (hP : IsPyramid X ∅ a)
    (hd : finrank ℝ (vectorSpan ℝ X) = d) (hq : Nat.card {G : Face X // G.rank = d} = d + 2) :
    False := by
  have := hX.finite_face
  have hX1 : X = {a} := by rw [hP.eq_convexHull]; simp
  rw [hX1, vectorSpan_singleton, finrank_bot] at hd
  subst hd
  have : Subsingleton {G : Face X // G.rank = 0} := ⟨fun G G' ↦ Subtype.ext
    (SetLike.coe_injective (((Face.rank_eq_zero_iff _).1 G.property).trans
      ((Face.rank_eq_zero_iff _).1 G'.property).symm))⟩
  have := Finite.card_le_one_iff_subsingleton.2 this
  omega

/-- The case of a pyramid in step (i) of the proof of
`exists_combEquiv_pyrModel_of_natCard_facets`: if the base `R` of the pyramid `X` has the type of
`pyrModel h' (Δ_p × Δ_q)` then `X` has the type of `pyrModel (h' + 1) (Δ_p × Δ_q)`. -/
private theorem exists_of_isPyramid {R : Set E} {a : E} (hX : PolytopeSet X) (hP : IsPyramid X R a)
    (hd : finrank ℝ (vectorSpan ℝ X) = d) (hq : Nat.card {G : Face X // G.rank = d} = d + 2)
    (ih : ∀ m < d, ∀ {Y : Set E}, PolytopeSet Y → finrank ℝ (vectorSpan ℝ Y) = m →
      Nat.card {G : Face Y // G.rank = m} = m + 2 →
      ∃ p q h : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ p + q + h = m ∧
        CombEquiv Y (pyrModel h (simplexModel p ×ˢ simplexModel q))) :
    ∃ p q h : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ p + q + h = d ∧
      CombEquiv X (pyrModel h (simplexModel p ×ˢ simplexModel q)) := by
  rcases R.eq_empty_or_nonempty with rfl | hRne
  · exact (false_of_isPyramid_empty hX hP hd hq).elim
  have hdR := hP.finrank_vectorSpan hRne
  have hfac := hP.natCard_facets hRne
  rw [hd] at hfac
  rw [hd] at hdR
  set d' := finrank ℝ (vectorSpan ℝ R) with hd'
  obtain ⟨p, q, h, hp, hq', hsum, hc⟩ := ih d' (by omega) hP.polytopeSet rfl (by omega)
  exact ⟨p, q, h + 1, hp, hq', by omega,
    combEquiv_pyrModel_succ_of_isPyramid (polytopeSet_simplexModel_prod p q) h hP hc⟩

/-- The case without an apex, steps (ii)-(v) of the proof of
`exists_combEquiv_pyrModel_of_natCard_facets`: the type is `Δ_p × Δ_q`, that is `h = 0`. -/
private theorem exists_of_forall_not_isPyramid (hX : PolytopeSet X)
    (hd : finrank ℝ (vectorSpan ℝ X) = d) (hq : Nat.card {G : Face X // G.rank = d} = d + 2)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) :
    ∃ p q h : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ p + q + h = d ∧
      CombEquiv X (pyrModel h (simplexModel p ×ˢ simplexModel q)) := by
  classical
  have := hX.finite_face
  obtain ⟨s, hs2, hsc2, hv, hpair⟩ := hX.exists_partition_facets hd hq hnp
  have hsum : s.ncard + sᶜ.ncard = d + 2 := by rw [Set.ncard_add_ncard_compl, hq]
  obtain ⟨p, hp⟩ : ∃ p, s.ncard = p + 1 := ⟨s.ncard - 1, by omega⟩
  obtain ⟨q, hq'⟩ : ∃ q, sᶜ.ncard = q + 1 := ⟨sᶜ.ncard - 1, by omega⟩
  have hpq : p + q = d := by omega
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  obtain ⟨ek, ev, hev⟩ := exists_equiv_of_partition (ν := extremePoints ℝ X) hp hq'
    (fun v G ↦ (v : E) ∉ ((G.val : Face X) : Set E)) (fun v ↦ hv v v.property) fun G₁ hG₁ G₂ hG₂
        ↦ by
    obtain ⟨v, ⟨hv, a, b⟩, huniq⟩ := hpair G₁ hG₁ G₂ hG₂
    exact ⟨⟨v, hv⟩, ⟨a, b⟩, fun w ⟨a', b'⟩ ↦ Subtype.ext (huniq w ⟨w.property, a', b'⟩)⟩
  have hY := polytopeSet_simplexModel_prod p q
  have hdY := finrank_vectorSpan_simplexModel_prod p q
  obtain ⟨e, he⟩ := exists_facetEquiv_simplexModel_prod hp1 hq1
  let f : Fin (p + 1) × Fin (q + 1) → (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ) := fun ij ↦
    ((Pi.single ij.1 1 : Fin (p + 1) → ℝ), (Pi.single ij.2 1 : Fin (q + 1) → ℝ))
  have hf : Function.Injective f := by
    intro ij ij' h
    simp only [f, Prod.mk.injEq] at h
    refine Prod.ext ?_ ?_
    · simpa [Pi.single_apply, eq_comm] using congrFun h.1 ij.1
    · simpa [Pi.single_apply, eq_comm] using congrFun h.2 ij.2
  let ev' : extremePoints ℝ X ≃ extremePoints ℝ (simplexModel p ×ˢ simplexModel q) :=
    (ev.trans (Equiv.ofInjective f hf)).trans
      (Set.equivOfEq (extremePoints_simplexModel_prod p q).symm)
  let ι : {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)} ≃ {G : Face X // G.rank = d} :=
    Equiv.subtypeEquivRight fun G ↦ by rw [hd]
  let κ : {G : Face (simplexModel p ×ˢ simplexModel q) // G.rank = p + q} ≃
      {G : Face (simplexModel p ×ˢ simplexModel q) //
        G.rank = finrank ℝ (vectorSpan ℝ (simplexModel p ×ˢ simplexModel q))} :=
    Equiv.subtypeEquivRight fun G ↦ by rw [hdY]
  have hinc : ∀ (v : extremePoints ℝ X)
      (G : {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)}),
      (v : E) ∈ (G.val : Set E) ↔
          (ev' v).val ∈ (((ι.trans (ek.trans (e.trans κ))) G).val : Set _) := by
    intro v G
    rw [← not_iff_not]
    exact (hev v (ι G)).trans (he (ev v).1 (ev v).2 (ek (ι G))).symm
  exact ⟨p, q, 0, hp1, hq1, by omega,
    (combEquiv_of_incidence hX hY ev' (ι.trans (ek.trans (e.trans κ))) hinc).trans
      (combEquiv_pyrModel_zero hY).symm⟩

/-- **Two extra facets**: a `d`-polytope `X` with
`d + 2` facets is combinatorially equivalent to `pyrModel h (Δ_p × Δ_q)` for some `p, q ≥ 1` and
`h` with `p + q + h = d`. Here `p, q` are C's `p - 1, q - 1`. -/
theorem exists_combEquiv_pyrModel_of_natCard_facets {X : Set E} {d : ℕ} (hX : PolytopeSet X)
    (hd : finrank ℝ (vectorSpan ℝ X) = d) (hq : Nat.card {G : Face X // G.rank = d} = d + 2) :
    ∃ p q h : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ p + q + h = d ∧
      CombEquiv X (pyrModel h (simplexModel p ×ˢ simplexModel q)) := by
  induction d using Nat.strong_induction_on generalizing X with
  | _ d ih =>
    by_cases hpyr : ∃ (R : Set E) (a : E), IsPyramid X R a
    · obtain ⟨R, a, hP⟩ := hpyr
      exact exists_of_isPyramid hX hP hd hq fun m hm _ hY hdY hqY ↦ ih m hm hY hdY hqY
    · exact exists_of_forall_not_isPyramid hX hd hq fun R a hP ↦ hpyr ⟨R, a, hP⟩

end PolytopeSet

end KalaiD5
