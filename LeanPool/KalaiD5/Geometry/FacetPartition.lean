/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FacetPartitionPolar
public import LeanPool.KalaiD5.Geometry.TwoExtraFacets
public import LeanPool.KalaiD5.Geometry.CombIncidence
public import LeanPool.KalaiD5.Geometry.FaceInterval

/-!
# Polytopes with `d + 2` facets and no apex: the facet partition

* `PolytopeSet.exists_partition_facets`: the facets of a `d`-polytope `X` with `d + 2` facets that
  is not a pyramid split into two classes `s` and `sᶜ`, each with at least two members, such that
  every vertex avoids exactly two facets, one in each class, and for `G₁ ∈ s` and `G₂ ∈ sᶜ`
  exactly one vertex avoids both.

The proof runs on the facets of `X` itself rather than on the vertices of the
simplicial polar.
* `d ≥ 2`: a `0`-polytope has the single facet `∅`, and a `1`-polytope the two faces strictly
  between `∅` and `X` (`Face.ncard_Ioo_eq_two`).
* Every vertex lies in exactly `d` facets
  (`PolytopeSet.natCard_facets_mem_eq_of_forall_not_isPyramid`), so it avoids exactly two. A vertex
  `v` is the intersection of the facets through it (`IsFaceOf.eq_sInter_facets`), so it is
  determined by the two facets it avoids.
* Let `H` be the graph on the facets whose edges are the pairs avoided by some vertex. If `v`
  avoids `a` and `b`, and `c ∉ {a, b}`, then `v ∈ c`, and exactly two vertices lie in every facet
  other than `a`, `b`, `c` (`PolytopeSet.ncard_extremePoints_mem_facets_ne`, the polar step in
  `FacetPartitionPolar.lean`): `v` and a vertex avoiding `c` and one of `a`, `b`. So exactly one of
  `ac`, `bc` is an edge of `H`.
* `H` has an edge, and every facet `a` contains a vertex, whose pair avoids `a`.
  `exists_completeBipartite` makes `H` complete bipartite between `s` and `sᶜ`, both of size at
  least two.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

variable {X : Set E} {d : ℕ}

/-- A `d`-polytope with `d + 2` facets has `d ≥ 2`: for `d = 0` the only facet is `∅`, and for
`d = 1` the facets are the two faces strictly between `∅` and `X`. -/
private theorem two_le_of_natCard_facets (hX : PolytopeSet X)
    (hd : finrank ℝ (vectorSpan ℝ X) = d) (hq : Nat.card {G : Face X // G.rank = d} = d + 2) :
    2 ≤ d := by
  have := hX.finite_face
  by_contra h
  interval_cases d
  · have : Subsingleton {G : Face X // G.rank = 0} := ⟨fun G G' ↦ Subtype.ext
      (SetLike.coe_injective (((Face.rank_eq_zero_iff _).1 G.property).trans
        ((Face.rank_eq_zero_iff _).1 G'.property).symm))⟩
    have := Finite.card_le_one_iff_subsingleton.2 this
    omega
  · have hne : X.Nonempty := by
      rw [← ne_empty_iff_nonempty]
      rintro rfl
      rw [vectorSpan_empty, finrank_bot] at hd
      omega
    let bot : Face X := ⟨∅, IsFaceOf.empty⟩
    let top : Face X := ⟨X, IsFaceOf.self hX.convex⟩
    have hbot : bot.rank = 0 := (Face.rank_eq_zero_iff bot).2 rfl
    have htop : top.rank = 2 := by
      rw [Face.rank_eq_finrank_vectorSpan_add_one top hne]
      exact congrArg (· + 1) hd
    have hle : ∀ G : Face X, bot ≤ G := fun G x hx ↦ hx.elim
    obtain ⟨h2, hmid⟩ := Face.ncard_Ioo_eq_two hX (hle top) (by rw [htop, hbot])
    have h1 : Nat.card {G : Face X // G.rank = 1} = 2 := by
      rw [← h2, ← Nat.card_coe_set_eq]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun G ↦ ?_)
      refine ⟨fun hG ↦ ⟨lt_of_le_of_ne (hle G) fun h ↦ ?_,
        lt_of_le_of_ne G.isFaceOf.isExtreme.subset fun h ↦ ?_⟩, fun hG ↦ ?_⟩
      · rw [← h, hbot] at hG
        exact absurd hG zero_ne_one
      · rw [h, htop] at hG
        exact absurd hG (by decide)
      · have := hmid G hG
        rwa [hbot] at this
    omega

/-- Under the hypotheses of `exists_partition_facets`, every vertex avoids exactly two facets: it
lies in exactly `d` of the `d + 2` facets. -/
private theorem ncard_facets_notMem (hX : PolytopeSet X) (hd : finrank ℝ (vectorSpan ℝ X) = d)
    (hq : Nat.card {G : Face X // G.rank = d} = d + 2)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) {v : E} (hv : v ∈ extremePoints ℝ X) :
    {G : {G : Face X // G.rank = d} | v ∉ (G.val : Set E)}.ncard = 2 := by
  have := hX.finite_face
  have h := hX.natCard_facets_mem_eq_of_forall_not_isPyramid hd hq (fun R ↦ hnp R v) hv
  have h1 : {G : {G : Face X // G.rank = d} | v ∈ (G.val : Set E)}.ncard = d := by
    rw [← Nat.card_coe_set_eq]
    refine Eq.trans ?_ h
    exact Nat.card_congr ((Equiv.subtypeEquivRight fun _ ↦ Iff.rfl).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun G : Face X ↦ G.rank = d)
        (fun G ↦ v ∈ (G : Set E))))
  have hc := ncard_add_ncard_compl {G : {G : Face X // G.rank = d} | v ∈ (G.val : Set E)}
  have hcompl : {G : {G : Face X // G.rank = d} | v ∈ (G.val : Set E)}ᶜ =
      {G : {G : Face X // G.rank = d} | v ∉ (G.val : Set E)} := Set.ext fun _ ↦ Iff.rfl
  rw [hcompl, h1, hq] at hc
  omega

/-- **The facet partition**: let `X` be
a `d`-polytope with `d + 2` facets that is not a pyramid. Its facets split into two classes `s` and
`sᶜ`, each with at least two members, such that every vertex avoids exactly two facets, one in
`s` and one in `sᶜ`, and for every `G₁ ∈ s` and `G₂ ∈ sᶜ` exactly one vertex avoids both. -/
theorem exists_partition_facets {X : Set E} {d : ℕ} (hX : PolytopeSet X)
    (hd : finrank ℝ (vectorSpan ℝ X) = d) (hq : Nat.card {G : Face X // G.rank = d} = d + 2)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) :
    ∃ s : Set {G : Face X // G.rank = d}, 2 ≤ s.ncard ∧ 2 ≤ sᶜ.ncard ∧
      (∀ v ∈ extremePoints ℝ X, ∃ G₁ ∈ s, ∃ G₂ ∈ sᶜ, ∀ G : {G : Face X // G.rank = d},
        v ∉ (G.val : Set E) ↔ G = G₁ ∨ G = G₂) ∧
      ∀ G₁ ∈ s, ∀ G₂ ∈ sᶜ, ∃! v : E, v ∈ extremePoints ℝ X ∧ v ∉ (G₁.val : Set E) ∧
        v ∉ (G₂.val : Set E) := by
  classical
  have := hX.finite_face
  have h2 := two_le_of_natCard_facets hX hd hq
  have hne : X.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at hd
    omega
  have hsimple := fun v (hv : v ∈ extremePoints ℝ X) ↦
    hX.natCard_facets_mem_eq_of_forall_not_isPyramid hd hq (fun R ↦ hnp R v) hv
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  -- the facets avoiding a vertex `v`
  let avoid : E → Set {G : Face X // G.rank = k + 2} := fun v ↦ {G | v ∉ (G.val : Set E)}
  have havoid : ∀ v ∈ extremePoints ℝ X, (avoid v).ncard = 2 := fun v hv ↦
    ncard_facets_notMem hX hd hq hnp hv
  have hpair : ∀ v ∈ extremePoints ℝ X, ∀ a b : {G : Face X // G.rank = k + 2}, a ≠ b →
      v ∉ (a.val : Set E) → v ∉ (b.val : Set E) → avoid v = {a, b} := fun v hv a b hab ha hb ↦ by
    refine (eq_of_subset_of_ncard_le ?_ ?_ (toFinite _)).symm
    · rintro G (rfl | rfl)
      · exact ha
      · exact hb
    · rw [havoid v hv, ncard_pair hab]
  -- a vertex is determined by two facets avoiding it
  have hinj : ∀ v ∈ extremePoints ℝ X, ∀ w ∈ extremePoints ℝ X,
      ∀ a b : {G : Face X // G.rank = k + 2}, a ≠ b → v ∉ (a.val : Set E) → v ∉ (b.val : Set E) →
        w ∉ (a.val : Set E) → w ∉ (b.val : Set E) → w = v := by
    intro v hv w hw a b hab hva hvb hwa hwb
    let V : Face X := ⟨{v}, convex_singleton v, isExtreme_singleton.2 hv⟩
    have hVX : (V : Set E) ≠ X := fun h ↦ by
      change {v} = X at h
      rw [← h, vectorSpan_singleton, finrank_bot] at hd
      omega
    have hV := IsFaceOf.eq_sInter_facets hX V hVX
    have hwV : w ∈ (V : Set E) := by
      rw [hV]
      refine mem_iInter₂.2 fun G hG ↦ ?_
      by_contra hwG
      have : (⟨G, hG.1.trans hd⟩ : {G : Face X // G.rank = k + 2}) ∈ avoid w := hwG
      rw [hpair w hw a b hab hwa hwb] at this
      have hvG : v ∈ (G : Set E) := hG.2 (mem_singleton v)
      rcases this with h | h
      · exact hva (h ▸ hvG)
      · exact hvb (h ▸ hvG)
    exact hwV
  -- the graph of avoided pairs
  let H : SimpleGraph {G : Face X // G.rank = k + 2} :=
    { Adj := fun a b ↦ a ≠ b ∧ ∃ v ∈ extremePoints ℝ X, v ∉ (a.val : Set E) ∧ v ∉ (b.val : Set E)
      symm := ⟨fun _ _ ⟨hab, v, hv, ha, hb⟩ ↦ ⟨hab.symm, v, hv, hb, ha⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have htriple : ∀ a b c, H.Adj a b → c ≠ a → c ≠ b → (H.Adj a c ↔ ¬ H.Adj b c) := by
    rintro a b c ⟨hab, v, hv, hva, hvb⟩ hca hcb
    have hav := hpair v hv a b hab hva hvb
    have hvc : v ∈ (c.val : Set E) := by
      by_contra h
      have : c ∈ avoid v := h
      rw [hav] at this
      rcases this with h | h
      · exact hca h
      · exact hcb h
    set W := {w ∈ extremePoints ℝ X | ∀ G : Face X, G.rank = k + 2 → v ∈ (G : Set E) →
      G ≠ c.val → w ∈ (G : Set E)}
    have hW : W.ncard = 2 :=
      hX.ncard_extremePoints_mem_facets_ne hd hv (hsimple v hv) c.property hvc
    have hWfin : W.Finite := hX.extremePoints_finite.subset (sep_subset _ _)
    -- the vertices of `W` avoid only facets among `a`, `b`, `c`
    have hWiff : ∀ w ∈ extremePoints ℝ X, w ∈ W ↔
        ∀ G : {G : Face X // G.rank = k + 2}, w ∉ (G.val : Set E) → G = a ∨ G = b ∨ G = c := by
      intro w hw
      refine ⟨fun hwW G hwG ↦ ?_, fun h ↦ ⟨hw, fun G hG hvG hGc ↦ ?_⟩⟩
      · by_contra hG
        simp only [not_or] at hG
        have hvG : v ∈ (G.val : Set E) := by
          by_contra hvG
          have : G ∈ avoid v := hvG
          rw [hav] at this
          rcases this with h | h
          · exact hG.1 h
          · exact hG.2.1 h
        exact hwG (hwW.2 G.val G.property hvG fun h ↦ hG.2.2 (Subtype.ext h))
      · by_contra hwG
        rcases h ⟨G, hG⟩ hwG with h | h | h
        · exact hva (h ▸ hvG)
        · exact hvb (h ▸ hvG)
        · exact hGc (congrArg Subtype.val h)
    have hvW : v ∈ W := (hWiff v hv).2 fun G hG ↦ by
      have : G ∈ avoid v := hG
      rw [hav] at this
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    constructor
    · rintro ⟨-, w₁, hw₁, hw₁a, hw₁c⟩ ⟨-, w₂, hw₂, hw₂b, hw₂c⟩
      have h₁ : w₁ ∈ W := (hWiff w₁ hw₁).2 fun G hG ↦ by
        have : G ∈ avoid w₁ := hG
        rw [hpair w₁ hw₁ a c (Ne.symm hca) hw₁a hw₁c] at this
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      have h₂ : w₂ ∈ W := (hWiff w₂ hw₂).2 fun G hG ↦ by
        have : G ∈ avoid w₂ := hG
        rw [hpair w₂ hw₂ b c (Ne.symm hcb) hw₂b hw₂c] at this
        rcases this with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have h12 : w₁ ≠ w₂ := fun h ↦ hw₁c (by
        rw [hinj v hv w₁ hw₁ a b hab hva hvb hw₁a (h ▸ hw₂b)]
        exact hvc)
      have := (two_lt_ncard_iff hWfin).2 ⟨v, w₁, w₂, hvW, h₁, h₂,
        fun h ↦ hw₁c (h ▸ hvc), fun h ↦ hw₂c (h ▸ hvc), h12⟩
      omega
    · intro hbc
      obtain ⟨w, hwW, hwv⟩ := exists_ne_of_one_lt_ncard (by omega : 1 < W.ncard) v
      have hw := hwW.1
      have hWw := (hWiff w hw).1 hwW
      have hwc : w ∉ (c.val : Set E) := fun hwc ↦ hwv <| by
        have hsub : avoid w ⊆ {a, b} := fun G hG ↦ by
          rcases hWw G hG with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd (h ▸ hwc) hG
        have heq := eq_of_subset_of_ncard_le hsub (by rw [ncard_pair hab, havoid w hw])
          (toFinite _)
        have ha' : a ∈ avoid w := heq ▸ Or.inl rfl
        have hb' : b ∈ avoid w := heq ▸ Or.inr rfl
        exact hinj v hv w hw a b hab hva hvb ha' hb'
      obtain ⟨z, hz, hzc⟩ := exists_ne_of_one_lt_ncard
        (by rw [havoid w hw]; omega : 1 < (avoid w).ncard) c
      rcases hWw z hz with h | h | h
      · exact ⟨Ne.symm hca, w, hw, h ▸ hz, hwc⟩
      · exact absurd ⟨Ne.symm hcb, w, hw, h ▸ hz, hwc⟩ hbc
      · exact absurd h hzc
  have hedge : ∃ a b, H.Adj a b := by
    obtain ⟨v, hv⟩ := hX.extremePoints_nonempty hne
    obtain ⟨x, y, hxy, hxyv⟩ := ncard_eq_two.1 (havoid v hv)
    have hx : x ∈ avoid v := hxyv ▸ Or.inl rfl
    have hy : y ∈ avoid v := hxyv ▸ Or.inr rfl
    exact ⟨x, y, hxy, v, hv, hx, hy⟩
  have hcover : ∀ a, ∃ b c, H.Adj b c ∧ a ≠ b ∧ a ≠ c := by
    intro a
    have hane : (a.val : Set E).Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro h
      have := (Face.rank_eq_zero_iff a.val).2 h
      omega
    obtain ⟨v, hv⟩ := (a.val.isFaceOf.polytopeSet hX).extremePoints_nonempty hane
    have hva : v ∈ (a.val : Set E) ∩ extremePoints ℝ X := a.val.isFaceOf.extremePoints_eq ▸ hv
    obtain ⟨x, y, hxy, hxyv⟩ := ncard_eq_two.1 (havoid v hva.2)
    have hx : x ∈ avoid v := hxyv ▸ Or.inl rfl
    have hy : y ∈ avoid v := hxyv ▸ Or.inr rfl
    exact ⟨x, y, ⟨hxy, v, hva.2, hx, hy⟩, fun h ↦ hx (h ▸ hva.1), fun h ↦ hy (h ▸ hva.1)⟩
  obtain ⟨s, hs₁, hs₂, hsH⟩ := exists_completeBipartite H htriple hedge hcover
  refine ⟨s, hs₁, hs₂, fun v hv ↦ ?_, fun G₁ hG₁ G₂ hG₂ ↦ ?_⟩
  · obtain ⟨x, y, hxy, hxyv⟩ := ncard_eq_two.1 (havoid v hv)
    have hx : x ∈ avoid v := hxyv ▸ Or.inl rfl
    have hy : y ∈ avoid v := hxyv ▸ Or.inr rfl
    have hxys := (hsH x y).1 ⟨hxy, v, hv, hx, hy⟩
    have hmem : ∀ G : {G : Face X // G.rank = k + 2}, v ∉ (G.val : Set E) ↔ G = x ∨ G = y :=
      fun G ↦ by
        change G ∈ avoid v ↔ _
        rw [hxyv]
        rfl
    by_cases hxs : x ∈ s
    · exact ⟨x, hxs, y, hxys.1 hxs, hmem⟩
    · have hys : y ∈ s := not_not.1 fun h ↦ hxs (hxys.2 h)
      exact ⟨y, hys, x, hxs, fun G ↦ (hmem G).trans or_comm⟩
  · obtain ⟨hne₁₂, v, hv, h₁, h₂⟩ := (hsH G₁ G₂).2 ⟨fun _ ↦ hG₂, fun _ ↦ hG₁⟩
    exact ⟨v, ⟨hv, h₁, h₂⟩, fun w ⟨hw, hw₁, hw₂⟩ ↦ hinj v hv w hw G₁ G₂ hne₁₂ h₁ h₂ hw₁ hw₂⟩

end PolytopeSet

end KalaiD5
