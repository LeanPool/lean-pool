/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.FiveVertex
public import LeanPool.KalaiD5.LocalGeometry.IncidenceLabels

/-!
# Bipyramid vertices and their equatorial neighbours

Let `X` be a four-polytope and `p` a vertex with label `(α_p, β_p) = (1, 2)`, so that its vertex
figure is a triangular bipyramid. The *equatorial neighbours* are
`{w | IsEdge X p w ∧ edgeDefect X (segment ℝ p w) = 1}`; no definition is introduced.
* `PolytopeSet.edgeDefect_eq_zero_or_one` and `PolytopeSet.ncard_equatorial_eq_three` (a): every
  edge at `p` has defect `0` or `1`, and exactly three have defect `1`. This is the corner identity
  `2 β_p - α_p = ∑ δ` (`two_mul_facetExcess_sub_degreeExcess`) over the neighbours of `p`.
* `PolytopeSet.exists_twoFace_of_equatorial` (b): two equatorial edges lie in a common face of
  rank `3`.
* `PolytopeSet.eq_of_equatorial_mem` (c): a face through `p` and three equatorial neighbours is `X`.

For (b) and (c) the vertex figure `Y` at `p` (`exists_orderIso_Icc` at `{p} ≤ X`) is a
three-polytope with five vertices and six facets; the degree of the vertex of `[p, w]` in `Y` is
the number of faces of rank `3` through `[p, w]` (`natCard_facets_supset_edge_eq`), namely
`δ_{pw} + 3`, so the equatorial neighbours give the vertices of degree `4`, and
`five_vertex_types` (six facets) shows that three of them are pairwise adjacent and lie in no
common proper face.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {p : E}

namespace PolytopeSet

/-! ### Edges at `p` -/

/-- A segment from `p` determines its other endpoint. -/
private theorem eq_of_segment_eq {w w' : E} (hpw : p ≠ w) (h : segment ℝ p w = segment ℝ p w') :
    w = w' := by
  have hw : w ∈ extremePoints ℝ (segment ℝ p w') := by
    rw [← h, extremePoints_segment]; exact mem_insert_of_mem _ rfl
  rw [extremePoints_segment, mem_insert_iff, mem_singleton_iff] at hw
  exact hw.resolve_left hpw.symm

/-- The neighbours `w` of a vertex `p` correspond to the faces of rank `2` through `p`, by
`w ↦ [p, w]`. -/
private theorem exists_equiv_edges (hX : PolytopeSet X) (hp : p ∈ extremePoints ℝ X) :
    ∃ e : {w // IsEdge X p w} ≃ {K : Face X // K.rank = 2 ∧ p ∈ (K : Set E)},
      ∀ w, ((e w).val : Set E) = segment ℝ p w := by
  refine ⟨Equiv.ofBijective
    (fun w ↦ ⟨⟨segment ℝ p w, (isEdge_iff_isFaceOf_segment.1 w.property).2⟩,
      (Face.rank_eq_two_iff_of_coe_eq_segment _ rfl).2 (isEdge_iff_isFaceOf_segment.1 w.property).1,
      left_mem_segment ℝ p w⟩) ⟨?_, ?_⟩, fun w ↦ rfl⟩
  · intro w w' h
    exact Subtype.ext (eq_of_segment_eq (isEdge_iff_isFaceOf_segment.1 w.property).1
      (congrArg (fun K : {K : Face X // K.rank = 2 ∧ p ∈ (K : Set E)} ↦ (K.val : Set E)) h))
  · rintro ⟨K, hK, hpK⟩
    obtain ⟨a, -, b, -, hab, hG⟩ := (Face.rank_eq_two_iff hX K).1 hK
    have hp' : p ∈ extremePoints ℝ (K : Set E) := by
      have h : extremePoints ℝ (K : Set E) = (K : Set E) ∩ extremePoints ℝ X :=
        K.isFaceOf.extremePoints_eq
      rw [h]; exact ⟨hpK, hp⟩
    rw [hG, extremePoints_segment, mem_insert_iff, mem_singleton_iff] at hp'
    rcases hp' with rfl | rfl
    · exact ⟨⟨b, ⟨K, hK, hG⟩⟩, Subtype.ext (SetLike.coe_injective hG.symm)⟩
    · exact ⟨⟨a, ⟨K, hK, hG.trans (segment_symm ℝ a p)⟩⟩,
        Subtype.ext (SetLike.coe_injective (hG.trans (segment_symm ℝ a p)).symm)⟩

/-! ### (a) The equatorial neighbours -/

/-- **Part (a)**, first part: at a vertex of excess one of a four-polytope every
edge has defect `0` or `1`. -/
theorem edgeDefect_eq_zero_or_one (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hp : p ∈ extremePoints ℝ X) (hα : degreeExcess X p = 1) {w : E} (hpw : IsEdge X p w) :
    edgeDefect X (segment ℝ p w) = 0 ∨ edgeDefect X (segment ℝ p w) = 1 := by
  have h0 := hX.edgeDefect_nonneg h4 hp hpw
  have h1 := hX.edgeDefect_le_degreeExcess h4 hp hpw
  omega

/-- **Part (a)**, second part: a vertex `p` of a four-polytope with
`(α_p, β_p) = (1, 2)` has exactly three equatorial neighbours, the neighbours `w` with
`δ_{pw} = 1`. By the corner identity `2 β_p - α_p = ∑ δ = 3`, with every `δ ∈ {0, 1}`. -/
theorem ncard_equatorial_eq_three (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hp : p ∈ extremePoints ℝ X) (hα : degreeExcess X p = 1) (hβ : facetExcess X p = 2) :
    {w | IsEdge X p w ∧ edgeDefect X (segment ℝ p w) = 1}.ncard = 3 := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_edges hX hp
  have hsum := hX.two_mul_facetExcess_sub_degreeExcess h4 hp
  rw [hα, hβ, ← finsum_comp_equiv e] at hsum
  have hS : {w | IsEdge X p w}.Finite := by
    refine Set.finite_of_ncard_ne_zero ?_
    rw [← hX.natCard_edges_mem_eq_ncard_isEdge hp]
    have : 0 ≤ (Nat.card {G : Face X // G.rank = 2 ∧ p ∈ (G : Set E)} : ℤ) := by positivity
    rw [degreeExcess] at hα
    omega
  have hsum' : ∑ᶠ w : {w // IsEdge X p w}, edgeDefect X (segment ℝ p w) = 3 := by
    rw [← finsum_congr fun w ↦ congrArg (edgeDefect X) (he w)]; omega
  replace hsum' : ∑ᶠ w : ↥{w | IsEdge X p w}, edgeDefect X (segment ℝ p w) = 3 := hsum'
  rw [finsum_set_coe_eq_finsum_mem (f := fun w ↦ edgeDefect X (segment ℝ p w)) {w | IsEdge X p w},
    finsum_mem_eq_finite_toFinset_sum _ hS] at hsum'
  have hT : {w | IsEdge X p w ∧ edgeDefect X (segment ℝ p w) = 1} =
      ↑(hS.toFinset.filter fun w ↦ edgeDefect X (segment ℝ p w) = 1) := by
    ext w; simp
  rw [hT, Set.ncard_coe_finset]
  have : ∑ w ∈ hS.toFinset, edgeDefect X (segment ℝ p w) =
      ∑ w ∈ hS.toFinset, if edgeDefect X (segment ℝ p w) = 1 then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun w hw ↦ by
      have := hX.edgeDefect_eq_zero_or_one h4 hp hα (hS.mem_toFinset.1 hw)
      split_ifs <;> omega
  rw [this, Finset.sum_boole] at hsum'
  exact_mod_cast hsum'

/-! ### The vertex figure at `p` -/

/-- **The vertex figure as an order isomorphism** (the counting-in-interval lemma at `{p} ≤ X`):
the faces
of a four-polytope `X` through a vertex `p` are order isomorphic to the face poset of a
three-polytope `Y`, lowering ranks by `1`. -/
private theorem exists_figure (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hp : p ∈ extremePoints ℝ X) :
    ∃ Y : Set E, PolytopeSet Y ∧ finrank ℝ (vectorSpan ℝ Y) = 3 ∧
      ∃ Ψ : {K : Face X // p ∈ (K : Set E)} ≃o Face Y, ∀ K, (Ψ K).rank + 1 = K.val.rank := by
  let top : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  let vf : Face X := ⟨{p}, convex_singleton _, isExtreme_singleton.2 hp⟩
  have hpX : p ∈ X := extremePoints_subset hp
  have hvf : vf ≤ top := singleton_subset_iff.2 hpX
  have hvfrk : vf.rank = 1 := (Face.rank_eq_one_iff hX vf).2 ⟨p, hp, rfl⟩
  have htop : top.rank = 5 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one top ⟨p, hpX⟩
    change top.rank = finrank ℝ (vectorSpan ℝ X) + 1 at this
    omega
  obtain ⟨Y, hY, Ψ, hΨ⟩ := hX.exists_orderIso_Icc hvf
  have hrk := hΨ ⟨top, hvf, le_rfl⟩
  set Ytop : Face Y := Ψ ⟨top, hvf, le_rfl⟩
  have hYtop : Ytop.rank = 4 := by
    change Ytop.rank + vf.rank = top.rank at hrk
    omega
  have hYne : (Ytop : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff]
    omega
  have hYtopY : (Ytop : Set E) = Y := by
    refine subset_antisymm Ytop.isFaceOf.isExtreme.subset ?_
    let topY : Face Y := ⟨Y, IsFaceOf.self hY.convex⟩
    have : Ψ.symm topY ≤ ⟨top, hvf, le_rfl⟩ := (Ψ.symm topY).property.2
    have h2 : topY ≤ Ytop := by
      simpa using Ψ.monotone this
    exact h2
  have hvs := Face.rank_eq_finrank_vectorSpan_add_one Ytop hYne
  rw [hYtopY] at hvs
  let e₀ : {K : Face X // p ∈ (K : Set E)} ≃ Set.Icc vf top :=
    { toFun := fun K ↦ ⟨K.val, singleton_subset_iff.2 K.property, K.val.isFaceOf.isExtreme.subset⟩
      invFun := fun H ↦ ⟨H.val, H.property.1 rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨Y, hY, by omega, { toEquiv := e₀.trans Ψ.toEquiv, map_rel_iff' := ?_ }, fun K ↦ ?_⟩
  · intro K K'
    exact Ψ.le_iff_le
  · have := hΨ (e₀ K)
    change (Ψ (e₀ K)).rank + vf.rank = K.val.rank at this
    change (Ψ (e₀ K)).rank + 1 = K.val.rank
    omega

/-- The faces of rank `k` of the figure `Y` are the faces of rank `k + 1` of `X` through `p`. -/
private theorem natCard_rank_figure {Y : Set E} (Ψ : {K : Face X // p ∈ (K : Set E)} ≃o Face Y)
    (hΨ : ∀ K, (Ψ K).rank + 1 = K.val.rank) (k : ℕ) :
    Nat.card {H : Face Y // H.rank = k} =
      Nat.card {K : Face X // K.rank = k + 1 ∧ p ∈ (K : Set E)} :=
  Nat.card_congr
    { toFun := fun H ↦ ⟨(Ψ.symm H.val).val, by
        have := hΨ (Ψ.symm H.val)
        rw [Ψ.apply_symm_apply] at this
        have := H.property
        omega, (Ψ.symm H.val).property⟩
      invFun := fun K ↦ ⟨Ψ ⟨K.val, K.property.2⟩, by
        have h1 : (Ψ ⟨K.val, K.property.2⟩).rank + 1 = K.val.rank := hΨ ⟨K.val, K.property.2⟩
        have := K.property.1
        omega⟩
      left_inv := fun H ↦ Subtype.ext (by simp)
      right_inv := fun K ↦ Subtype.ext (by simp) }

/-- The faces of rank `k` of `Y` above the vertex-or-face `Ψ K` are the faces of rank `k + 1` of
`X` above `K`, for a face `K` through `p`. -/
private theorem natCard_rank_ge_figure {Y : Set E} (Ψ : {K : Face X // p ∈ (K : Set E)} ≃o Face Y)
    (hΨ : ∀ K, (Ψ K).rank + 1 = K.val.rank) (K : {K : Face X // p ∈ (K : Set E)}) (k : ℕ) :
    Nat.card {H : Face Y // H.rank = k ∧ Ψ K ≤ H} =
      Nat.card {G : Face X // G.rank = k + 1 ∧ K.val ≤ G} :=
  Nat.card_congr
    { toFun := fun H ↦ ⟨(Ψ.symm H.val).val, by
        have := hΨ (Ψ.symm H.val)
        rw [Ψ.apply_symm_apply] at this
        have := H.property.1
        omega, by
        have := Ψ.symm.monotone H.property.2
        rwa [Ψ.symm_apply_apply] at this⟩
      invFun := fun G ↦ ⟨Ψ ⟨G.val, G.property.2 K.property⟩, by
        have h1 : (Ψ ⟨G.val, G.property.2 K.property⟩).rank + 1 = G.val.rank := hΨ ⟨G.val,
            G.property.2 K.property⟩
        have := G.property.1
        omega, Ψ.monotone G.property.2⟩
      left_inv := fun H ↦ Subtype.ext (by simp)
      right_inv := fun G ↦ Subtype.ext (by simp) }

/-- **The combinatorial core of the bipyramid vertex lemma (b), (c)**: for three distinct equatorial
neighbours `x, y, z` of a vertex `p` with label `(1, 2)`, with `Kx, Ky, Kz` the edges `[p, x]`,
`[p, y]`, `[p, z]`, some face of rank `3` lies above `Kx` and `Ky`, and every face above all three
edges is `X`. -/
private theorem bipyramid_faces (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hp : p ∈ extremePoints ℝ X) (hα : degreeExcess X p = 1) (hβ : facetExcess X p = 2)
    {x y z : E} (hx : edgeDefect X (segment ℝ p x) = 1) (hy : edgeDefect X (segment ℝ p y) = 1)
    (hz : edgeDefect X (segment ℝ p z) = 1) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {Kx Ky Kz : Face X} (hKx : Kx.rank = 2 ∧ (Kx : Set E) = segment ℝ p x)
    (hKy : Ky.rank = 2 ∧ (Ky : Set E) = segment ℝ p y)
    (hKz : Kz.rank = 2 ∧ (Kz : Set E) = segment ℝ p z) :
    (∃ T : Face X, T.rank = 3 ∧ Kx ≤ T ∧ Ky ≤ T) ∧
      ∀ K : Face X, Kx ≤ K → Ky ≤ K → Kz ≤ K → (K : Set E) = X := by
  obtain ⟨Y, hY, h3, Ψ, hΨ⟩ := exists_figure hX h4 hp
  have hpx : p ∈ (Kx : Set E) := hKx.2 ▸ left_mem_segment ℝ p x
  have hpy : p ∈ (Ky : Set E) := hKy.2 ▸ left_mem_segment ℝ p y
  have hpz : p ∈ (Kz : Set E) := hKz.2 ▸ left_mem_segment ℝ p z
  -- the figure has five vertices and six facets
  have h5 : (extremePoints ℝ Y).ncard = 5 := by
    rw [← hY.natCard_rank_eq_one, natCard_rank_figure Ψ hΨ 1]
    change Nat.card {K : Face X // K.rank = 2 ∧ p ∈ (K : Set E)} = 5
    rw [degreeExcess] at hα
    omega
  have h6 : Nat.card {H : Face Y // H.rank = 3} = 6 := by
    rw [natCard_rank_figure Ψ hΨ 3]
    change Nat.card {K : Face X // K.rank = 4 ∧ p ∈ (K : Set E)} = 6
    rw [facetExcess] at hβ
    omega
  -- the vertex of `Y` of an equatorial edge has degree `4`
  have hvert : ∀ (w : E) (K : Face X) (hK : K.rank = 2 ∧ (K : Set E) = segment ℝ p w)
      (hpK : p ∈ (K : Set E)), edgeDefect X (segment ℝ p w) = 1 →
      ∃ a ∈ extremePoints ℝ Y, ((Ψ ⟨K, hpK⟩ : Face Y) : Set E) = {a} ∧
        Nat.card {G : Face Y // G.rank = 2 ∧ a ∈ (G : Set E)} = 4 := by
    intro w K hK hpK hw
    have hrk : (Ψ ⟨K, hpK⟩).rank = 1 := by
      have h1 : (Ψ ⟨K, hpK⟩).rank + 1 = K.rank := hΨ ⟨K, hpK⟩
      omega
    obtain ⟨a, ha, hKa⟩ := (Face.rank_eq_one_iff hY _).1 hrk
    refine ⟨a, ha, hKa, ?_⟩
    have hedge : IsEdge X p w := ⟨K, hK⟩
    have hc : Nat.card {H : Face Y // H.rank = 2 ∧ Ψ ⟨K, hpK⟩ ≤ H} =
        Nat.card {G : Face X // G.rank = 3 ∧ K ≤ G} := natCard_rank_ge_figure Ψ hΨ ⟨K, hpK⟩ 2
    have hf := hX.natCard_facets_supset_edge_eq h4 hedge
    rw [edgeDefect] at hw
    have e1 : Nat.card {G : Face Y // G.rank = 2 ∧ a ∈ (G : Set E)} =
        Nat.card {H : Face Y // H.rank = 2 ∧ Ψ ⟨K, hpK⟩ ≤ H} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun G ↦ and_congr_right fun _ ↦ by
        change a ∈ (G : Set E) ↔ ((Ψ ⟨K, hpK⟩ : Face Y) : Set E) ⊆ G
        rw [hKa, singleton_subset_iff])
    have e2 : Nat.card {G : Face X // G.rank = 3 ∧ segment ℝ p w ⊆ (G : Set E)} =
        Nat.card {G : Face X // G.rank = 3 ∧ K ≤ G} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun G ↦ and_congr_right fun _ ↦ by
        change _ ↔ (K : Set E) ⊆ G
        rw [hK.2])
    omega
  obtain ⟨a, ha, hKa, hda⟩ := hvert x Kx hKx hpx hx
  obtain ⟨b, hb, hKb, hdb⟩ := hvert y Ky hKy hpy hy
  obtain ⟨c, hc, hKc, hdc⟩ := hvert z Kz hKz hpz hz
  -- distinct neighbours give distinct vertices of `Y`
  have hne : ∀ {w w' : E} {K K' : Face X} (hK : K.rank = 2 ∧ (K : Set E) = segment ℝ p w)
      (hK' : K'.rank = 2 ∧ (K' : Set E) = segment ℝ p w') (hpK : p ∈ (K : Set E))
      (hpK' : p ∈ (K' : Set E)) {a b : E}, ((Ψ ⟨K, hpK⟩ : Face Y) : Set E) = {a} →
      ((Ψ ⟨K', hpK'⟩ : Face Y) : Set E) = {b} → w ≠ w' → a ≠ b := by
    intro w w' K K' hK hK' hpK hpK' a b ha hb hww' hab
    subst hab
    have h1 : Ψ ⟨K, hpK⟩ = Ψ ⟨K', hpK'⟩ := SetLike.coe_injective (ha.trans hb.symm)
    have h2 := congrArg (fun K : {K : Face X // p ∈ (K : Set E)} ↦ (K.val : Set E))
      (Ψ.injective h1)
    have hpw : p ≠ w := fun h ↦ by
      have := (Face.rank_eq_two_iff_of_coe_eq_segment K hK.2).1 hK.1
      exact this h
    exact hww' (eq_of_segment_eq hpw (hK.2.symm.trans (h2.trans hK'.2)))
  have hab := hne hKx hKy hpx hpy hKa hKb hxy
  have hac := hne hKx hKz hpx hpz hKa hKc hxz
  have hbc := hne hKy hKz hpy hpz hKb hKc hyz
  rcases hY.five_vertex_types h3 h5 with ⟨h5f, -⟩ | ⟨-, -, hsix⟩
  · omega
  obtain ⟨hedge, hall⟩ := hsix a ha b hb c hc hda hdb hdc hab hac hbc
  constructor
  · obtain ⟨L, hL2, hL⟩ := hedge
    refine ⟨(Ψ.symm L).val, ?_, ?_, ?_⟩
    · have := hΨ (Ψ.symm L)
      rw [Ψ.apply_symm_apply] at this
      omega
    · have h1 : Ψ ⟨Kx, hpx⟩ ≤ Ψ (Ψ.symm L) := by
        rw [Ψ.apply_symm_apply]
        change ((Ψ ⟨Kx, hpx⟩ : Face Y) : Set E) ⊆ L
        rw [hKa, hL, singleton_subset_iff]
        exact left_mem_segment ℝ a b
      exact Ψ.le_iff_le.1 h1
    · have h1 : Ψ ⟨Ky, hpy⟩ ≤ Ψ (Ψ.symm L) := by
        rw [Ψ.apply_symm_apply]
        change ((Ψ ⟨Ky, hpy⟩ : Face Y) : Set E) ⊆ L
        rw [hKb, hL, singleton_subset_iff]
        exact right_mem_segment ℝ a b
      exact Ψ.le_iff_le.1 h1
  · intro K hxK hyK hzK
    have hpK : p ∈ (K : Set E) := hxK hpx
    have hG : ((Ψ ⟨K, hpK⟩ : Face Y) : Set E) = Y := by
      refine hall _ ?_ ?_ ?_
      · have := Ψ.monotone (show (⟨Kx, hpx⟩ : {K : Face X // p ∈ (K : Set E)}) ≤ ⟨K, hpK⟩ from hxK)
        exact this (by change a ∈ ((Ψ ⟨Kx, hpx⟩ : Face Y) : Set E); rw [hKa]; rfl)
      · have := Ψ.monotone (show (⟨Ky, hpy⟩ : {K : Face X // p ∈ (K : Set E)}) ≤ ⟨K, hpK⟩ from hyK)
        exact this (by change b ∈ ((Ψ ⟨Ky, hpy⟩ : Face Y) : Set E); rw [hKb]; rfl)
      · have := Ψ.monotone (show (⟨Kz, hpz⟩ : {K : Face X // p ∈ (K : Set E)}) ≤ ⟨K, hpK⟩ from hzK)
        exact this (by change c ∈ ((Ψ ⟨Kz, hpz⟩ : Face Y) : Set E); rw [hKc]; rfl)
    refine subset_antisymm K.isFaceOf.isExtreme.subset ?_
    let top : {K : Face X // p ∈ (K : Set E)} := ⟨⟨X, IsFaceOf.self hX.convex⟩,
      extremePoints_subset hp⟩
    have : top ≤ ⟨K, hpK⟩ := Ψ.le_iff_le.1 fun v hv ↦ by
      have h1 := (Ψ top).isFaceOf.isExtreme.subset hv
      change v ∈ ((Ψ ⟨K, hpK⟩ : Face Y) : Set E)
      rw [hG]; exact h1
    exact this

/-! ### (b), (c) Equatorial edges -/

/-- **Part (b)**: for distinct equatorial neighbours `x, y` of a vertex `p` with
`(α_p, β_p) = (1, 2)` of a four-polytope, some face of rank `3` of `X` contains `[p, x]` and
`[p, y]`: the vertices of the bipyramid figure of the two edges are adjacent. -/
theorem exists_twoFace_of_equatorial (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hp : p ∈ extremePoints ℝ X) (hα : degreeExcess X p = 1) (hβ : facetExcess X p = 2)
    {x y : E} (hx : IsEdge X p x ∧ edgeDefect X (segment ℝ p x) = 1)
    (hy : IsEdge X p y ∧ edgeDefect X (segment ℝ p y) = 1) (hxy : x ≠ y) :
    ∃ T : Face X, T.rank = 3 ∧ segment ℝ p x ⊆ (T : Set E) ∧ segment ℝ p y ⊆ (T : Set E) := by
  -- the third equatorial neighbour
  obtain ⟨z, hz, hzx, hzy⟩ : ∃ z ∈ {w | IsEdge X p w ∧ edgeDefect X (segment ℝ p w) = 1},
      z ≠ x ∧ z ≠ y := by
    by_contra hcon
    push Not at hcon
    have hsub : {w | IsEdge X p w ∧ edgeDefect X (segment ℝ p w) = 1} ⊆ {x, y} := fun w hw ↦ by
      by_cases hwx : w = x
      · exact Or.inl hwx
      · exact Or.inr (hcon w hw hwx)
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [hX.ncard_equatorial_eq_three h4 hp hα hβ, Set.ncard_pair hxy] at this
    omega
  obtain ⟨Kx, hKx⟩ := hx.1
  obtain ⟨Ky, hKy⟩ := hy.1
  obtain ⟨Kz, hKz⟩ := hz.1
  obtain ⟨⟨T, hT, hxT, hyT⟩, -⟩ := hX.bipyramid_faces h4 hp hα hβ hx.2 hy.2 hz.2 hxy
    (Ne.symm hzx) (Ne.symm hzy) hKx hKy hKz
  exact ⟨T, hT, hKx.2 ▸ hxT, hKy.2 ▸ hyT⟩

/-- **Part (c)**: for distinct equatorial neighbours `x, y, z` of a vertex `p`
with `(α_p, β_p) = (1, 2)` of a four-polytope, every face of `X` containing `p, x, y, z` is `X`:
the equator of the bipyramid figure is not contained in a proper face. -/
theorem eq_of_equatorial_mem (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hp : p ∈ extremePoints ℝ X) (hα : degreeExcess X p = 1) (hβ : facetExcess X p = 2)
    {x y z : E} (hx : IsEdge X p x ∧ edgeDefect X (segment ℝ p x) = 1)
    (hy : IsEdge X p y ∧ edgeDefect X (segment ℝ p y) = 1)
    (hz : IsEdge X p z ∧ edgeDefect X (segment ℝ p z) = 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (K : Face X) (hpK : p ∈ (K : Set E))
    (hxK : x ∈ (K : Set E)) (hyK : y ∈ (K : Set E)) (hzK : z ∈ (K : Set E)) :
    (K : Set E) = X := by
  obtain ⟨Kx, hKx⟩ := hx.1
  obtain ⟨Ky, hKy⟩ := hy.1
  obtain ⟨Kz, hKz⟩ := hz.1
  refine (hX.bipyramid_faces h4 hp hα hβ hx.2 hy.2 hz.2 hxy hxz hyz hKx hKy hKz).2 K ?_ ?_ ?_
  · rw [show Kx ≤ K ↔ (Kx : Set E) ⊆ K from Iff.rfl, hKx.2]
    exact K.isFaceOf.convex.segment_subset hpK hxK
  · rw [show Ky ≤ K ↔ (Ky : Set E) ⊆ K from Iff.rfl, hKy.2]
    exact K.isFaceOf.convex.segment_subset hpK hyK
  · rw [show Kz ≤ K ↔ (Kz : Set E) ⊆ K from Iff.rfl, hKz.2]
    exact K.isFaceOf.convex.segment_subset hpK hzK

end PolytopeSet

end KalaiD5
