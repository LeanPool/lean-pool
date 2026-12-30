/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv
public import LeanPool.KalaiD5.LocalGeometry.IncidenceLabels
public import LeanPool.KalaiD5.LocalGeometry.VertexCharge

/-!
# Central-incidence capacity over all facets

Let `P` be a five-polytope with core point `0` and `Q = polar P`. The face anti-isomorphism
`polarFaceEquiv` sends the vertices `{w}` of `P` to the facets `G_w` of `Q` and the facets `F`
of `P` to the vertices `{y_F}` of `Q`, with `rk G + rk G^◇ = 6` (`rank_add_rank_polarFaceEquiv`).
The faces of a face `F` through `w` are the faces `K` of `P` with `{w} ≤ K ≤ F` and the same rank;
the anti-isomorphism maps this interval onto the interval
`[F^◇, G_w]` of `Q`, exchanging ranks `k` and `6 - k`.
* (a) `mem_polarFace_singleton_iff` (`w ∈ F ↔ y_F ∈ G_w`) and
  `degreeExcess_polarFace_eq_facetExcess` (`α^{G_w}_{y_F} = β^F_w`, `β^{G_w}_{y_F} = α^F_w`).
  The count of the interval is `natCard_interval_eq_of_antiEquiv`; the faces of a face through a
  vertex are `natCard_face_mem_eq`. Both are proved for an arbitrary rank-reversing anti-isomorphism
  `e : Face X ≃o (Face Z)ᵒᵈ`, so that the two directions of (b) are one proof (`exchange_*`).
* (b) `two_mul_sum_charge_le`, `two_mul_sum_charge_polar_le`: `2 ∑_{F ∈ I} u(F) ≤ ∑_G
  min (p u(G)) (u(G) + z(G))` for a set `I` of `p` facets, and the same with the roles exchanged.
  Both come from the exchange (a), `sum_degreeExcess`, `sum_facetExcess`, `facetExcess_nonneg` and
  `facetExcess_le_charge`; there is no bipolar argument.
* (c) `two_mul_charge_le_finsum_charge_polar`, `two_mul_charge_polar_le_finsum_charge`: `p = 1`.
* (d) `finsum_charge_gap`: `R = S = 0` or `R, S ≥ 2`.

All quantities are in `ℤ`; facets and antipodal pairs are different counting units, and this file
only counts facets.
-/

@[expose] public section

open Set Module

namespace KalaiD5

namespace PolytopeSet

section Abstract

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  {X : Set E} {Z : Set E'}

/-- The faces of rank `k` of a face `F` of `X` through the vertex `a` are the faces `K` of `X` of
rank `k` with `W ≤ K ≤ F`, where `W` is the face `{a}`. -/
theorem natCard_face_mem_eq (F W : Face X) {a : E} (hW : (W : Set E) = {a}) (k : ℕ) :
    Nat.card {K : Face (F : Set E) // K.rank = k ∧ a ∈ (K : Set E)} =
      Nat.card {K : Face X // K.rank = k ∧ W ≤ K ∧ K ≤ F} := by
  refine Nat.card_congr
    { toFun := fun K ↦ ⟨F.ofFace K.val, K.property.1, ?_, ?_⟩
      invFun := fun K ↦ ⟨⟨K.val, K.val.isFaceOf.of_subset F.isFaceOf K.property.2.2⟩, K.property.1,
          ?_⟩
      left_inv := fun K ↦ rfl
      right_inv := fun K ↦ rfl }
  · rw [← SetLike.coe_subset_coe, hW, singleton_subset_iff]
    exact K.property.2
  · exact K.val.isFaceOf.isExtreme.subset
  · have := K.property.2.1
    rw [← SetLike.coe_subset_coe, hW, singleton_subset_iff] at this
    exact this

/-- An order anti-isomorphism of face lattices matches the intervals `[W, F]` of `X` and
`[F^◇, W^◇]` of `Z`, exchanging the ranks `k` and `j` with `k + j = 6`. -/
theorem natCard_interval_eq_of_antiEquiv (e : Face X ≃o (Face Z)ᵒᵈ)
    (he : ∀ G, G.rank + (OrderDual.ofDual (e G)).rank = 6) {k j : ℕ} (hkj : k + j = 6)
    (F W : Face X) :
    Nat.card {K : Face X // K.rank = k ∧ W ≤ K ∧ K ≤ F} =
      Nat.card {M : Face Z // M.rank = j ∧
        OrderDual.ofDual (e F) ≤ M ∧ M ≤ OrderDual.ofDual (e W)} := by
  refine Nat.card_congr ((e.toEquiv.trans OrderDual.ofDual).subtypeEquiv fun K ↦ ?_)
  have := he K
  change _ ↔ (OrderDual.ofDual (e K)).rank = j ∧ OrderDual.ofDual (e F) ≤ OrderDual.ofDual (e K) ∧
    OrderDual.ofDual (e K) ≤ OrderDual.ofDual (e W)
  rw [OrderDual.ofDual_le_ofDual, OrderDual.ofDual_le_ofDual, e.le_iff_le, e.le_iff_le]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h3, h2⟩

variable (e : Face X ≃o (Face Z)ᵒᵈ) (he : ∀ G, G.rank + (OrderDual.ofDual (e G)).rank = 6)
include he

/-- **Part (a), the exchange of labels.** Let `e` be an anti-isomorphism of face
lattices with `rk G + rk e G = 6`, `F` a facet of `X`, `W = {w}` a vertex face of `X`, and
`e F = {y}` (so `F` is a facet, by `he`). Then `α^{e W}_y = β^F_w` and `β^{e W}_y = α^F_w`: the
faces of `F` through `w` of
rank `k` correspond to those of `e W` through `y` of rank `6 - k`. -/
theorem degreeExcess_antiEquiv_eq_facetExcess {F W : Face X} {w : E} {y : E'}
    (hW : (W : Set E) = {w})
    (hy : ((OrderDual.ofDual (e F) : Face Z) : Set E') = {y}) :
    degreeExcess ((OrderDual.ofDual (e W) : Face Z) : Set E') y = facetExcess (F : Set E) w ∧
      facetExcess ((OrderDual.ofDual (e W) : Face Z) : Set E') y = degreeExcess (F : Set E) w := by
  have hy1 := Face.rank_eq_one_of_coe_eq_singleton _ hy
  have hF := he F
  constructor
  · rw [degreeExcess, facetExcess,
      natCard_face_mem_eq (OrderDual.ofDual (e W)) (OrderDual.ofDual (e F)) hy 2,
      natCard_face_mem_eq F W hW 4,
      natCard_interval_eq_of_antiEquiv e he (k := 4) (j := 2) (by omega) F W]
  · rw [degreeExcess, facetExcess,
      natCard_face_mem_eq (OrderDual.ofDual (e W)) (OrderDual.ofDual (e F)) hy 4,
      natCard_face_mem_eq F W hW 2,
      natCard_interval_eq_of_antiEquiv e he (k := 2) (j := 4) (by omega) F W]

omit he in
/-- **Part (a)**: for `W = {w}` and `e F = {y}`, `y ∈ e W` iff `w ∈ F`. -/
theorem mem_antiEquiv_iff {F W : Face X} {w : E} {y : E'} (hW : (W : Set E) = {w})
    (hy : ((OrderDual.ofDual (e F) : Face Z) : Set E') = {y}) :
    y ∈ ((OrderDual.ofDual (e W) : Face Z) : Set E') ↔ w ∈ (F : Set E) := by
  have h1 : y ∈ ((OrderDual.ofDual (e W) : Face Z) : Set E') ↔
      OrderDual.ofDual (e F) ≤ OrderDual.ofDual (e W) := by
    rw [← SetLike.coe_subset_coe, hy, singleton_subset_iff]
  have h2 : w ∈ (F : Set E) ↔ W ≤ F := by
    rw [← SetLike.coe_subset_coe, hW, singleton_subset_iff]
  rw [h1, h2, OrderDual.ofDual_le_ofDual, e.le_iff_le]

/-! ### Double counting through the exchange -/

omit e he in
/-- A facet (a face of rank `5`) of a polytope is a polytope of dimension `4`. -/
private theorem facet_aux {Y : Set E} (hY : PolytopeSet Y) (G : Face Y) (hG : G.rank = 5) :
    PolytopeSet (G : Set E) ∧ finrank ℝ (vectorSpan ℝ (G : Set E)) = 4 := by
  refine ⟨G.isFaceOf.polytopeSet hY, ?_⟩
  have hne : (G : Set E).Nonempty := ne_empty_iff_nonempty.1 fun h0 ↦ by
    have := (Face.rank_eq_zero_iff G).2 h0
    omega
  have := Face.rank_eq_finrank_vectorSpan_add_one G hne
  omega

/-- `w ↦ G_w = e {w}` is a bijection from the vertices of `X` onto the facets of `Z`: the faces of
rank `1` of `X` are matched with those of rank `5` of `Z`. -/
private theorem exists_vertexEquiv (hX : PolytopeSet X) :
    ∃ Φ : extremePoints ℝ X ≃ {G : Face Z // G.rank = 5},
      ∀ (w : extremePoints ℝ X) (W : Face X), (W : Set E) = {w.val} →
        OrderDual.ofDual (e W) = (Φ w).val := by
  let W : extremePoints ℝ X → Face X := fun w ↦
    ⟨{w.val}, convex_singleton _, isExtreme_singleton.2 w.property⟩
  have hW1 : ∀ w, (W w).rank = 1 := fun w ↦ Face.rank_eq_one_of_coe_eq_singleton _ rfl
  let f : extremePoints ℝ X → {G : Face Z // G.rank = 5} := fun w ↦
    ⟨OrderDual.ofDual (e (W w)), by have := he (W w); rw [hW1] at this; omega⟩
  have hf : Function.Bijective f := by
    constructor
    · intro w w' h
      have h1 : W w = W w' := e.injective (OrderDual.ofDual.injective (congrArg Subtype.val h))
      have h2 : ({w.val} : Set E) = {w'.val} := congrArg (fun K : Face X ↦ (K : Set E)) h1
      exact Subtype.ext (singleton_injective h2)
    · intro G
      have hK : (e.symm (OrderDual.toDual G.val)).rank = 1 := by
        have := he (e.symm (OrderDual.toDual G.val))
        rw [OrderIso.apply_symm_apply] at this
        have := G.property
        simp only [OrderDual.ofDual_toDual] at *
        omega
      obtain ⟨v, hv, hKv⟩ := (Face.rank_eq_one_iff hX _).1 hK
      refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
      have : W ⟨v, hv⟩ = e.symm (OrderDual.toDual G.val) := SetLike.coe_injective hKv.symm
      change OrderDual.ofDual (e (W ⟨v, hv⟩)) = G.val
      rw [this, OrderIso.apply_symm_apply]
      rfl
  refine ⟨Equiv.ofBijective f hf, fun w W' hW' ↦ ?_⟩
  have : W' = W w := SetLike.coe_injective hW'
  rw [this]
  rfl

/-- `F ↦ y_F` assigns to every facet `F` of `X` the vertex `y_F` of `Z` with `e F = {y_F}`. -/
private theorem exists_facetVertex (hZ : PolytopeSet Z) :
    ∃ y : {F : Face X // F.rank = 5} → E', ∀ F, y F ∈ extremePoints ℝ Z ∧
      ((OrderDual.ofDual (e F.val) : Face Z) : Set E') = {y F} := by
  have : ∀ F : {F : Face X // F.rank = 5}, ∃ y ∈ extremePoints ℝ Z,
      ((OrderDual.ofDual (e F.val) : Face Z) : Set E') = {y} := fun F ↦
    (Face.rank_eq_one_iff hZ _).1 (by have := he F.val; have := F.property; omega)
  choose y hy using this
  exact ⟨y, fun F ↦ ⟨(hy F).1, (hy F).2⟩⟩

omit e he in
open scoped Classical in
/-- `2 u(F) = ∑_w α^F_w`, written as a sum over all vertices `w` of `X` (the incidence identities
lemma
(d), `vert F = vert X ∩ F`). -/
private theorem two_mul_charge_eq_sum (hX : PolytopeSet X) [Fintype (extremePoints ℝ X)]
    (F : Face X) (hF : F.rank = 5) :
    2 * charge (F : Set E) =
      ∑ w : extremePoints ℝ X, if w.val ∈ (F : Set E) then degreeExcess
          (F : Set E) w.val else 0 := by
  classical
  obtain ⟨hFp, h4⟩ := facet_aux hX F hF
  rw [← hFp.sum_degreeExcess h4, ← finsum_eq_sum_of_fintype (fun w : extremePoints ℝ X ↦
      if w.val ∈ (F : Set E) then degreeExcess (F : Set E) w.val else 0),
    finsum_set_coe_eq_finsum_mem (extremePoints ℝ X)
      (f := fun w ↦ if w ∈ (F : Set E) then degreeExcess (F : Set E) w else 0),
    finsum_mem_eq_finite_toFinset_sum _ hX.extremePoints_finite, ← Finset.sum_filter]
  have hF' : extremePoints ℝ (F : Set E) = (F : Set E) ∩ extremePoints ℝ X :=
    F.isFaceOf.isExtreme.extremePoints_eq
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext w
  simp only [Set.Finite.mem_toFinset, Finset.mem_filter, hF', mem_inter_iff]
  tauto

open scoped Classical in
/-- For one vertex `w = W` of `X`, the contributions `α^F_w` of the facets `F ∈ I` through `w` are
bounded by `min (p u(G_w)) (u(G_w) + z(G_w))`, `G_w = e W`: by the exchange they are the
labels `β^{G_w}_{y_F}` at distinct vertices of `G_w`, each in `[0, u(G_w)]`, summing to at most
`u(G_w) + z(G_w)`. -/
private theorem sum_ite_degreeExcess_le (hZ : PolytopeSet Z) (I : Finset {F : Face X // F.rank = 5})
    {y : {F : Face X // F.rank = 5} → E'}
    (hy : ∀ F, y F ∈ extremePoints ℝ Z ∧ ((OrderDual.ofDual (e F.val) : Face Z) : Set E') = {y F})
    {W : Face X} {w : E} (hW : (W : Set E) = {w}) :
    ∑ F ∈ I, (if w ∈ (F.val : Set E) then degreeExcess (F.val : Set E) w else 0) ≤
      min ((I.card : ℤ) * charge ((OrderDual.ofDual (e W) : Face Z) : Set E'))
        (charge ((OrderDual.ofDual (e W) : Face Z) : Set E') +
          flagDefect ((OrderDual.ofDual (e W) : Face Z) : Set E')) := by
  classical
  obtain ⟨hGp, h4⟩ := facet_aux hZ (OrderDual.ofDual (e W)) (by
    have := he W
    have := Face.rank_eq_one_of_coe_eq_singleton W hW
    omega)
  set G : Face Z := OrderDual.ofDual (e W) with hG
  have hu := hGp.charge_nonneg_of_finrank_eq_four h4
  set S := I.filter fun F ↦ w ∈ (F.val : Set E) with hS
  have hinj : Set.InjOn y (S : Set {F : Face X // F.rank = 5}) := fun F _ F' _ h ↦ by
    have h1 : ((OrderDual.ofDual (e F.val) : Face Z) : Set E') =
        ((OrderDual.ofDual (e F'.val) : Face Z) : Set E') := by
      rw [(hy F).2, (hy F').2, h]
    exact Subtype.ext (e.injective (OrderDual.ofDual.injective (SetLike.coe_injective h1)))
  have hsub : S.image y ⊆ hGp.extremePoints_finite.toFinset := by
    intro v hv
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hv
    have hwF := (Finset.mem_filter.1 hF).2
    have hG' : extremePoints ℝ (G : Set E') = (G : Set E') ∩ extremePoints ℝ Z :=
      G.isFaceOf.isExtreme.extremePoints_eq
    rw [Set.Finite.mem_toFinset, hG']
    exact ⟨(mem_antiEquiv_iff e hW (hy F).2).2 hwF, (hy F).1⟩
  have hext : ∀ v ∈ S.image y, v ∈ extremePoints ℝ (G : Set E') := fun v hv ↦
    (hGp.extremePoints_finite.mem_toFinset).1 (hsub hv)
  rw [← Finset.sum_filter,
    Finset.sum_congr rfl fun F _ ↦ ((degreeExcess_antiEquiv_eq_facetExcess e he hW (hy
      F).2).2).symm,
    ← Finset.sum_image (f := fun v ↦ facetExcess (G : Set E') v) hinj]
  refine le_min ?_ ?_
  · calc ∑ v ∈ S.image y, facetExcess (G : Set E') v
        ≤ (S.image y).card • charge (G : Set E') :=
          Finset.sum_le_card_nsmul _ _ _ fun v hv ↦ facetExcess_le_charge hGp h4 (hext v hv)
      _ = ((S.image y).card : ℤ) * charge (G : Set E') := nsmul_eq_mul _ _
      _ ≤ (I.card : ℤ) * charge (G : Set E') := by
          refine mul_le_mul_of_nonneg_right ?_ hu
          exact_mod_cast Finset.card_image_le.trans (Finset.card_filter_le _ _)
  · calc ∑ v ∈ S.image y, facetExcess (G : Set E') v
        ≤ ∑ v ∈ hGp.extremePoints_finite.toFinset, facetExcess (G : Set E') v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun v hv _ ↦
            facetExcess_nonneg hGp h4 ((hGp.extremePoints_finite.mem_toFinset).1 hv)
      _ = charge (G : Set E') + flagDefect (G : Set E') := hGp.sum_facetExcess h4

/-- **Part (b), first inequality, for an anti-isomorphism.** For a set `I` of `p`
facets of `X`, `2 ∑_{F ∈ I} u(F) ≤ ∑_G min (p u(G)) (u(G) + z(G))`, summed over the facets `G` of
`Z`. The labels are exchanged by `degreeExcess_antiEquiv_eq_facetExcess`: the double sum over the
pairs (facet `F ∈ I`, vertex `w ∈ F`) is regrouped by `w`, and `w ↦ G_w` is a bijection onto the
facets of `Z`. -/
theorem two_mul_sum_charge_le_antiEquiv (hX : PolytopeSet X) (hZ : PolytopeSet Z)
    (I : Finset {F : Face X // F.rank = 5}) :
    2 * ∑ F ∈ I, charge (F.val : Set E) ≤
      ∑ᶠ G : {G : Face Z // G.rank = 5},
        min ((I.card : ℤ) * charge (G.val : Set E'))
          (charge (G.val : Set E') + flagDefect (G.val : Set E')) := by
  classical
  have : Fintype (extremePoints ℝ X) := hX.extremePoints_finite.fintype
  have := hZ.finite_face
  obtain ⟨Φ, hΦ⟩ := exists_vertexEquiv e he hX
  obtain ⟨y, hy⟩ := exists_facetVertex e he hZ
  rw [Finset.mul_sum, ← finsum_comp_equiv Φ, finsum_eq_sum_of_fintype]
  calc ∑ F ∈ I, 2 * charge (F.val : Set E)
      = ∑ F ∈ I, ∑ w : extremePoints ℝ X,
          if w.val ∈ (F.val : Set E) then degreeExcess (F.val : Set E) w.val else 0 :=
        Finset.sum_congr rfl fun F _ ↦ two_mul_charge_eq_sum hX F.val F.property
    _ = ∑ w : extremePoints ℝ X, ∑ F ∈ I,
          if w.val ∈ (F.val : Set E) then degreeExcess (F.val : Set E) w.val else 0 :=
              Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun w _ ↦ by
        have hW : ((⟨{w.val}, convex_singleton _,
            isExtreme_singleton.2 w.property⟩ : Face X) : Set E) =
            {w.val} := rfl
        have := sum_ite_degreeExcess_le e he hZ I hy hW
        rwa [hΦ w _ hW] at this

/-- The roles of `X` and `Z` exchanged: `Z ≃o Xᵒᵈ` with ranks adding to `6`. -/
private theorem rank_add_rank_symm (G : Face Z) :
    G.rank + (OrderDual.ofDual ((e.symm.dual : Face Z ≃o (Face X)ᵒᵈ) G)).rank = 6 := by
  have := he (e.symm (OrderDual.toDual G))
  rw [OrderIso.apply_symm_apply] at this
  simp only [OrderDual.ofDual_toDual] at this
  change G.rank + (e.symm (OrderDual.toDual G)).rank = 6
  omega

/-- **Part (b), second inequality.** The same with the roles of `X` and `Z`
exchanged, for a set `J` of facets of `Z` and the sum over the facets of `X`. -/
theorem two_mul_sum_charge_le_antiEquiv_symm (hX : PolytopeSet X) (hZ : PolytopeSet Z)
    (J : Finset {G : Face Z // G.rank = 5}) :
    2 * ∑ G ∈ J, charge (G.val : Set E') ≤
      ∑ᶠ F : {F : Face X // F.rank = 5},
        min ((J.card : ℤ) * charge (F.val : Set E))
          (charge (F.val : Set E) + flagDefect (F.val : Set E)) :=
  two_mul_sum_charge_le_antiEquiv (e.symm.dual : Face Z ≃o (Face X)ᵒᵈ) (rank_add_rank_symm e he)
    hZ hX J

/-- **Part (c)**: `2 u(F) ≤ ∑_G u(G)` for a facet `F` of `X`, over the facets of `Z`
(`b` with `p = 1`, using `z ≥ 0`). -/
theorem two_mul_charge_le_finsum_charge_antiEquiv (hX : PolytopeSet X) (hZ : PolytopeSet Z)
    (F : {F : Face X // F.rank = 5}) :
    2 * charge (F.val : Set E) ≤ ∑ᶠ G : {G : Face Z // G.rank = 5}, charge (G.val : Set E') := by
  have := hZ.finite_face
  have h := two_mul_sum_charge_le_antiEquiv e he hX hZ {F}
  rw [Finset.sum_singleton] at h
  refine h.trans (finsum_le_finsum (Set.toFinite _) (Set.toFinite _) fun G ↦ ?_)
  rw [Finset.card_singleton, Nat.cast_one, one_mul]
  exact min_le_left _ _

/-- **Part (c)**, the polar counterpart: `2 u(G) ≤ ∑_F u(F)`. -/
theorem two_mul_charge_le_finsum_charge_antiEquiv_symm (hX : PolytopeSet X) (hZ : PolytopeSet Z)
    (G : {G : Face Z // G.rank = 5}) :
    2 * charge (G.val : Set E') ≤ ∑ᶠ F : {F : Face X // F.rank = 5}, charge (F.val : Set E) :=
  two_mul_charge_le_finsum_charge_antiEquiv (e.symm.dual : Face Z ≃o (Face X)ᵒᵈ)
    (rank_add_rank_symm e he) hZ hX G

/-- **Part (d)**, the charge gap: `R = S = 0` or `R, S ≥ 2`, for the charge sums
`R` over the facets of `X` and `S` over the facets of `Z`. -/
theorem finsum_charge_gap_antiEquiv (hX : PolytopeSet X) (hZ : PolytopeSet Z) :
    ((∑ᶠ F : {F : Face X // F.rank = 5}, charge (F.val : Set E)) = 0 ∧
        (∑ᶠ G : {G : Face Z // G.rank = 5}, charge (G.val : Set E')) = 0) ∨
      (2 ≤ ∑ᶠ F : {F : Face X // F.rank = 5}, charge (F.val : Set E) ∧
        2 ≤ ∑ᶠ G : {G : Face Z // G.rank = 5}, charge (G.val : Set E')) := by
  have := hX.finite_face
  have := hZ.finite_face
  have hu : ∀ F : {F : Face X // F.rank = 5}, 0 ≤ charge (F.val : Set E) := fun F ↦
    (facet_aux hX F.val F.property).1.charge_nonneg_of_finrank_eq_four
        (facet_aux hX F.val F.property).2
  have hv : ∀ G : {G : Face Z // G.rank = 5}, 0 ≤ charge (G.val : Set E') := fun G ↦
    (facet_aux hZ G.val G.property).1.charge_nonneg_of_finrank_eq_four
        (facet_aux hZ G.val G.property).2
  have hc := two_mul_charge_le_finsum_charge_antiEquiv e he hX hZ
  have hc' := two_mul_charge_le_finsum_charge_antiEquiv_symm e he hX hZ
  set R := ∑ᶠ F : {F : Face X // F.rank = 5}, charge (F.val : Set E) with hR
  set S := ∑ᶠ G : {G : Face Z // G.rank = 5}, charge (G.val : Set E') with hS
  have hR0 : 0 ≤ R := finsum_nonneg hu
  have hS0 : 0 ≤ S := finsum_nonneg hv
  have hR1 : R ≤ 1 → R = 0 ∧ S = 0 := fun h ↦ by
    have hS' : S = 0 := finsum_eq_zero_of_forall_eq_zero fun G ↦ by
      have := hc' G
      have := hv G
      omega
    refine ⟨finsum_eq_zero_of_forall_eq_zero fun F ↦ ?_, hS'⟩
    have := hc F
    have := hu F
    omega
  have hS1 : S ≤ 1 → R = 0 ∧ S = 0 := fun h ↦ by
    have hR' : R = 0 := finsum_eq_zero_of_forall_eq_zero fun F ↦ by
      have := hc F
      have := hu F
      omega
    refine ⟨hR', finsum_eq_zero_of_forall_eq_zero fun G ↦ ?_⟩
    have := hc' G
    have := hv G
    omega
  by_cases h1 : R ≤ 1
  · exact Or.inl (hR1 h1)
  by_cases h2 : S ≤ 1
  · exact Or.inl (hS1 h2)
  exact Or.inr ⟨by omega, by omega⟩

end Abstract

/-! ### The polar of a five-polytope with core point `0` -/

section Polar

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- `polarFaceEquiv` is a rank-reversing anti-isomorphism: `rk G + rk G^◇ = 6` when `dim E = 5`
(`rank_add_rank_polarFaceEquiv`). -/
private theorem rank_add_rank_polarFaceEquiv_six (hP : PolytopeSet P) (h5 : finrank ℝ E = 5)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) (G : Face P) :
    G.rank + (OrderDual.ofDual (polarFaceEquiv hP h0 G)).rank = 6 := by
  have := rank_add_rank_polarFaceEquiv hP h0 G
  omega

/-- **Part (a)**, label exchange: the polar face of a facet `F` is the vertex
`{y}`, and `y ∈ G_w = {w}^◇` iff `w ∈ F`. The bijections `w ↦ G_w` (from the vertices of `P` onto
the facets of `polar P`) and `F ↦ y_F` (from the facets of `P` onto the vertices of `polar P`) are
those of `polarFaceEquiv` between the ranks `1` and `5`, with `rank_add_rank_polarFaceEquiv`. -/
theorem mem_polarFace_singleton_iff (hP : PolytopeSet P)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) {F : Face P} {w : E} {y : Module.Dual ℝ E}
    (_hF : F.rank = 5) (hw : w ∈ extremePoints ℝ P) (hy : polarFace P (F : Set E) = {y}) :
    y ∈ polarFace P {w} ↔ w ∈ (F : Set E) :=
  mem_antiEquiv_iff (polarFaceEquiv hP h0) (W := ⟨{w}, convex_singleton _, isExtreme_singleton.2
    hw⟩)
    rfl hy

/-- **Part (a)**, label exchange: for a facet `F` of `P`, a vertex `w ∈ F` and the
vertex `y` of `polar P` with `F^◇ = {y}`, `α^{G_w}_y = β^F_w` and `β^{G_w}_y = α^F_w`, where
`G_w = {w}^◇`. The faces of `F` through `w` are the faces `K` with `{w} ≤ K ≤ F`
(`natCard_face_mem_eq`); `polarFaceEquiv` maps this interval onto `[F^◇, G_w]` and exchanges the
ranks `k` and `6 - k` (`natCard_interval_eq_of_antiEquiv`, the interval transfer of
`natCard_rank_ge_orderIso_Icc` in the polar direction). -/
theorem degreeExcess_polarFace_eq_facetExcess (hP : PolytopeSet P) (h5 : finrank ℝ E = 5)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) {F : Face P} {w : E} {y : Module.Dual ℝ E}
    (_hF : F.rank = 5) (hw : w ∈ extremePoints ℝ P) (_hwF : w ∈ (F : Set E))
    (hy : polarFace P (F : Set E) = {y}) :
    degreeExcess (polarFace P {w}) y = facetExcess (F : Set E) w ∧
      facetExcess (polarFace P {w}) y = degreeExcess (F : Set E) w :=
  degreeExcess_antiEquiv_eq_facetExcess (polarFaceEquiv hP h0)
    (rank_add_rank_polarFaceEquiv_six hP h5 h0)
    (W := ⟨{w}, convex_singleton _, isExtreme_singleton.2 hw⟩) rfl hy

/-- **Part (b)**, concentration over all facets: for a set `I` of `p` facets of `P`,
`2 ∑_{F ∈ I} u(F) ≤ ∑_G min (p u(G)) (u(G) + z(G))`, over the facets `G` of `polar P`. -/
theorem two_mul_sum_charge_le (hP : PolytopeSet P) (h5 : finrank ℝ E = 5)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) (I : Finset {F : Face P // F.rank = 5}) :
    2 * ∑ F ∈ I, charge (F.val : Set E) ≤
      ∑ᶠ G : {G : Face (polar P) // G.rank = 5},
        min ((I.card : ℤ) * charge (G.val : Set (Module.Dual ℝ E)))
          (charge (G.val : Set (Module.Dual ℝ E)) + flagDefect (G.val : Set (Module.Dual ℝ E))) :=
  two_mul_sum_charge_le_antiEquiv (polarFaceEquiv hP h0)
    (rank_add_rank_polarFaceEquiv_six hP h5 h0) hP (hP.polytopeSet_polar h0) I

/-- **Part (b)**, the polar counterpart: for a set `J` of `p` facets of `polar P`,
`2 ∑_{G ∈ J} u(G) ≤ ∑_F min (p u(F)) (u(F) + z(F))`, over the facets `F` of `P`. Both inequalities
come from the exchange (a); there is no bipolar argument. -/
theorem two_mul_sum_charge_polar_le (hP : PolytopeSet P) (h5 : finrank ℝ E = 5)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) (J : Finset {G : Face (polar P) // G.rank = 5}) :
    2 * ∑ G ∈ J, charge (G.val : Set (Module.Dual ℝ E)) ≤
      ∑ᶠ F : {F : Face P // F.rank = 5},
        min ((J.card : ℤ) * charge (F.val : Set E))
          (charge (F.val : Set E) + flagDefect (F.val : Set E)) :=
  two_mul_sum_charge_le_antiEquiv_symm (polarFaceEquiv hP h0)
    (rank_add_rank_polarFaceEquiv_six hP h5 h0) hP (hP.polytopeSet_polar h0) J

/-- **Part (c)**: `2 u(F) ≤ S` for every facet `F` of `P`, where `S` is the charge
sum over the facets of `polar P` (`p = 1` in (b), using `z ≥ 0`). -/
theorem two_mul_charge_le_finsum_charge_polar (hP : PolytopeSet P) (h5 : finrank ℝ E = 5)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) (F : {F : Face P // F.rank = 5}) :
    2 * charge (F.val : Set E) ≤
      ∑ᶠ G : {G : Face (polar P) // G.rank = 5}, charge (G.val : Set (Module.Dual ℝ E)) :=
  two_mul_charge_le_finsum_charge_antiEquiv (polarFaceEquiv hP h0)
    (rank_add_rank_polarFaceEquiv_six hP h5 h0) hP (hP.polytopeSet_polar h0) F

/-- **Part (c)**, the polar counterpart: `2 u(G) ≤ R` for every facet `G` of
`polar P`, where `R` is the charge sum over the facets of `P`. -/
theorem two_mul_charge_polar_le_finsum_charge (hP : PolytopeSet P) (h5 : finrank ℝ E = 5)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) (G : {G : Face (polar P) // G.rank = 5}) :
    2 * charge (G.val : Set (Module.Dual ℝ E)) ≤
      ∑ᶠ F : {F : Face P // F.rank = 5}, charge (F.val : Set E) :=
  two_mul_charge_le_finsum_charge_antiEquiv_symm (polarFaceEquiv hP h0)
    (rank_add_rank_polarFaceEquiv_six hP h5 h0) hP (hP.polytopeSet_polar h0) G

/-- **Part (d)**, the charge gap: with `R` the charge sum over the facets of `P` and
`S` the charge sum over the facets of `polar P`, either `R = S = 0` or `2 ≤ R` and `2 ≤ S`. -/
theorem finsum_charge_gap (hP : PolytopeSet P) (h5 : finrank ℝ E = 5)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) :
    ((∑ᶠ F : {F : Face P // F.rank = 5}, charge (F.val : Set E)) = 0 ∧
        (∑ᶠ G : {G : Face (polar P) // G.rank = 5}, charge (G.val : Set (Module.Dual ℝ E))) = 0) ∨
      (2 ≤ ∑ᶠ F : {F : Face P // F.rank = 5}, charge (F.val : Set E) ∧
        2 ≤ ∑ᶠ G : {G : Face (polar P) // G.rank = 5}, charge (G.val : Set (Module.Dual ℝ E))) :=
  finsum_charge_gap_antiEquiv (polarFaceEquiv hP h0)
    (rank_add_rank_polarFaceEquiv_six hP h5 h0) hP (hP.polytopeSet_polar h0)

end Polar

end PolytopeSet

end KalaiD5
