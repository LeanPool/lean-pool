/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.PairSums
public import LeanPool.KalaiD5.Geometry.AffineTransport
public import LeanPool.KalaiD5.LocalGeometry.CoreCapacity

/-!
# Central-incidence capacity on antipodal pairs

* `degreeExcess_neg`, `facetExcess_neg`: the labels `α`, `β` are invariant under negation,
  `α^{-X}_{-w} = α^X_w`, with no hypothesis (like `charge_neg`).
* (e) `CentralAt.two_mul_sum_pairLift_charge_le`, `_polar_le`: for a set `I` of `p` antipodal
  facet pairs of `P`, `2 ∑_{π ∈ I} u(π) ≤ ∑_σ min (p u(σ)) (u(σ) + z(σ))`, summed over the antipodal
  facet pairs `σ` of `polar P`, and the same with the roles exchanged. Here `u = pairLift charge`
  and `z = pairLift flagDefect`.
* (f) `CentralAt.two_mul_pairLift_charge_le`, `_polar_le`: `p = 1`; `CentralAt.pairCharge_gap`:
  `r = s = 0` or `r, s ≥ 2`.

Route in Lean. The classical argument fixes a representative `F_π` of each pair and sums over the
vertices
`εy_σ` of `F_π`. Here the representatives are avoided: let `Î` be the set of all `2p` facets
lying in the pairs of `I`. The exchange of labels (`degreeExcess_antiEquiv_eq_facetExcess`)
gives `2 ∑_{F ∈ Î} u(F) ≤ ∑_G min (p u(G)) (u(G) + z(G))` as soon as every vertex `w` lies in at
most `p` facets of `Î` (`two_mul_sum_charge_le_antiEquiv_of_card_le`; the version
`two_mul_sum_charge_le_antiEquiv` has `|Î|` for `p`). A proper face never contains both `w` and
`-w` (`CentralAt.eq_of_mem_of_neg_mem`), so two
facets of `Î` through `w` lie in distinct pairs and `p` is the number of pairs. Both sides are
then halved over the free involution `F ↦ -F` (`CentralAt.finsum_eq_two_mul_finsum_pairLift` and
a variant for the facets in `Î`). The compatibility `G_{-w} = -G_w` is not needed
in this form; the negation invariance of the labels (`degreeExcess_neg`, `facetExcess_neg`) is
proved independently.

All quantities are in `ℤ`; facets and antipodal pairs are different counting units.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

/-! ### Negation invariance of the labels -/

section Neg

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Negation as an affine equivalence. -/
private noncomputable abbrev negAffine (E : Type*) [AddCommGroup E] [Module ℝ E] : E ≃ᵃ[ℝ] E :=
  (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E).toAffineEquiv

private theorem negAffine_image (G : Set E) : negAffine E '' G = -G := by
  ext x
  simp

/-- Negation preserves the number of faces of rank `k` through a point: the faces of `-X` of rank
`k` through `-w` are the negatives of the faces of `X` of rank `k` through `w`. -/
theorem natCard_face_mem_neg (X : Set E) (w : E) (k : ℕ) :
    Nat.card {G : Face (-X) // G.rank = k ∧ -w ∈ (G : Set E)} =
      Nat.card {G : Face X // G.rank = k ∧ w ∈ (G : Set E)} := by
  have key : ∀ H : Set E, negAffine E '' X = H →
      Nat.card {G : Face H // G.rank = k ∧ -w ∈ (G : Set E)} =
        Nat.card {G : Face X // G.rank = k ∧ w ∈ (G : Set E)} := by
    rintro H rfl
    refine (Nat.card_congr ((Face.mapAffineEquiv (P := X) (negAffine E)).toEquiv.subtypeEquiv
      fun F ↦ ?_)).symm
    rw [OrderIso.coe_toEquiv, Face.rank_mapAffineEquiv, Face.coe_mapAffineEquiv]
    simp
  exact key _ (negAffine_image X)

/-- **The degree excess is invariant under negation**: `α^{-X}_{-w} = α^X_w`, with no
hypothesis. -/
theorem degreeExcess_neg (X : Set E) (w : E) : degreeExcess (-X) (-w) = degreeExcess X w := by
  rw [degreeExcess, degreeExcess, natCard_face_mem_neg X w 2]

/-- **The facet excess is invariant under negation**: `β^{-X}_{-w} = β^X_w`, with no
hypothesis. -/
theorem facetExcess_neg (X : Set E) (w : E) : facetExcess (-X) (-w) = facetExcess X w := by
  rw [facetExcess, facetExcess, natCard_face_mem_neg X w 4]

end Neg

/-! ### The exchange with a bound on the number of facets through a vertex -/

namespace PolytopeSet

section Abstract

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  {X : Set E} {Z : Set E'} (e : Face X ≃o (Face Z)ᵒᵈ)
  (he : ∀ G, G.rank + (OrderDual.ofDual (e G)).rank = 6)
include he

omit e he in
/-- A facet (a face of rank `5`) of a polytope is a polytope of dimension `4`. -/
private theorem facet_aux' {Y : Set E} (hY : PolytopeSet Y) (G : Face Y) (hG : G.rank = 5) :
    PolytopeSet (G : Set E) ∧ finrank ℝ (vectorSpan ℝ (G : Set E)) = 4 := by
  refine ⟨G.isFaceOf.polytopeSet hY, ?_⟩
  have hne : (G : Set E).Nonempty := ne_empty_iff_nonempty.1 fun h0 ↦ by
    have := (Face.rank_eq_zero_iff G).2 h0
    omega
  have := Face.rank_eq_finrank_vectorSpan_add_one G hne
  omega

omit e he in
open scoped Classical in
/-- `2 u(F) = ∑_w α^F_w`, written as a sum over all vertices `w` of `X` (the incidence identities
lemma
(d), `vert F = vert X ∩ F`). -/
private theorem two_mul_charge_eq_sum' (hX : PolytopeSet X) [Fintype (extremePoints ℝ X)]
    (F : Face X) (hF : F.rank = 5) :
    2 * charge (F : Set E) =
      ∑ w : extremePoints ℝ X, if w.val ∈ (F : Set E) then degreeExcess
          (F : Set E) w.val else 0 := by
  classical
  obtain ⟨hFp, h4⟩ := facet_aux' hX F hF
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

/-- `w ↦ G_w = e {w}` is a bijection from the vertices of `X` onto the facets of `Z`: the faces
of rank `1` of `X` are matched with those of rank `5` of `Z`. -/
private theorem exists_vertexEquiv' (hX : PolytopeSet X) :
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
private theorem exists_facetVertex' (hZ : PolytopeSet Z) :
    ∃ y : {F : Face X // F.rank = 5} → E', ∀ F, y F ∈ extremePoints ℝ Z ∧
      ((OrderDual.ofDual (e F.val) : Face Z) : Set E') = {y F} := by
  have : ∀ F : {F : Face X // F.rank = 5}, ∃ y ∈ extremePoints ℝ Z,
      ((OrderDual.ofDual (e F.val) : Face Z) : Set E') = {y} := fun F ↦
    (Face.rank_eq_one_iff hZ _).1 (by have := he F.val; have := F.property; omega)
  choose y hy using this
  exact ⟨y, fun F ↦ ⟨(hy F).1, (hy F).2⟩⟩

open scoped Classical in
/-- For one vertex `w = W` of `X`, the contributions `α^F_w` of the facets `F ∈ I` through `w` are
bounded by `min (p u(G_w)) (u(G_w) + z(G_w))`, `G_w = e W`, as soon as at most `p` facets of `I`
pass through `w`: by the exchange they are the labels `β^{G_w}_{y_F}` at distinct vertices of
`G_w`, each in `[0, u(G_w)]`, summing to at most `u(G_w) + z(G_w)`. -/
private theorem sum_ite_degreeExcess_le' (hZ : PolytopeSet Z)
    (I : Finset {F : Face X // F.rank = 5}) {y : {F : Face X // F.rank = 5} → E'}
    (hy : ∀ F, y F ∈ extremePoints ℝ Z ∧ ((OrderDual.ofDual (e F.val) : Face Z) : Set E') = {y F})
    {W : Face X} {w : E} (hW : (W : Set E) = {w}) {p : ℕ}
    (hp : (I.filter fun F ↦ w ∈ (F.val : Set E)).card ≤ p) :
    ∑ F ∈ I, (if w ∈ (F.val : Set E) then degreeExcess (F.val : Set E) w else 0) ≤
      min ((p : ℤ) * charge ((OrderDual.ofDual (e W) : Face Z) : Set E'))
        (charge ((OrderDual.ofDual (e W) : Face Z) : Set E') +
          flagDefect ((OrderDual.ofDual (e W) : Face Z) : Set E')) := by
  classical
  obtain ⟨hGp, h4⟩ := facet_aux' hZ (OrderDual.ofDual (e W)) (by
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
    Finset.sum_congr rfl fun F _ ↦
      ((degreeExcess_antiEquiv_eq_facetExcess e he hW (hy F).2).2).symm,
    ← Finset.sum_image (f := fun v ↦ facetExcess (G : Set E') v) hinj]
  refine le_min ?_ ?_
  · calc ∑ v ∈ S.image y, facetExcess (G : Set E') v
        ≤ (S.image y).card • charge (G : Set E') :=
          Finset.sum_le_card_nsmul _ _ _ fun v hv ↦ facetExcess_le_charge hGp h4 (hext v hv)
      _ = ((S.image y).card : ℤ) * charge (G : Set E') := nsmul_eq_mul _ _
      _ ≤ (p : ℤ) * charge (G : Set E') := by
          refine mul_le_mul_of_nonneg_right ?_ hu
          exact_mod_cast Finset.card_image_le.trans hp
  · calc ∑ v ∈ S.image y, facetExcess (G : Set E') v
        ≤ ∑ v ∈ hGp.extremePoints_finite.toFinset, facetExcess (G : Set E') v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun v hv _ ↦
            facetExcess_nonneg hGp h4 ((hGp.extremePoints_finite.mem_toFinset).1 hv)
      _ = charge (G : Set E') + flagDefect (G : Set E') := hGp.sum_facetExcess h4

open scoped Classical in
/-- **Part (b), with a bound `p` on the facets through a vertex.** For a set `I`
of facets of `X` such that every vertex of `X` lies in at most `p` facets of `I`,
`2 ∑_{F ∈ I} u(F) ≤ ∑_G min (p u(G)) (u(G) + z(G))`, summed over the facets `G` of `Z`.
`two_mul_sum_charge_le_antiEquiv` is the case `p = |I|`. -/
theorem two_mul_sum_charge_le_antiEquiv_of_card_le (hX : PolytopeSet X) (hZ : PolytopeSet Z)
    (I : Finset {F : Face X // F.rank = 5}) {p : ℕ}
    (hp : ∀ w ∈ extremePoints ℝ X, (I.filter fun F ↦ w ∈ (F.val : Set E)).card ≤ p) :
    2 * ∑ F ∈ I, charge (F.val : Set E) ≤
      ∑ᶠ G : {G : Face Z // G.rank = 5},
        min ((p : ℤ) * charge (G.val : Set E'))
          (charge (G.val : Set E') + flagDefect (G.val : Set E')) := by
  classical
  have : Fintype (extremePoints ℝ X) := hX.extremePoints_finite.fintype
  have := hZ.finite_face
  obtain ⟨Φ, hΦ⟩ := exists_vertexEquiv' e he hX
  obtain ⟨y, hy⟩ := exists_facetVertex' e he hZ
  rw [Finset.mul_sum, ← finsum_comp_equiv Φ, finsum_eq_sum_of_fintype]
  calc ∑ F ∈ I, 2 * charge (F.val : Set E)
      = ∑ F ∈ I, ∑ w : extremePoints ℝ X,
          if w.val ∈ (F.val : Set E) then degreeExcess (F.val : Set E) w.val else 0 :=
        Finset.sum_congr rfl fun F _ ↦ two_mul_charge_eq_sum' hX F.val F.property
    _ = ∑ w : extremePoints ℝ X, ∑ F ∈ I,
          if w.val ∈ (F.val : Set E) then degreeExcess (F.val : Set E) w.val else 0 :=
              Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun w _ ↦ by
        have hW : ((⟨{w.val}, convex_singleton _,
            isExtreme_singleton.2 w.property⟩ : Face X) : Set E) =
            {w.val} := rfl
        have := sum_ite_degreeExcess_le' e he hZ I hy hW (hp w.val w.property)
        rwa [hΦ w _ hW] at this

end Abstract

end PolytopeSet

/-! ### Antipodal pairs of facets -/

namespace CentralAt

section Pairs

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  {X : Set E} {Z : Set E'}

/-- The antipode `F ↦ -F` on the facets of a set centred at `0`. -/
private def antipodeFacet (hc : CentralAt 0 X) (G : {G : Face X // G.rank = 5}) :
    {G : Face X // G.rank = 5} :=
  ⟨⟨-(G.val : Set E), hc.isFaceOf_neg G.val.isFaceOf⟩,
    (Face.rank_eq_of_coe_eq_neg (F := G.val) rfl).trans G.property⟩

private theorem antipodeFacet_involutive (hc : CentralAt 0 X) :
    Function.Involutive (antipodeFacet hc) := fun G ↦
  Subtype.ext (SetLike.coe_injective (neg_neg (G.val : Set E)))

/-- A facet of a set `X` with `dim X = 5` is a proper face: it has rank `5`, and `X` has rank
`6`. -/
private theorem facet_ne_self (h5 : finrank ℝ (vectorSpan ℝ X) = 5)
    (G : {G : Face X // G.rank = 5}) : (G.val : Set E) ≠ X := by
  intro h
  have hne : (G.val : Set E).Nonempty := ne_empty_iff_nonempty.1 fun h0 ↦ by
    have := (Face.rank_eq_zero_iff G.val).2 h0
    have := G.property
    omega
  have := Face.rank_eq_finrank_vectorSpan_add_one G.val hne
  have := G.property
  rw [h] at *
  omega

private theorem antipodeFacet_ne_self (hc : CentralAt 0 X) (h5 : finrank ℝ (vectorSpan ℝ X) = 5)
    (G : {G : Face X // G.rank = 5}) : antipodeFacet hc G ≠ G := by
  intro h
  have hne : (G.val : Set E).Nonempty := ne_empty_iff_nonempty.1 fun h0 ↦ by
    have := (Face.rank_eq_zero_iff G.val).2 h0
    have := G.property
    omega
  exact hc.neg_ne_self G.val.isFaceOf hne (facet_ne_self h5 G) (congrArg (fun K ↦
      (K.val : Set E)) h)

private theorem antipodalSetoid_r_iff' (hc : CentralAt 0 X) (G H : {G : Face X // G.rank = 5}) :
    (antipodalSetoid X 5).r G H ↔ H = G ∨ H = antipodeFacet hc G := by
  change (H.val : Set E) = G.val ∨ (H.val : Set E) = -(G.val : Set E) ↔ _
  rw [Subtype.ext_iff, Subtype.ext_iff, SetLike.coe_set_eq,
    ← SetLike.coe_set_eq (q := (antipodeFacet hc G).val)]
  rfl

/-- The antipodal pair `{F, -F}` of a facet `F`. -/
private def pairOf (X : Set E) (F : {F : Face X // F.rank = 5}) : AntipodalPairs X 5 :=
  Quotient.mk (antipodalSetoid X 5) F

open scoped Classical in
/-- The sum of `u` over the facets lying in the antipodal pairs of `I` is twice the sum of `u`
over `I`. -/
private theorem sum_facets_in_eq_two_mul (hX : PolytopeSet X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ (vectorSpan ℝ X) = 5) [Fintype {F : Face X // F.rank = 5}]
    (I : Finset (AntipodalPairs X 5)) :
    ∑ F ∈ Finset.univ.filter (fun F : {F : Face X // F.rank = 5} ↦ pairOf X F ∈ I),
        charge (F.val : Set E) = 2 * ∑ π ∈ I, pairLift charge charge_neg π := by
  have := hX.finite_face
  have hg : (fun F : {F : Face X // F.rank = 5} ↦
      if pairOf X F ∈ I then charge (F.val : Set E) else 0) ∘ antipodeFacet hc =
      fun F ↦ if pairOf X F ∈ I then charge (F.val : Set E) else 0 := by
    funext F
    have hq : pairOf X (antipodeFacet hc F) = pairOf X F :=
      (Quotient.sound ((antipodalSetoid_r_iff' hc F _).2 (Or.inr rfl))).symm
    simp only [Function.comp_apply, hq]
    exact if_congr Iff.rfl (charge_neg _) rfl
  have h := finsum_eq_two_mul_finsum_quotient_of_involutive (antipodeFacet_involutive hc)
    (antipodeFacet_ne_self hc h5) (antipodalSetoid_r_iff' hc) hg
  have hlift : ∀ π : AntipodalPairs X 5,
      Quotient.lift (fun F : {F : Face X // F.rank = 5} ↦
        if pairOf X F ∈ I then charge (F.val : Set E) else 0)
          (eq_of_rel_of_comp_eq (antipodalSetoid_r_iff' hc) hg) π =
        if π ∈ I then pairLift charge charge_neg π else 0 := fun π ↦
    Quotient.inductionOn π fun _ ↦ rfl
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have := Fintype.ofFinite (AntipodalPairs X 5)
  have h' : ∑ᶠ π : AntipodalPairs X 5, (if π ∈ I then pairLift charge charge_neg π else 0) =
      ∑ π ∈ I, pairLift charge charge_neg π := by
    rw [finsum_eq_sum_of_fintype, Finset.sum_ite_mem, Finset.univ_inter]
  have h2 := h.trans (congrArg (2 * ·) ((finsum_congr hlift).trans h'))
  rw [finsum_eq_sum_of_fintype] at h2
  rw [← h2, Finset.sum_filter]

open scoped Classical in
/-- Two facets of the same antipodal pair through a vertex `w` coincide: a facet never contains
both `w` and `-w`. So at most `|I|` facets in the pairs of `I` pass through `w`. -/
private theorem card_filter_mem_le (hc : CentralAt 0 X) (h5 : finrank ℝ (vectorSpan ℝ X) = 5)
    [Fintype {F : Face X // F.rank = 5}] (I : Finset (AntipodalPairs X 5)) (w : E) :
    ((Finset.univ.filter (fun F : {F : Face X // F.rank = 5} ↦ pairOf X F ∈ I)).filter
      fun F ↦ w ∈ (F.val : Set E)).card ≤ I.card := by
  refine Finset.card_le_card_of_injOn (pairOf X) (fun F hF ↦ ?_) (fun F hF F' hF' h ↦ ?_)
  · exact (Finset.mem_filter.1 (Finset.mem_filter.1 hF).1).2
  · have hw : w ∈ (F.val : Set E) := (Finset.mem_filter.1 hF).2
    have hw' : w ∈ (F'.val : Set E) := (Finset.mem_filter.1 hF').2
    rcases (Quotient.exact h : (antipodalSetoid X 5).r F F') with h1 | h1
    · exact Subtype.ext (SetLike.coe_injective h1).symm
    · refine absurd ?_ (facet_ne_self h5 F)
      refine hc.eq_of_mem_of_neg_mem F.val.isFaceOf hw ?_
      rw [h1] at hw'
      simpa using hw'

open scoped Classical in
/-- **Part (e), for an anti-isomorphism of centred polytopes.** For a set `I` of
`p` antipodal facet pairs of `X`, `2 ∑_{π ∈ I} u(π) ≤ ∑_σ min (p u(σ)) (u(σ) + z(σ))`, summed over
the antipodal facet pairs `σ` of `Z`. -/
theorem two_mul_sum_pairLift_charge_le_antiEquiv (hX : PolytopeSet X) (hZ : PolytopeSet Z)
    (hcX : CentralAt 0 X) (hcZ : CentralAt 0 Z) (h5X : finrank ℝ (vectorSpan ℝ X) = 5)
    (h5Z : finrank ℝ (vectorSpan ℝ Z) = 5) (e : Face X ≃o (Face Z)ᵒᵈ)
    (he : ∀ G, G.rank + (OrderDual.ofDual (e G)).rank = 6) (I : Finset (AntipodalPairs X 5)) :
    2 * ∑ π ∈ I, pairLift charge charge_neg π ≤
      ∑ᶠ σ : AntipodalPairs Z 5,
        min ((I.card : ℤ) * pairLift charge charge_neg σ)
          (pairLift charge charge_neg σ + pairLift flagDefect flagDefect_neg σ) := by
  have := hX.finite_face
  have := hZ.finite_face
  have := Fintype.ofFinite {F : Face X // F.rank = 5}
  have hA := PolytopeSet.two_mul_sum_charge_le_antiEquiv_of_card_le e he hX hZ
    (Finset.univ.filter (fun F : {F : Face X // F.rank = 5} ↦ pairOf X F ∈ I))
    (fun w _ ↦ card_filter_mem_le hcX h5X I w)
  rw [sum_facets_in_eq_two_mul hX hcX h5X I] at hA
  have hM : ∀ Y : Set E', min ((I.card : ℤ) * charge (-Y)) (charge (-Y) + flagDefect (-Y)) =
      min ((I.card : ℤ) * charge Y) (charge Y + flagDefect Y) := fun Y ↦ by
    rw [charge_neg, flagDefect_neg]
  have hZ2 := finsum_eq_two_mul_finsum_pairLift hZ hcZ (k := 5) (by norm_num) h5Z.ge
    (fun Y ↦ min ((I.card : ℤ) * charge Y) (charge Y + flagDefect Y)) hM
  have hlift : ∀ σ : AntipodalPairs Z 5,
      pairLift (fun Y ↦ min ((I.card : ℤ) * charge Y) (charge Y + flagDefect Y)) hM σ =
        min ((I.card : ℤ) * pairLift charge charge_neg σ)
          (pairLift charge charge_neg σ + pairLift flagDefect flagDefect_neg σ) := fun σ ↦
    Quotient.inductionOn σ fun _ ↦ rfl
  rw [hZ2, finsum_congr hlift] at hA
  linarith

/-- The roles of `X` and `Z` exchanged: `Z ≃o Xᵒᵈ` with ranks adding to `6`. -/
private theorem rank_add_rank_symm (e : Face X ≃o (Face Z)ᵒᵈ)
    (he : ∀ G, G.rank + (OrderDual.ofDual (e G)).rank = 6) (G : Face Z) :
    G.rank + (OrderDual.ofDual ((e.symm.dual : Face Z ≃o (Face X)ᵒᵈ) G)).rank = 6 := by
  have := he (e.symm (OrderDual.toDual G))
  rw [OrderIso.apply_symm_apply] at this
  simp only [OrderDual.ofDual_toDual] at this
  change G.rank + (e.symm (OrderDual.toDual G)).rank = 6
  omega

end Pairs

/-! ### The polar of a centred five-polytope -/

section Polar

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {P : Set E}

omit [FiniteDimensional ℝ E] in
/-- A centred full-dimensional five-polytope and its polar both have dimension `5`, the polar is a
polytope centred at `0`, and `0` is a core point of `P`. -/
private theorem setup (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) :
    (∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) ∧ finrank ℝ (vectorSpan ℝ P) = 5 ∧
      PolytopeSet (polar P) ∧ CentralAt 0 (polar P) ∧
      finrank ℝ (vectorSpan ℝ (polar P)) = 5 := by
  have h0 := hc.core_zero hP hfull
  refine ⟨h0, ?_, hP.polytopeSet_polar h0, centralAt_polar hc, ?_⟩
  · rw [vectorSpan_eq_top_of_core h0, finrank_top, h5]
  · rw [vectorSpan_eq_top_of_core hP.core_polar, finrank_top, Subspace.dual_finrank_eq, h5]

private theorem rank_add_rank_polarFaceEquiv_six' (hP : PolytopeSet P) (h5 : finrank ℝ E = 5)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) (G : Face P) :
    G.rank + (OrderDual.ofDual (polarFaceEquiv hP h0 G)).rank = 6 := by
  have := rank_add_rank_polarFaceEquiv hP h0 G
  omega

/-- **Part (e), concentration on antipodal representatives**: for a set `I` of `p`
antipodal facet pairs of `P`, `2 ∑_{π ∈ I} u(π) ≤ ∑_σ min (p u(σ)) (u(σ) + z(σ))`, summed over the
antipodal facet pairs `σ` of `polar P`; here `u = pairLift charge` and `z = pairLift flagDefect`. -/
theorem two_mul_sum_pairLift_charge_le (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (I : Finset (AntipodalPairs P 5)) :
    2 * ∑ π ∈ I, pairLift charge charge_neg π ≤
      ∑ᶠ σ : AntipodalPairs (polar P) 5,
        min ((I.card : ℤ) * pairLift charge charge_neg σ)
          (pairLift charge charge_neg σ + pairLift flagDefect flagDefect_neg σ) := by
  obtain ⟨h0, hP5, hQ, hcQ, hQ5⟩ := setup hP hfull hc h5
  exact two_mul_sum_pairLift_charge_le_antiEquiv hP hQ hc hcQ hP5 hQ5 (polarFaceEquiv hP h0)
    (rank_add_rank_polarFaceEquiv_six' hP h5 h0) I

/-- **Part (e), the polar counterpart**: for a set `J` of `p` antipodal facet pairs
of `polar P`, `2 ∑_{σ ∈ J} u(σ) ≤ ∑_π min (p u(π)) (u(π) + z(π))`, summed over the antipodal facet
pairs `π` of `P`. -/
theorem two_mul_sum_pairLift_charge_polar_le (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (J : Finset (AntipodalPairs (polar P) 5)) :
    2 * ∑ σ ∈ J, pairLift charge charge_neg σ ≤
      ∑ᶠ π : AntipodalPairs P 5,
        min ((J.card : ℤ) * pairLift charge charge_neg π)
          (pairLift charge charge_neg π + pairLift flagDefect flagDefect_neg π) := by
  obtain ⟨h0, hP5, hQ, hcQ, hQ5⟩ := setup hP hfull hc h5
  exact two_mul_sum_pairLift_charge_le_antiEquiv hQ hP hcQ hc hQ5 hP5
    (polarFaceEquiv hP h0).symm.dual
    (rank_add_rank_symm _ (rank_add_rank_polarFaceEquiv_six' hP h5 h0)) J

omit [FiniteDimensional ℝ E] in
/-- The charge of an antipodal facet pair is nonnegative. -/
private theorem pairLift_charge_nonneg {X : Set E} (hX : PolytopeSet X)
    (π : AntipodalPairs X 5) : 0 ≤ pairLift charge charge_neg π :=
  Quotient.inductionOn π fun F ↦
    (PolytopeSet.facet_aux' hX F.val F.property).1.charge_nonneg_of_finrank_eq_four
      (PolytopeSet.facet_aux' hX F.val F.property).2

/-- **Part (f)**: `2 u(π) ≤ s` for every antipodal facet pair `π` of `P`, where `s`
is the charge sum over the antipodal facet pairs of `polar P` (`p = 1` in (e)). -/
theorem two_mul_pairLift_charge_le (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (π : AntipodalPairs P 5) :
    2 * pairLift charge charge_neg π ≤
      ∑ᶠ σ : AntipodalPairs (polar P) 5, pairLift charge charge_neg σ := by
  obtain ⟨-, -, hQ, -, -⟩ := setup hP hfull hc h5
  have := hQ.finite_face
  have : Finite (AntipodalPairs (polar P) 5) := Quotient.finite _
  have h := two_mul_sum_pairLift_charge_le hP hfull hc h5 {π}
  rw [Finset.sum_singleton] at h
  refine h.trans (finsum_le_finsum (Set.toFinite _) (Set.toFinite _) fun σ ↦ ?_)
  rw [Finset.card_singleton, Nat.cast_one, one_mul]
  exact min_le_left _ _

/-- **Part (f)**, the polar counterpart: `2 u(σ) ≤ r` for every antipodal facet pair
`σ` of `polar P`, where `r` is the charge sum over the antipodal facet pairs of `P`. -/
theorem two_mul_pairLift_charge_polar_le (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) (σ : AntipodalPairs (polar P) 5) :
    2 * pairLift charge charge_neg σ ≤
      ∑ᶠ π : AntipodalPairs P 5, pairLift charge charge_neg π := by
  have := hP.finite_face
  have : Finite (AntipodalPairs P 5) := Quotient.finite _
  have h := two_mul_sum_pairLift_charge_polar_le hP hfull hc h5 {σ}
  rw [Finset.sum_singleton] at h
  refine h.trans (finsum_le_finsum (Set.toFinite _) (Set.toFinite _) fun π ↦ ?_)
  rw [Finset.card_singleton, Nat.cast_one, one_mul]
  exact min_le_left _ _

/-- The charge gap from the two capacity inequalities (no geometry). -/
private theorem gap_aux {α β : Type*} (u : α → ℤ) (v : β → ℤ) (hu : ∀ a, 0 ≤ u a)
    (hv : ∀ b, 0 ≤ v b) (h1 : ∀ a, 2 * u a ≤ ∑ᶠ b, v b) (h2 : ∀ b, 2 * v b ≤ ∑ᶠ a, u a) :
    ((∑ᶠ a, u a) = 0 ∧ (∑ᶠ b, v b) = 0) ∨ (2 ≤ ∑ᶠ a, u a ∧ 2 ≤ ∑ᶠ b, v b) := by
  set R := ∑ᶠ a, u a with hR
  set S := ∑ᶠ b, v b with hS
  have hR0 : 0 ≤ R := finsum_nonneg hu
  have hS0 : 0 ≤ S := finsum_nonneg hv
  have hRS : R ≤ 1 → R = 0 ∧ S = 0 := fun h ↦ by
    have hS' : S = 0 := finsum_eq_zero_of_forall_eq_zero fun b ↦ by
      have := h2 b
      have := hv b
      omega
    refine ⟨finsum_eq_zero_of_forall_eq_zero fun a ↦ ?_, hS'⟩
    have := h1 a
    have := hu a
    omega
  have hSR : S ≤ 1 → R = 0 ∧ S = 0 := fun h ↦ by
    have hR' : R = 0 := finsum_eq_zero_of_forall_eq_zero fun a ↦ by
      have := h1 a
      have := hu a
      omega
    refine ⟨hR', finsum_eq_zero_of_forall_eq_zero fun b ↦ ?_⟩
    have := h2 b
    have := hv b
    omega
  by_cases h1' : R ≤ 1
  · exact Or.inl (hRS h1')
  by_cases h2' : S ≤ 1
  · exact Or.inl (hSR h2')
  exact Or.inr ⟨by omega, by omega⟩

/-- **Part (f), the charge gap on antipodal pairs**: with `r` the charge sum over the
antipodal facet pairs of `P` and `s` that over the antipodal facet pairs of `polar P`, either
`r = s = 0` or `2 ≤ r` and `2 ≤ s`. -/
theorem pairCharge_gap (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ E = 5) :
    ((∑ᶠ π : AntipodalPairs P 5, pairLift charge charge_neg π) = 0 ∧
        (∑ᶠ σ : AntipodalPairs (polar P) 5, pairLift charge charge_neg σ) = 0) ∨
      (2 ≤ ∑ᶠ π : AntipodalPairs P 5, pairLift charge charge_neg π ∧
        2 ≤ ∑ᶠ σ : AntipodalPairs (polar P) 5, pairLift charge charge_neg σ) := by
  obtain ⟨-, -, hQ, -, -⟩ := setup hP hfull hc h5
  exact gap_aux _ _ (pairLift_charge_nonneg hP) (pairLift_charge_nonneg hQ)
    (two_mul_pairLift_charge_le hP hfull hc h5) (two_mul_pairLift_charge_polar_le hP hfull hc h5)

end Polar

end CentralAt

end KalaiD5
