/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.LocalGeometry.ProductTypeFaces
public import LeanPool.KalaiD5.Recognition.FullProducts

/-!
# Strict pairs of a product of two simplices, and the type-D edge floor

* (a) `PolytopeSet.le_natCard_isStrictlyAntipodal_of_combEquiv_simplexModel_prod`: a polytope of
  type `Δ_p × Δ_q` has at least `(p + 1) p (q + 1) q` ordered strictly antipodal pairs. After
  moving to a core point `0` (`PolytopeSet.exists_injective_core_preimage`), the vertices
  `ω (i, j)` and `ω (i', j')` with `i ≠ i'` and `j ≠ j'` lie together in every facet, so they are
  strictly antipodal (`isStrictlyAntipodal_of_forall_mem_or_mem`).
* (b) `CentralAt.seventy_two_le_fv_two_of_typeD`: if a full facet `F` of a centred full-dimensional
  five-polytope `Q` has type `D = Δ₂ × Δ₂`, then `f₁(Q) ≥ 72`. By
  `CentralAt.natCard_edges_of_isFullFacet`, `f₁(Q) = 2 f₁(F) + a`, with `f₁(F) = 18` from the
  signature of type `D` and `a ≥ 36` from (a) at `p = q = 2`.
-/

@[expose] public section

open Module Set

namespace KalaiD5

section Pairs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The pairs `(i, i')` of distinct indices of `Fin (n + 1)` number `(n + 1) n`. -/
private theorem natCard_offDiag (n : ℕ) :
    Nat.card {x : Fin (n + 1) × Fin (n + 1) // x.1 ≠ x.2} = (n + 1) * n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (Finset.univ.filter fun x : Fin (n + 1) × Fin (n + 1) ↦ x.1 ≠ x.2) =
      (Finset.univ : Finset (Fin (n + 1))).offDiag := by
    ext x
    simp
  rw [this, Finset.offDiag_card]
  have h : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := by ring
  simp [h]

/-- Both members of a strictly antipodal pair are vertices. -/
private theorem isStrictlyAntipodal_mem_extremePoints {F : Set E} (hF : Convex ℝ F) {a b : E}
    (h : IsStrictlyAntipodal F a b) :
    a ∈ extremePoints ℝ F ∧ b ∈ extremePoints ℝ F := by
  obtain ⟨-, ℓ, ha, hb⟩ := h
  have hfa := isFaceOf_argmax hF ℓ
  have hfb := isFaceOf_argmax hF (-ℓ)
  have hb' : {x ∈ F | ∀ y ∈ F, (-ℓ) y ≤ (-ℓ) x} = {b} := by
    rw [← hb]
    ext x
    simp
  rw [ha] at hfa
  rw [hb'] at hfb
  exact ⟨isExtreme_singleton.1 hfa.isExtreme, isExtreme_singleton.1 hfb.isExtreme⟩

namespace PolytopeSet

/-- A polytope combinatorially equivalent to a product of simplices is nonempty: its top face
corresponds to the top face of the nonempty model, which has positive rank. -/
private theorem nonempty_of_combEquiv_simplexModel_prod {X : Set E} (hX : PolytopeSet X)
    {p q : ℕ} (hT : CombEquiv X (simplexModel p ×ˢ simplexModel q)) : X.Nonempty := by
  have hY : PolytopeSet (simplexModel p ×ˢ simplexModel q) :=
    (polytopeSet_simplexModel p).prod (polytopeSet_simplexModel q)
  obtain ⟨Ψ⟩ := hT
  let tY : Face (simplexModel p ×ˢ simplexModel q) := ⟨_, IsFaceOf.self hY.convex⟩
  have hYne : (simplexModel p ×ˢ simplexModel q).Nonempty :=
    ⟨(Pi.single 0 1, Pi.single 0 1),
      subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩⟩
  have hrY : tY.rank ≠ 0 := fun h ↦ hYne.ne_empty ((Face.rank_eq_zero_iff tY).1 h)
  have hr : (Ψ.symm tY).rank ≠ 0 := by rwa [Face.rank_orderIso_apply hY hX Ψ.symm]
  rw [Ne, Face.rank_eq_zero_iff] at hr
  exact (ne_empty_iff_nonempty.1 hr).mono (Ψ.symm tY).isFaceOf.isExtreme.subset

/-- The core case of `le_natCard_isStrictlyAntipodal_of_combEquiv_simplexModel_prod`: `F` has the
core point `0`. -/
private theorem le_natCard_isStrictlyAntipodal_of_core [FiniteDimensional ℝ E] {F : Set E}
    (hF : PolytopeSet F) (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {p q : ℕ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) (hT : CombEquiv F (simplexModel p ×ˢ simplexModel q)) :
    (p + 1) * p * ((q + 1) * q) ≤ Nat.card {pr : E × E // IsStrictlyAntipodal F pr.1 pr.2} := by
  classical
  obtain ⟨hdim, ρ, ω, hρω⟩ := hF.exists_facetEquiv_of_combEquiv_simplexModel_prod hp hq hT
  have hE : finrank ℝ E = p + q := by
    rw [← hdim, vectorSpan_eq_top_of_core h0, finrank_top]
  let e : Fin (p + 1) ⊕ Fin (q + 1) ≃ {G : Face F // G.rank = finrank ℝ E} :=
    ρ.trans (Equiv.subtypeEquivRight fun G ↦ by rw [hE])
  have hρω' : ∀ i j k, (ω (i, j) : E) ∉ ((e k : Face F) : Set E) ↔
      k = Sum.inl i ∨ k = Sum.inr j := hρω
  have hV : Finite (extremePoints ℝ F) := hF.extremePoints_finite.to_subtype
  have hfin : Finite {pr : E × E // IsStrictlyAntipodal F pr.1 pr.2} := by
    refine Finite.of_injective (fun pr : {pr : E × E // IsStrictlyAntipodal F pr.1 pr.2} ↦
      ((⟨pr.val.1, (isStrictlyAntipodal_mem_extremePoints hF.convex pr.property).1⟩ : extremePoints
          ℝ F),
        (⟨pr.val.2, (isStrictlyAntipodal_mem_extremePoints hF.convex pr.property).2⟩ :
          extremePoints ℝ F))) fun a b h ↦ ?_
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  -- the vertices `ω (i, j)` and `ω (i', j')` with `i ≠ i'` and `j ≠ j'` are strictly antipodal
  have hsa : ∀ (i i' : Fin (p + 1)) (j j' : Fin (q + 1)), i ≠ i' → j ≠ j' →
      IsStrictlyAntipodal F (ω (i, j)) (ω (i', j')) := by
    intro i i' j j' hi hj
    refine isStrictlyAntipodal_of_forall_mem_or_mem e hF h0 (ω (i, j)).property
        (ω (i', j')).property
      (fun h ↦ ?_) fun k ↦ ?_
    · have := ω.injective (Subtype.ext h)
      simp only [Prod.mk.injEq] at this
      exact hi this.1
    · by_contra hk
      rw [not_or] at hk
      rcases (hρω' i j k).1 hk.1 with rfl | rfl <;> rcases (hρω' i' j' _).1 hk.2 with h | h <;>
        simp_all
  let f : {x : Fin (p + 1) × Fin (p + 1) // x.1 ≠ x.2} ×
      {y : Fin (q + 1) × Fin (q + 1) // y.1 ≠ y.2} →
      {pr : E × E // IsStrictlyAntipodal F pr.1 pr.2} := fun x ↦
    ⟨(ω (x.1.val.1, x.2.val.1), ω (x.1.val.2, x.2.val.2)), hsa _ _ _ _ x.1.property x.2.property⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨⟨a, a'⟩, ha⟩, ⟨⟨b, b'⟩, hb⟩⟩ ⟨⟨⟨c, c'⟩, hc⟩, ⟨⟨d, d'⟩, hd⟩⟩ h
    have h' := congrArg Subtype.val h
    simp only [f, Prod.mk.injEq] at h'
    have h1 := ω.injective (Subtype.ext h'.1)
    have h2 := ω.injective (Subtype.ext h'.2)
    simp only [Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    rfl
  have := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_prod, natCard_offDiag, natCard_offDiag] at this

end PolytopeSet

/-- A polytope of type `Δ_p × Δ_q` with `p, q ≥ 1` has at least
`(p + 1) p (q + 1) q` ordered strictly antipodal pairs: the vertices `ω (i, j)` and `ω (i', j')`
with `i ≠ i'` and `j ≠ j'` are strictly antipodal. -/
theorem PolytopeSet.le_natCard_isStrictlyAntipodal_of_combEquiv_simplexModel_prod
    {X : Set E} (hX : PolytopeSet X) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hT : CombEquiv X (simplexModel p ×ˢ simplexModel q)) :
    (p + 1) * p * ((q + 1) * q) ≤ Nat.card {pr : E × E // IsStrictlyAntipodal X pr.1 pr.2} := by
  have hne := hX.nonempty_of_combEquiv_simplexModel_prod hT
  obtain ⟨T, hTinj, himg, hF', h0⟩ := hX.exists_injective_core_preimage hne
  have hF'T : CombEquiv (T ⁻¹' X) (simplexModel p ×ˢ simplexModel q) := by
    refine (?_ : CombEquiv (T ⁻¹' X) X).trans hT
    simpa [himg] using combEquiv_image_of_injective T hTinj (T ⁻¹' X)
  have := hX.finiteDimensional_vectorSpan
  have h := le_natCard_isStrictlyAntipodal_of_core hF' h0 hp hq hF'T
  rwa [← natCard_isStrictlyAntipodal_image T hTinj, himg] at h

end Pairs

/-- If a full facet `F` of a centred full-dimensional polytope
`Q` has type `D = Δ₂ × Δ₂`, then `f₁(Q) ≥ 72`. By the full-facet difference identity,
`f₁(Q) = 2 f₁(F) + a`, where `a` counts the ordered strictly antipodal pairs of `F`; type `D` has
`f₁(F) = 18`, and part (a) gives `a ≥ 36`. -/
theorem CentralAt.seventy_two_le_fv_two_of_typeD {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Q : Set E} (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) {F : Face Q} (hF : IsFullFacet F)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) : 72 ≤ fv Q 2 := by
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hQ
  have hFne := hFpoly.nonempty_of_combEquiv_simplexModel_prod hD
  obtain ⟨h4, -⟩ := hFpoly.exists_facetEquiv_of_combEquiv_simplexModel_prod (by norm_num)
    (by norm_num) hD
  have hrank := Face.rank_eq_finrank_vectorSpan_add_one F hFne
  have hF1 := hF.1
  have hE : finrank ℝ E = 5 := by omega
  obtain ⟨hf0, -, hu, -⟩ := CombEquiv.signature_typeD hFpoly (by omega) hD
  rw [charge, hf0] at hu
  have hedges := hc.natCard_edges_of_isFullFacet hQ hfull hF (by omega)
  have hpairs := hFpoly.le_natCard_isStrictlyAntipodal_of_combEquiv_simplexModel_prod
    (by norm_num) (by norm_num) hD
  change (72 : ℤ) ≤ (Nat.card {K : Face Q // K.rank = 2} : ℤ)
  omega

end KalaiD5
