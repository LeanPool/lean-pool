/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.LocalGeometry.FullFacetBounds
public import LeanPool.KalaiD5.Recognition.StackedPrism.Counts
public import LeanPool.KalaiD5.Recognition.StackedPrism.Polar

/-!
# Facet floors after stacking and full stacked prisms in both polarities

In every statement `F` is a facet of a centred full-dimensional polytope `Q` (a face of rank
`finrank ℝ E`), and "`F` is a realization of `F_h`" is `hh : h ≤ 2` with
`hT : ∃ Y G w, IsStacking F Y G w ∧ CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel
1))`;
"`F` has type `F_h°`" is `hT` for a polytope `X` with core point `0`, and `CombEquiv F (polar X)`.
No statement takes `finrank ℝ E = 5`: it is derived.

* (A) `CentralAt.le_fv_five_of_stackedPrism` and
  `CentralAt.le_fv_five_of_combEquiv_polar_stackedPrism`: the facet floors `18 + 2 [h = 2]` and
  `18 - 2 h`. A family of facets of `F` that pairwise meet is a family of ridges of `Q`
  (`Face.ofFace`), so `CentralAt.two_mul_card_add_one_le_natCard_facets` gives `f₄(Q) ≥ 2 (r + 1)`;
  `F` need not be full. The facets are the `8` facets `R_t, S_t` (`9` with `T` at `h = 2`) from
  `IsStacking.exists_stackedPrism_labels`, resp. the `8 - h` facets `F_u`, `u ≠ w`, with
  `Ψ F_u = {u}^◇` for an order isomorphism `Ψ : Face F ≃o Face X°`
  (`PolytopeSet.exists_polar_stackedPrism_labels`); two of them meet in the vertex of `F`
  corresponding under `Ψ` to a vertex of `X°` lying in both `{u}^◇`. The pairwise incidences are
  finite checks on `stackedPrismInc`, done by `decide`.
* (B) `CentralAt.le_fv_two_of_isFullFacet_stackedPrism`,
  `CentralAt.le_two_mul_faceCount_of_isFullFacet_stackedPrism` and the two polar analogues
  `..._polar_stackedPrism`: `f₁(Q) = 2 f₁(F) + a` (`CentralAt.natCard_edges_of_isFullFacet`) and
  `2 s(Q) ≥ 4 s(F) + 14 a(F) + 7 f₄(Q) - 20` (`CentralAt.full_face_stress_bound`), with the strict
  pair bound `2 (14 - h) ≤ a` (`le_natCard_isStrictlyAntipodal_of_stackedPrism`), resp. `28 ≤ a`,
  and
  the counts of the stacked prism, transported along `CombEquiv`. All arithmetic is in `ℤ`.
-/

@[expose] public section

open Module Set

namespace KalaiD5

/-! ### Finite checks on the incidence table -/

/-- The facets `R_t, S_t` of `F_h`, and `T` at `h = 2`: these pairwise meet. -/
private def meetingFacets (h : ℕ) : Finset (Option (Bool × Fin 4)) :=
  Finset.univ.filter fun k ↦ k ≠ none ∨ h = 2

private theorem card_meetingFacets {h : ℕ} (hh : h ≤ 2) :
    (meetingFacets h).card = 8 + (if h = 2 then 1 else 0) := by
  interval_cases h <;> decide

private theorem exists_inc_of_mem_meetingFacets {h : ℕ} (hh : h ≤ 2) :
    ∀ k ∈ meetingFacets h, ∀ k' ∈ meetingFacets h,
      ∃ u, stackedPrismInc (3 - h) u k ∧ stackedPrismInc (3 - h) u k' := by
  interval_cases h <;> decide

/-- The vertices of `F_h` other than the stacked vertex `w` number `8 - h`. -/
private def nonStackedVertices (h : ℕ) : Finset (Option (Fin 4 ⊕ Fin (3 - h + 1))) :=
  Finset.univ.filter fun u ↦ u ≠ none

private theorem card_nonStackedVertices_add {h : ℕ} (hh : h ≤ 2) :
    (nonStackedVertices h).card + h = 8 := by
  interval_cases h <;> decide

private theorem exists_inc_of_mem_nonStackedVertices {h : ℕ} (hh : h ≤ 2) :
    ∀ u ∈ nonStackedVertices h, ∀ u' ∈ nonStackedVertices h,
      ∃ k, stackedPrismInc (3 - h) u k ∧ stackedPrismInc (3 - h) u' k := by
  interval_cases h <;> decide

section Floor

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Q : Set E}

/-- `f₄(Q) ≥ 2 (r + 1)` if a facet `F` of `Q` has `r` distinct facets that pairwise meet,
indexed injectively by `S`. -/
private theorem two_mul_card_add_one_le_fv_five_of_meet [FiniteDimensional ℝ E]
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) {F : Face Q}
    (hF : F.rank = finrank ℝ E) (h5 : finrank ℝ E = 5) {ι : Type*} (f : ι → Face (F : Set E))
    (hf : ∀ i, (f i).rank = 4) (hinj : Function.Injective f) (S : Finset ι)
    (hS : ∀ i ∈ S, ∀ j ∈ S, ((f i : Set E) ∩ (f j : Set E)).Nonempty) :
    2 * ((S.card : ℤ) + 1) ≤ fv Q 5 := by
  classical
  have key := hc.two_mul_card_add_one_le_natCard_facets hQ hfull (by omega) hF
    (S.image fun i ↦ F.ofFace (f i)) ?_ ?_
  · have hi : Function.Injective fun i ↦ F.ofFace (f i) := (Face.ofFace_injective F).comp hinj
    rw [Finset.card_image_of_injective S hi, h5] at key
    change _ ≤ ((Nat.card {K : Face Q // K.rank = 5} : ℕ) : ℤ)
    exact_mod_cast key
  · intro R hR
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hR
    exact ⟨by rw [Face.rank_ofFace, hf, h5], (f i).isFaceOf.isExtreme.subset⟩
  · intro R hR R' hR'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hR
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hR'
    exact hS i hi j hj

/-- `dim E = 5` for a facet `F` of a realization type `F_h`. -/
private theorem finrank_eq_five_of_stackedPrism {F : Face Q} (hF : F.rank = finrank ℝ E)
    {h : ℕ} (hh : h ≤ 2)
    (hT : ∃ (Y G : Set E) (w : E), IsStacking (F : Set E) Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1))) :
    finrank ℝ E = 5 := by
  obtain ⟨Y, G, w, hs, hM⟩ := hT
  obtain ⟨hd, ev, -⟩ := hs.exists_stackedPrism_labels (p := 3 - h) (by omega) (by omega) hM
  have := Face.rank_eq_finrank_vectorSpan_add_one F ⟨_, (ev none).2.1⟩
  omega

/-- `dim E = 5` for a facet `F` of type `F_h°`. -/
private theorem finrank_eq_five_of_combEquiv_polar_stackedPrism (hQ : PolytopeSet Q)
    {F : Face Q} (hF : F.rank = finrank ℝ E) {V : Type*} [AddCommGroup V] [Module ℝ
      V] [FiniteDimensional ℝ V]
    {X : Set V} (hX : PolytopeSet X) (h0 : ∀ x : V, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) {h : ℕ}
    (hh : h ≤ 2)
    (hT : ∃ (Y G : Set V) (w : V), IsStacking X Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1)))
    (hFX : CombEquiv (F : Set E) (polar X)) : finrank ℝ E = 5 := by
  obtain ⟨e⟩ := hFX
  obtain ⟨Y, G, w, hs, hM⟩ := hT
  obtain ⟨hd, -⟩ := hs.exists_stackedPrism_labels (p := 3 - h) (by omega) (by omega) hM
  have h4 : finrank ℝ (vectorSpan ℝ (polar X)) = 4 := by
    rw [vectorSpan_eq_top_of_core hX.core_polar, finrank_top, Subspace.dual_finrank_eq,
      ← finrank_top ℝ V, ← vectorSpan_eq_top_of_core h0]
    exact hd
  obtain ⟨hFne, hdim⟩ := finrank_vectorSpan_eq_of_orderIso (F.isFaceOf.polytopeSet hQ)
    (hX.polytopeSet_polar h0) ⟨0, zero_mem_polar X⟩ e
  have hdim' : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 := hdim.trans h4
  have := Face.rank_eq_finrank_vectorSpan_add_one F hFne
  omega

/-! ### (A) Facet floors -/

/-- If a facet `F` of a centred full-dimensional polytope
`Q` is a realization of `F_h`, `h ≤ 2`, then `dim E = 5` and `f₄(Q) ≥ 18 + 2 [h = 2]`. `F` need not
be full: the `8` facets `R_t, S_t` of `F` (and `T` at `h = 2`) pairwise meet, and are ridges of
`Q`. -/
theorem CentralAt.le_fv_five_of_stackedPrism [FiniteDimensional ℝ E] (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) {F : Face Q} (hF : F.rank = finrank ℝ E) {h : ℕ}
    (hh : h ≤ 2)
    (hT : ∃ (Y G : Set E) (w : E), IsStacking (F : Set E) Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1))) :
    18 + (if h = 2 then 2 else 0) ≤ fv Q 5 := by
  have h5 := finrank_eq_five_of_stackedPrism hF hh hT
  obtain ⟨Y, G, w, hs, hM⟩ := hT
  obtain ⟨-, ev, ef, -, -, hinc⟩ :=
    hs.exists_stackedPrism_labels (p := 3 - h) (by omega) (by omega) hM
  have key := two_mul_card_add_one_le_fv_five_of_meet hQ hc hfull hF h5 (fun k ↦ (ef k).1)
    (fun k ↦ (ef k).2) (fun a b hab ↦ ef.injective (Subtype.ext hab)) (meetingFacets h) ?_
  · rw [card_meetingFacets hh] at key
    split_ifs at key ⊢ <;> push_cast at key <;> omega
  · intro k hk k' hk'
    obtain ⟨u, hu, hu'⟩ := exists_inc_of_mem_meetingFacets hh k hk k' hk'
    exact ⟨ev u, (hinc u k).2 hu, (hinc u k').2 hu'⟩

/-- If a facet `F` of a centred full-dimensional polytope
`Q` has type `F_h°` (combinatorially equivalent to the polar of a realization `X` of `F_h` with core
point `0`, `h ≤ 2`), then `dim E = 5` and `f₄(Q) ≥ 18 - 2 h`. `F` need not be full: for the order
isomorphism `Ψ : Face F ≃o Face X°`, the facets `F_u = Ψ⁻¹ {u}^◇`, `u ≠ w`, pairwise meet. -/
theorem CentralAt.le_fv_five_of_combEquiv_polar_stackedPrism [FiniteDimensional ℝ E]
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) {F : Face Q}
    (hF : F.rank = finrank ℝ E) {h : ℕ} (hh : h ≤ 2) {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {X : Set V} (hX : PolytopeSet X)
    (h0 : ∀ x : V, ∃ t : ℝ, 0 < t ∧ t • x ∈ X)
    (hT : ∃ (Y G : Set V) (w : V), IsStacking X Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1)))
    (hFX : CombEquiv (F : Set E) (polar X)) : 18 - 2 * (h : ℤ) ≤ fv Q 5 := by
  have h5 := finrank_eq_five_of_combEquiv_polar_stackedPrism hQ hF hX h0 hh hT hFX
  obtain ⟨Y, G, w, hs, hM⟩ := hT
  obtain ⟨ev, ef, hinc⟩ :=
    hX.exists_polar_stackedPrism_labels h0 (p := 3 - h) (h := h) (by omega) (by omega) hs hM
  obtain ⟨e⟩ := hFX
  have hFpoly := F.isFaceOf.polytopeSet hQ
  have hPpoly := hX.polytopeSet_polar h0
  have key := two_mul_card_add_one_le_fv_five_of_meet hQ hc hfull hF h5
    (fun u ↦ e.symm (ef u).1)
    (fun u ↦ by rw [Face.rank_orderIso_apply hPpoly hFpoly e.symm]; exact (ef u).2)
    (fun a b hab ↦ ef.injective (Subtype.ext (e.symm.injective hab))) (nonStackedVertices h) ?_
  · have := card_nonStackedVertices_add hh
    omega
  · intro u hu u' hu'
    obtain ⟨k, hk, hk'⟩ := exists_inc_of_mem_nonStackedVertices hh u hu u' hu'
    let B : Face (polar X) :=
      ⟨{(ev k : Module.Dual ℝ V)}, convex_singleton _, isExtreme_singleton.2 (ev k).2⟩
    have hB : B.rank = 1 := (Face.rank_eq_one_iff hPpoly B).2 ⟨ev k, (ev k).2, rfl⟩
    have hBu : B ≤ (ef u).1 := singleton_subset_iff.2 ((hinc k u).2 hk)
    have hBu' : B ≤ (ef u').1 := singleton_subset_iff.2 ((hinc k u').2 hk')
    obtain ⟨x, hx⟩ : (e.symm B : Set E).Nonempty := nonempty_iff_ne_empty.2 fun h0 ↦ by
      have := (Face.rank_eq_zero_iff _).2 h0
      rw [Face.rank_orderIso_apply hPpoly hFpoly e.symm] at this
      omega
    exact ⟨x, e.symm.monotone hBu hx, e.symm.monotone hBu' hx⟩

/-! ### (B) Full stacked prisms -/

/-- The edge count of `Q` through a full facet `F`: `f₁(Q) = 2 f₁(F) + a`, in `ℤ`, with `a` the
number of ordered strictly antipodal pairs of `F`. -/
private theorem fv_two_eq_of_isFullFacet [FiniteDimensional ℝ E] (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) {F : Face Q} (hF : IsFullFacet F)
    (h2 : 2 ≤ finrank ℝ E) :
    fv Q 2 = 2 * (fv (F : Set E) 2) +
      (Nat.card {p : E × E // IsStrictlyAntipodal (F : Set E) p.1 p.2} : ℤ) := by
  have := hc.natCard_edges_of_isFullFacet hQ hfull hF h2
  change ((Nat.card {K : Face Q // K.rank = 2} : ℕ) : ℤ) = _
  rw [this]
  push_cast
  rfl

/-- **Edges**: if a full facet `F` of a centred full-dimensional
polytope `Q` is a realization of `F_h`, `h ≤ 2`, then `f₁(Q) ≥ 68 - h (h + 3)`. -/
theorem CentralAt.le_fv_two_of_isFullFacet_stackedPrism [FiniteDimensional ℝ E]
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) {F : Face Q}
    (hF : IsFullFacet F) {h : ℕ} (hh : h ≤ 2)
    (hT : ∃ (Y G : Set E) (w : E), IsStacking (F : Set E) Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1))) :
    68 - (h : ℤ) * (h + 3) ≤ fv Q 2 := by
  have h5 := finrank_eq_five_of_stackedPrism hF.1 hh hT
  have hedges := fv_two_eq_of_isFullFacet hQ hc hfull hF (by omega)
  have hcnt : fv (F : Set E) 2 = 20 - ((h + 1).choose 2 : ℕ) :=
    natCard_rank_two_of_stackedPrism hh hT
  have hpairs := le_natCard_isStrictlyAntipodal_of_stackedPrism hh hT
  rw [hcnt] at hedges
  simp only [fv] at hedges ⊢
  interval_cases h <;> norm_num [Nat.choose] at hedges hpairs ⊢ <;> omega

/-- **Faces**: if a full facet `F` of a centred full-dimensional
polytope `Q` is a realization of `F_h`, `h ≤ 2`, then `2 s(Q) ≥ 412 - 4 h² - 18 h + 7 f₄(Q)`. -/
theorem CentralAt.le_two_mul_faceCount_of_isFullFacet_stackedPrism [FiniteDimensional ℝ E]
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) {F : Face Q}
    (hF : IsFullFacet F) {h : ℕ} (hh : h ≤ 2)
    (hT : ∃ (Y G : Set E) (w : E), IsStacking (F : Set E) Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1))) :
    412 - 4 * (h : ℤ) ^ 2 - 18 * h + 7 * fv Q 5 ≤ 2 * (faceCount Q : ℤ) := by
  have h5 := finrank_eq_five_of_stackedPrism hF.1 hh hT
  have hstress := hc.full_face_stress_bound hQ hfull hF h5
  have hfc := faceCount_of_stackedPrism hh hT
  have hpairs := le_natCard_isStrictlyAntipodal_of_stackedPrism hh hT
  have h5f : fv Q 5 = (Nat.card {K : Face Q // K.rank = 5} : ℤ) := rfl
  rw [hfc] at hstress
  rw [h5f]
  interval_cases h <;> norm_num at hstress hpairs ⊢ <;> omega

/-- **Edges**: if a full facet `F` of a centred full-dimensional
polytope `Q` has type `F_h°`, then `f₁(Q) ≥ 68 - h (h - 1)`. -/
theorem CentralAt.le_fv_two_of_isFullFacet_polar_stackedPrism [FiniteDimensional ℝ E]
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) {F : Face Q}
    (hF : IsFullFacet F) {h : ℕ} (hh : h ≤ 2) {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {X : Set V} (hX : PolytopeSet X)
    (h0 : ∀ x : V, ∃ t : ℝ, 0 < t ∧ t • x ∈ X)
    (hT : ∃ (Y G : Set V) (w : V), IsStacking X Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1)))
    (hFX : CombEquiv (F : Set E) (polar X)) : 68 - (h : ℤ) * (h - 1) ≤ fv Q 2 := by
  have h5 := finrank_eq_five_of_combEquiv_polar_stackedPrism hQ hF.1 hX h0 hh hT hFX
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hQ
  have hedges := fv_two_eq_of_isFullFacet hQ hc hfull hF (by omega)
  have hcnt : fv (F : Set E) 2 = 20 - (h.choose 2 : ℕ) := by
    have := CombEquiv.natCard_rank_eq hFpoly (hX.polytopeSet_polar h0) hFX 2
    have h' := PolytopeSet.natCard_rank_two_polar_of_stackedPrism hX h0 hh hT
    rw [← h']
    exact_mod_cast this
  have hpairs := twenty_eight_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_stackedPrism
    hFpoly hX h0 hh hT hFX
  rw [hcnt] at hedges
  simp only [fv] at hedges ⊢
  interval_cases h <;> norm_num [Nat.choose] at hedges hpairs ⊢ <;> omega

/-- **Faces**: if a full facet `F` of a centred full-dimensional
polytope `Q` has type `F_h°`, then `2 s(Q) ≥ 412 - 4 h (h + 1) + 7 f₄(Q)`. -/
theorem CentralAt.le_two_mul_faceCount_of_isFullFacet_polar_stackedPrism [FiniteDimensional ℝ E]
    (hQ : PolytopeSet Q) (hc : CentralAt 0 Q) (hfull : FullDim Q) {F : Face Q}
    (hF : IsFullFacet F) {h : ℕ} (hh : h ≤ 2) {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {X : Set V} (hX : PolytopeSet X)
    (h0 : ∀ x : V, ∃ t : ℝ, 0 < t ∧ t • x ∈ X)
    (hT : ∃ (Y G : Set V) (w : V), IsStacking X Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1)))
    (hFX : CombEquiv (F : Set E) (polar X)) :
    412 - 4 * (h : ℤ) * (h + 1) + 7 * fv Q 5 ≤ 2 * (faceCount Q : ℤ) := by
  have h5 := finrank_eq_five_of_combEquiv_polar_stackedPrism hQ hF.1 hX h0 hh hT hFX
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hQ
  have hstress := hc.full_face_stress_bound hQ hfull hF h5
  have hfc : (faceCount (F : Set E) : ℤ) = 59 - h * (h + 1) := by
    rw [CombEquiv.faceCount_eq hFX]
    exact PolytopeSet.faceCount_polar_of_stackedPrism hX h0 hh hT
  have hpairs := twenty_eight_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_stackedPrism
    hFpoly hX h0 hh hT hFX
  have h5f : fv Q 5 = (Nat.card {K : Face Q // K.rank = 5} : ℤ) := rfl
  rw [hfc] at hstress
  rw [h5f]
  interval_cases h <;> norm_num at hstress hpairs ⊢ <;> omega

end Floor

end KalaiD5
