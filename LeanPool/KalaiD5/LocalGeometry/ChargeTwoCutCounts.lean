/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.ChargeTwoCutPieces

/-!
# The charge-two cut: facets of the pieces and the signature identities

Let `X` be a four-polytope with `(u, z) = (2, 6)`, `N` its set of nonsimple vertices (written
inline), and `g`, `δ` with `g = δ` on `N` and `g` not constant on `X`. Write `H = {g = δ}`,
`X₁ = X ∩ {δ ≤ g}` and `X₂ = X ∩ {g ≤ δ}`. A set is *above* `H` if it has a point with `δ < g`, and
*below* `H` if it has a point with `g < δ`. Statements for `X₂` are those for `X₁` at `(-g, -δ)`.
* (f) `facet_not_subset_hyperplane_of_flagDefect_eq_six`: no facet `G` of `X` lies in `H`. It would
  be a face of the section `X ∩ H = conv N` of the same rank `4`, hence `conv N ⊇ N`, and a face of
  `X` containing `N` is `X`.
* (f) `facet_subset_or_subset_of_flagDefect_eq_six`: every facet of `X` lies in `{δ ≤ g}` or in
  `{g ≤ δ}`. A vertex `w ∈ N` lies in six facets of `X` (label `(1, 2)`) and in four facets of the
  simple piece `X₁`; one of these is `conv N`, and the other three are the traces of the facets of
  `X` through `w` above `H` (`natCard_rank_mem_inter_halfSpace`). So three facets through `w` are
  above `H` and three are below; as each of the six is above or below, none is both. A facet above
  and below `H` meets `H` in a nonempty face of `conv N`, which has a vertex `w ∈ N`.
* (f) `natCard_facets_cut_of_flagDefect_eq_six`: the facets of `X₁` are `conv N` and the facets of
  `X` contained in `{δ ≤ g}` (`natCard_rank_inter_halfSpace`).
* (g) `ncard_extremePoints_cut_add`, `vertexSurplus_eq_cut_add`, `facetSurplus_eq_cut_add`,
  `toricG2_eq_cut_add`: `f_0(X₁) + f_0(X₂) = f_0(X) + 4`, `v = v₁ + v₂ + 1`, `e = e₁ + e₂ + 3` and
  `g = g₁ + g₂`; the last from `g = v - 3 e + z + u` (`toricG2_eq_of_finrank_eq_four`) for `X`,
  `X₁` and `X₂`, with `u(Xᵢ) = z(Xᵢ) = 0`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {g : Module.Dual ℝ E} {δ : ℝ}

namespace PolytopeSet

/-! ### The reflection `(g, δ) ↦ (-g, -δ)` and the section `X ∩ H = conv N` -/

/-- The halfspace `{-δ ≤ -g}` is `{g ≤ δ}`. -/
private theorem setOf_neg_le_neg (g : Module.Dual ℝ E) (δ : ℝ) :
    {x | -δ ≤ (-g) x} = {x | g x ≤ δ} := by
  ext x
  simp

/-- The hypotheses `hgN` and `hgX` at `(-g, -δ)`. -/
private theorem neg_cut (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) :
    (∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, (-g) w = -δ) ∧
      ∃ x ∈ X, (-g) x ≠ -δ := by
  refine ⟨fun w hw ↦ by simp [hgN w hw], ?_⟩
  obtain ⟨x, hx, hgx⟩ := hgX
  exact ⟨x, hx, by simpa using hgx⟩

/-- The section `X ∩ {g = δ}` has no new vertices, the hypothesis of the halfspace lemmas: both
sides are `conv N`. -/
private theorem inter_hyperplane_eq_convexHull_inter (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) :
    X ∩ {x | g x = δ} = convexHull ℝ (extremePoints ℝ X ∩ {x | g x = δ}) := by
  rw [extremePoints_inter_hyperplane_of_flagDefect_eq_six hX h4 hu hz hgN hgX,
    inter_hyperplane_of_flagDefect_eq_six hX h4 hu hz hgN hgX]

/-- The section `X ∩ {g = δ}` is a polytope: a face of the polytope `X ∩ {δ ≤ g}`. -/
private theorem polytopeSet_section (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) : PolytopeSet (X ∩ {x | g x = δ}) :=
  (isFaceOf_inter_hyperplane_inter_halfSpace hX.convex).polytopeSet
    (polytopeSet_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX)

/-- The section `X ∩ {g = δ} = conv N`, as a face of itself, has rank `4`: `aff N` has
dimension `3`. -/
private theorem rank_inter_hyperplane (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) (T : Face (X ∩ {x | g x = δ}))
    (hT : (T : Set E) = X ∩ {x | g x = δ}) : T.rank = 4 := by
  have hT' := hT.trans (inter_hyperplane_of_flagDefect_eq_six hX h4 hu hz hgN hgX)
  have hne : (T : Set E).Nonempty := by
    obtain ⟨p, hp⟩ : {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by
        rw [ncard_nonsimple_of_flagDefect_eq_six hX h4 hu hz]
        norm_num)
    exact hT' ▸ ⟨p, subset_convexHull ℝ _ hp⟩
  rw [Face.rank_eq_finrank_vectorSpan_add_one T hne, hT', ← direction_affineSpan,
    affineSpan_convexHull, direction_affineSpan, finrank_vectorSpan_nonsimple hX h4 hu hz]

/-- The only face of rank `4` of the section `X ∩ {g = δ} = conv N` is the section itself
(`Face.rank_strictMono`). -/
private theorem coe_eq_of_rank_eq_four_inter_hyperplane (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) (Q : Face (X ∩ {x | g x = δ})) (hQ : Q.rank = 4) :
    (Q : Set E) = X ∩ {x | g x = δ} := by
  have hY := polytopeSet_section hX h4 hu hz hgN hgX
  let T : Face (X ∩ {x | g x = δ}) := ⟨X ∩ {x | g x = δ}, IsFaceOf.self hY.convex⟩
  have hT : T.rank = 4 := rank_inter_hyperplane hX h4 hu hz hgN hgX T rfl
  have hQT : Q ≤ T := fun _ hx ↦ Q.isFaceOf.isExtreme.subset hx
  by_contra hne
  have hlt : Q < T := lt_of_le_of_ne hQT fun h ↦ hne (by rw [h]; rfl)
  have := Face.rank_strictMono hY hlt
  omega

/-- The section `X ∩ {g = δ} = conv N` has exactly one face of rank `4` containing a given point
`w` of the section. -/
private theorem natCard_rank_four_mem_inter_hyperplane (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) {w : E} (hw : w ∈ X ∩ {x | g x = δ}) :
    Nat.card {Q : Face (X ∩ {x | g x = δ}) // Q.rank = 4 ∧ w ∈ (Q : Set E)} = 1 := by
  have hY := polytopeSet_section hX h4 hu hz hgN hgX
  let T : Face (X ∩ {x | g x = δ}) := ⟨X ∩ {x | g x = δ}, IsFaceOf.self hY.convex⟩
  refine Nat.card_eq_one_iff_exists.2
    ⟨⟨T, rank_inter_hyperplane hX h4 hu hz hgN hgX T rfl, hw⟩, fun Q ↦ ?_⟩
  exact Subtype.ext (SetLike.coe_injective
    (coe_eq_of_rank_eq_four_inter_hyperplane hX h4 hu hz hgN hgX Q.val Q.property.1))

/-- The section `X ∩ {g = δ} = conv N` has exactly one face of rank `4`. -/
private theorem natCard_rank_four_inter_hyperplane (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) :
    Nat.card {Q : Face (X ∩ {x | g x = δ}) // Q.rank = 4} = 1 := by
  have hY := polytopeSet_section hX h4 hu hz hgN hgX
  let T : Face (X ∩ {x | g x = δ}) := ⟨X ∩ {x | g x = δ}, IsFaceOf.self hY.convex⟩
  refine Nat.card_eq_one_iff_exists.2
    ⟨⟨T, rank_inter_hyperplane hX h4 hu hz hgN hgX T rfl⟩, fun Q ↦ ?_⟩
  exact Subtype.ext (SetLike.coe_injective
    (coe_eq_of_rank_eq_four_inter_hyperplane hX h4 hu hz hgN hgX Q.val Q.property))

/-! ### (f): no facet lies in the hyperplane -/

/-- **Part (f)**: at `(u, z) = (2, 6)`, for `g = δ` on the nonsimple vertices and
`g` not constant on `X`, no facet of `X` lies in the hyperplane `{g = δ}`. Such a facet would be a
face of rank `4` of the section `X ∩ {g = δ} = conv N`, hence `conv N`; it would contain `N`, so it
would be `X` (`eq_of_nonsimple_subset`), of rank `5`. -/
theorem facet_not_subset_hyperplane_of_flagDefect_eq_six (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) (G : Face X) (hG : G.rank = 4) :
    ¬ (G : Set E) ⊆ {x | g x = δ} := by
  intro hGH
  have hGY : (G : Set E) ⊆ X ∩ {x | g x = δ} := fun x hx ↦ ⟨G.isFaceOf.isExtreme.subset hx, hGH hx⟩
  -- `G` is a face of the section with the rank of the section
  have hGeq : (G : Set E) = X ∩ {x | g x = δ} :=
    coe_eq_of_rank_eq_four_inter_hyperplane hX h4 hu hz hgN hgX
      ⟨G, G.isFaceOf.convex, G.isFaceOf.isExtreme.mono inter_subset_left hGY⟩ hG
  have hNG : {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} ⊆ (G : Set E) := by
    rw [hGeq, inter_hyperplane_of_flagDefect_eq_six hX h4 hu hz hgN hgX]
    exact subset_convexHull ℝ _
  have hGX := eq_of_nonsimple_subset hX h4 hu hz G hNG
  have hne : (G : Set E).Nonempty := by
    obtain ⟨p, hp⟩ : {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by
        rw [ncard_nonsimple_of_flagDefect_eq_six hX h4 hu hz]
        norm_num)
    exact ⟨p, hNG hp⟩
  have hrk := Face.rank_eq_finrank_vectorSpan_add_one G hne
  rw [hGX, h4] at hrk
  omega

/-! ### (f): no facet crosses the hyperplane -/

/-- At a nonsimple vertex `w`, exactly three facets of `X` through `w` lie above `{g = δ}`. The
vertex `w` is simple in the piece `X ∩ {δ ≤ g}` (`charge` and `flagDefect` vanish there, so every
facet excess vanishes), so it lies in four facets of the piece; one is `conv N`, and the others are
the traces of the facets of `X` through `w` above `{g = δ}` (`natCard_rank_mem_inter_halfSpace`). -/
private theorem natCard_facets_mem_above (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) {w : E}
    (hw : w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}) :
    Nat.card {G : Face X // G.rank = 4 ∧ (∃ z ∈ (G : Set E), δ < g z) ∧ w ∈ (G : Set E)} = 3 := by
  have hX1 := polytopeSet_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have h41 := finrank_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have hgw : g w = δ := hgN w hw
  have hw1 : w ∈ extremePoints ℝ (X ∩ {x | δ ≤ g x}) := by
    rw [extremePoints_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX]
    exact ⟨hw.1, hgw.ge⟩
  -- `w` lies in exactly four facets of the simple piece
  have hβ : facetExcess (X ∩ {x | δ ≤ g x}) w = 0 := by
    have hsum := hX1.sum_facetExcess h41
    rw [charge_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX,
      flagDefect_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX, add_zero] at hsum
    exact (Finset.sum_eq_zero_iff_of_nonneg fun v hv ↦
      hX1.facetExcess_nonneg h41 (hX1.extremePoints_finite.mem_toFinset.1 hv)).1 hsum w
      (hX1.extremePoints_finite.mem_toFinset.2 hw1)
  have hcount := hX.natCard_rank_mem_inter_halfSpace
    (inter_hyperplane_eq_convexHull_inter hX h4 hu hz hgN hgX) hgw.ge 4
  rw [natCard_rank_four_mem_inter_hyperplane hX h4 hu hz hgN hgX
    ⟨extremePoints_subset hw.1, hgw⟩] at hcount
  rw [facetExcess] at hβ
  omega

/-- At a nonsimple vertex `w`, exactly three facets of `X` through `w` lie below `{g = δ}`: the
previous count at `(-g, -δ)`. -/
private theorem natCard_facets_mem_below (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) {w : E}
    (hw : w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}) :
    Nat.card {G : Face X // G.rank = 4 ∧ (∃ z ∈ (G : Set E), g z < δ) ∧ w ∈ (G : Set E)} = 3 := by
  obtain ⟨hgN', hgX'⟩ := neg_cut hgN hgX
  have h := natCard_facets_mem_above hX h4 hu hz hgN' hgX' hw
  simpa only [LinearMap.neg_apply, neg_lt_neg_iff] using h

/-- No facet of `X` through a nonsimple vertex `w` is both above and below `{g = δ}`: of the six
facets through `w`, three are above, three are below, and each is above or below
(`facet_not_subset_hyperplane_of_flagDefect_eq_six`). -/
private theorem not_above_and_below_of_mem (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) {w : E}
    (hw : w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}) (G : Face X) (hG : G.rank = 4)
    (hwG : w ∈ (G : Set E)) (hup : ∃ z ∈ (G : Set E), δ < g z) :
    ¬ ∃ z ∈ (G : Set E), g z < δ := by
  intro hdown
  have := hX.finite_face
  have hA : {K : Face X | K.rank = 4 ∧ (∃ z ∈ (K : Set E), δ < g z) ∧ w ∈ (K : Set E)}.ncard = 3 :=
    (Nat.card_coe_set_eq _).symm.trans (natCard_facets_mem_above hX h4 hu hz hgN hgX hw)
  have hB : {K : Face X | K.rank = 4 ∧ (∃ z ∈ (K : Set E), g z < δ) ∧ w ∈ (K : Set E)}.ncard = 3 :=
    (Nat.card_coe_set_eq _).symm.trans (natCard_facets_mem_below hX h4 hu hz hgN hgX hw)
  have hU : {K : Face X | K.rank = 4 ∧ (∃ z ∈ (K : Set E), δ < g z) ∧ w ∈ (K : Set E)} ∪
      {K : Face X | K.rank = 4 ∧ (∃ z ∈ (K : Set E), g z < δ) ∧ w ∈ (K : Set E)} =
        {K : Face X | K.rank = 4 ∧ w ∈ (K : Set E)} := by
    ext K
    refine ⟨?_, fun ⟨hK, hwK⟩ ↦ ?_⟩
    · rintro (⟨hK, -, hwK⟩ | ⟨hK, -, hwK⟩) <;> exact ⟨hK, hwK⟩
    · obtain ⟨z, hzK, hgz⟩ := Set.not_subset.1
        (facet_not_subset_hyperplane_of_flagDefect_eq_six hX h4 hu hz hgN hgX K hK)
      rcases lt_or_gt_of_ne (show g z ≠ δ from hgz) with h | h
      · exact Or.inr ⟨hK, ⟨z, hzK, h⟩, hwK⟩
      · exact Or.inl ⟨hK, ⟨z, hzK, h⟩, hwK⟩
  have hT : {K : Face X | K.rank = 4 ∧ w ∈ (K : Set E)}.ncard = 6 := by
    have h := (label_of_mem_nonsimple hX h4 hu hz hw).2.1
    rw [facetExcess] at h
    rw [← Nat.card_coe_set_eq]
    change Nat.card {K : Face X // K.rank = 4 ∧ w ∈ (K : Set E)} = 6
    omega
  have h := Set.ncard_union_add_ncard_inter
    {K : Face X | K.rank = 4 ∧ (∃ z ∈ (K : Set E), δ < g z) ∧ w ∈ (K : Set E)}
    {K : Face X | K.rank = 4 ∧ (∃ z ∈ (K : Set E), g z < δ) ∧ w ∈ (K : Set E)}
    (Set.toFinite _) (Set.toFinite _)
  rw [hU, hT, hA, hB] at h
  have h0 : ({K : Face X | K.rank = 4 ∧ (∃ z ∈ (K : Set E), δ < g z) ∧ w ∈ (K : Set E)} ∩
      {K : Face X | K.rank = 4 ∧ (∃ z ∈ (K : Set E), g z < δ) ∧ w ∈ (K : Set E)}).ncard = 0 := by
    omega
  rw [Set.ncard_eq_zero (Set.toFinite _)] at h0
  exact (Set.eq_empty_iff_forall_notMem.1 h0) G ⟨⟨hG, hup, hwG⟩, hG, hdown, hwG⟩

/-- **Part (f)**: at `(u, z) = (2, 6)`, for `g = δ` on the nonsimple vertices and
`g` not constant on `X`, every facet of `X` lies in `{δ ≤ g}` or in `{g ≤ δ}`. A facet `G` with
points on both sides meets `{g = δ}` in a nonempty face of the section `conv N`, which has a vertex
`w ∈ N`; but no facet through a nonsimple vertex is on both sides. -/
theorem facet_subset_or_subset_of_flagDefect_eq_six (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) (G : Face X) (hG : G.rank = 4) :
    (G : Set E) ⊆ {x | δ ≤ g x} ∨ (G : Set E) ⊆ {x | g x ≤ δ} := by
  by_contra hcon
  rw [not_or, Set.not_subset, Set.not_subset] at hcon
  obtain ⟨⟨y, hyG, hgy⟩, ⟨z, hzG, hgz⟩⟩ := hcon
  simp only [mem_ofPred_eq, not_le] at hgy hgz
  have hF : IsFaceOf ((G : Set E) ∩ {x | g x = δ}) (X ∩ {x | g x = δ}) :=
    G.isFaceOf.inter_convex (convex_hyperplane g.isLinear δ)
  have hne : ((G : Set E) ∩ {x | g x = δ}).Nonempty :=
    inter_hyperplane_nonempty_of_convex G.isFaceOf.convex ⟨⟨y, hyG, hgy⟩, z, hzG, hgz⟩
  obtain ⟨w, hw⟩ :=
    (hF.polytopeSet (polytopeSet_section hX h4 hu hz hgN hgX)).extremePoints_nonempty hne
  rw [hF.extremePoints_eq, inter_hyperplane_of_flagDefect_eq_six hX h4 hu hz hgN hgX,
    extremePoints_convexHull_nonsimple hX] at hw
  exact not_above_and_below_of_mem hX h4 hu hz hgN hgX hw.2 G hG hw.1.1 ⟨z, hzG, hgz⟩
    ⟨y, hyG, hgy⟩

/-! ### (f): the facets of the piece -/

/-- A facet of `X` is above `{g = δ}` iff it lies in `{δ ≤ g}`. -/
private theorem above_iff_subset (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) (G : Face X) (hG : G.rank = 4) :
    (∃ y ∈ (G : Set E), δ < g y) ↔ (G : Set E) ⊆ {x | δ ≤ g x} := by
  refine ⟨fun ⟨y, hy, hgy⟩ ↦ ?_, fun hsub ↦ ?_⟩
  · refine (facet_subset_or_subset_of_flagDefect_eq_six hX h4 hu hz hgN hgX G hG).resolve_right
      fun h ↦ ?_
    exact absurd (show g y ≤ δ from h hy) (not_le.2 hgy)
  · obtain ⟨z, hzG, hgz⟩ := Set.not_subset.1
      (facet_not_subset_hyperplane_of_flagDefect_eq_six hX h4 hu hz hgN hgX G hG)
    exact ⟨z, hzG, lt_of_le_of_ne (hsub hzG) (Ne.symm hgz)⟩

/-- **Part (f)**: at `(u, z) = (2, 6)`, for `g = δ` on the nonsimple vertices and
`g` not constant on `X`, the piece `X ∩ {δ ≤ g}` has one facet more than there are facets of `X` in
`{δ ≤ g}`. By the halfspace pieces lemma (d), its faces of rank `4` are the traces of the facets of
`X`
above `{g = δ}`, which are the facets of `X` in `{δ ≤ g}`, and the faces of rank `4` of the section
`conv N`, which is the only one. -/
theorem natCard_facets_cut_of_flagDefect_eq_six (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) :
    Nat.card {K : Face (X ∩ {x | δ ≤ g x}) // K.rank = 4} =
      Nat.card {G : Face X // G.rank = 4 ∧ (G : Set E) ⊆ {x | δ ≤ g x}} + 1 := by
  rw [hX.natCard_rank_inter_halfSpace (inter_hyperplane_eq_convexHull_inter hX h4 hu hz hgN hgX) 4,
    natCard_rank_four_inter_hyperplane hX h4 hu hz hgN hgX]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun G ↦ and_congr_right fun hG ↦
    above_iff_subset hX h4 hu hz hgN hgX G hG)

/-- Every facet of `X` lies in exactly one of `{δ ≤ g}` and `{g ≤ δ}`, so the two classes count
all facets. -/
private theorem natCard_facets_subset_add (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) :
    Nat.card {G : Face X // G.rank = 4 ∧ (G : Set E) ⊆ {x | δ ≤ g x}} +
      Nat.card {G : Face X // G.rank = 4 ∧ (G : Set E) ⊆ {x | g x ≤ δ}} =
        Nat.card {G : Face X // G.rank = 4} := by
  have := hX.finite_face
  have hU : {G : Face X | G.rank = 4 ∧ (G : Set E) ⊆ {x | δ ≤ g x}} ∪
      {G : Face X | G.rank = 4 ∧ (G : Set E) ⊆ {x | g x ≤ δ}} = {G : Face X | G.rank = 4} := by
    ext G
    refine ⟨?_, fun hG ↦ ?_⟩
    · rintro (⟨hG, -⟩ | ⟨hG, -⟩) <;> exact hG
    · rcases facet_subset_or_subset_of_flagDefect_eq_six hX h4 hu hz hgN hgX G hG with h | h
      · exact Or.inl ⟨hG, h⟩
      · exact Or.inr ⟨hG, h⟩
  have hI : {G : Face X | G.rank = 4 ∧ (G : Set E) ⊆ {x | δ ≤ g x}} ∩
      {G : Face X | G.rank = 4 ∧ (G : Set E) ⊆ {x | g x ≤ δ}} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun G ⟨⟨hG, h₁⟩, _, h₂⟩ ↦ ?_
    exact facet_not_subset_hyperplane_of_flagDefect_eq_six hX h4 hu hz hgN hgX G hG
      fun x hx ↦ le_antisymm (h₂ hx) (h₁ hx)
  have h := Set.ncard_union_add_ncard_inter
    {G : Face X | G.rank = 4 ∧ (G : Set E) ⊆ {x | δ ≤ g x}}
    {G : Face X | G.rank = 4 ∧ (G : Set E) ⊆ {x | g x ≤ δ}} (Set.toFinite _) (Set.toFinite _)
  rw [hU, hI, ncard_empty, add_zero] at h
  simp only [← Nat.card_coe_set_eq] at h
  exact h.symm

/-! ### (g): the counts -/

/-- **Part (g)**: at `(u, z) = (2, 6)`, for `g = δ` on the nonsimple vertices and
`g` not constant on `X`, `f_0(X₁) + f_0(X₂) = f_0(X) + 4`. The vertices of the pieces are those of
`X` on each side (no new vertices), and the vertices on both sides are the four points of `N`. -/
theorem ncard_extremePoints_cut_add (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) :
    ((extremePoints ℝ (X ∩ {x | δ ≤ g x})).ncard : ℤ) +
        (extremePoints ℝ (X ∩ {x | g x ≤ δ})).ncard = (extremePoints ℝ X).ncard + 4 := by
  obtain ⟨hgN', hgX'⟩ := neg_cut hgN hgX
  have h2 := extremePoints_cut_of_flagDefect_eq_six hX h4 hu hz hgN' hgX'
  rw [setOf_neg_le_neg] at h2
  rw [extremePoints_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX, h2]
  have hfin := hX.extremePoints_finite
  have hU : extremePoints ℝ X ∩ {x | δ ≤ g x} ∪ extremePoints ℝ X ∩ {x | g x ≤ δ} =
      extremePoints ℝ X := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun h ↦ h.elim And.left And.left, fun h ↦ ?_⟩
    rcases le_total δ (g x) with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
  have hI : extremePoints ℝ X ∩ {x | δ ≤ g x} ∩ (extremePoints ℝ X ∩ {x | g x ≤ δ}) =
      {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0} := by
    rw [← extremePoints_inter_hyperplane_of_flagDefect_eq_six hX h4 hu hz hgN hgX]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨⟨h, h₁⟩, _, h₂⟩ ↦ ⟨h, le_antisymm h₂ h₁⟩, fun ⟨h, h'⟩ ↦ ⟨⟨h, h'.ge⟩, h, h'.le⟩⟩
  have h := Set.ncard_union_add_ncard_inter (extremePoints ℝ X ∩ {x | δ ≤ g x})
    (extremePoints ℝ X ∩ {x | g x ≤ δ}) (hfin.inter_of_left _) (hfin.inter_of_left _)
  rw [hU, hI, ncard_nonsimple_of_flagDefect_eq_six hX h4 hu hz] at h
  omega

/-- **Part (g)**: at `(u, z) = (2, 6)`, for `g = δ` on the nonsimple vertices and
`g` not constant on `X`, the vertex surpluses satisfy `v = v₁ + v₂ + 1`. -/
theorem vertexSurplus_eq_cut_add (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) :
    vertexSurplus X =
      vertexSurplus (X ∩ {x | δ ≤ g x}) + vertexSurplus (X ∩ {x | g x ≤ δ}) + 1 := by
  have h := ncard_extremePoints_cut_add hX h4 hu hz hgN hgX
  simp only [vertexSurplus]
  omega

/-- **Part (g)**: at `(u, z) = (2, 6)`, for `g = δ` on the nonsimple vertices and
`g` not constant on `X`, the facet surpluses satisfy `e = e₁ + e₂ + 3`: each piece has one facet
more than there are facets of `X` on its side, and every facet of `X` is on exactly one side, so
`f_3(X₁) + f_3(X₂) = f_3(X) + 2`. -/
theorem facetSurplus_eq_cut_add (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) :
    facetSurplus X =
      facetSurplus (X ∩ {x | δ ≤ g x}) + facetSurplus (X ∩ {x | g x ≤ δ}) + 3 := by
  obtain ⟨hgN', hgX'⟩ := neg_cut hgN hgX
  have h1 := natCard_facets_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have h2 := natCard_facets_cut_of_flagDefect_eq_six hX h4 hu hz hgN' hgX'
  rw [setOf_neg_le_neg] at h2
  have h := natCard_facets_subset_add hX h4 hu hz hgN hgX
  simp only [facetSurplus]
  omega

/-- **Part (g)**: at `(u, z) = (2, 6)`, for `g = δ` on the nonsimple vertices and
`g` not constant on `X`, the toric `g₂` is additive: `g = g₁ + g₂`. By the local identities lemma
(c),
`g = v - 3 e + z + u` for `X` and for both pieces, which are four-polytopes with `u = z = 0`
(the charge two cut theorem (c), (d)); with `u = 2`, `z = 6`, `v = v₁ + v₂ + 1` and `e = e₁ + e₂ +
3`. -/
theorem toricG2_eq_cut_add (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hu : charge X = 2) (hz : flagDefect X = 6)
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) :
    toricG2 X = toricG2 (X ∩ {x | δ ≤ g x}) + toricG2 (X ∩ {x | g x ≤ δ}) := by
  obtain ⟨hgN', hgX'⟩ := neg_cut hgN hgX
  have hX1 := polytopeSet_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have hX2 := polytopeSet_cut_of_flagDefect_eq_six hX h4 hu hz hgN' hgX'
  have h41 := finrank_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have h42 := finrank_cut_of_flagDefect_eq_six hX h4 hu hz hgN' hgX'
  have hu2 := charge_cut_of_flagDefect_eq_six hX h4 hu hz hgN' hgX'
  have hz2 := flagDefect_cut_of_flagDefect_eq_six hX h4 hu hz hgN' hgX'
  rw [setOf_neg_le_neg] at hX2 h42 hu2 hz2
  have e := hX.toricG2_eq_of_finrank_eq_four h4
  have e1 := hX1.toricG2_eq_of_finrank_eq_four h41
  have e2 := hX2.toricG2_eq_of_finrank_eq_four h42
  have hu1 := charge_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have hz1 := flagDefect_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have hv := vertexSurplus_eq_cut_add hX h4 hu hz hgN hgX
  have he := facetSurplus_eq_cut_add hX h4 hu hz hgN hgX
  linarith

end PolytopeSet

end KalaiD5
