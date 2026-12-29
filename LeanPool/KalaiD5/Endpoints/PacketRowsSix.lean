/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.NontriangularOrbits
public import LeanPool.KalaiD5.Endpoints.SourceNeighbours
public import LeanPool.KalaiD5.Geometry.HyperplaneSection.FacetBound
public import LeanPool.KalaiD5.Geometry.PolygonLink2
public import LeanPool.KalaiD5.LocalGeometry.PrismMateFaces

/-!
# The closed prism component at defect six

Packet rows, clause (e).

Notation: `mk = Quotient.mk (antipodalSetoid X 5)`, `A = simplexModel 3 ×ˢ simplexModel 1`,
`Pr = simplexModel 2 ×ˢ simplexModel 1`, `f₀ K = (extremePoints ℝ (K : Set E)).ncard`,
`V = polygonDefect X`, `q_K = facetMult X K` and `Nb(π) = {ν | IsPrismAdjacent π ν}`. `X` is a
full-dimensional five-polytope centred at `0` with `f₀ X = 18`; `π, π'` are prism-adjacent source
pairs and `V = 6`.

* `CentralAt.mem_prismNeighbours_of_polygonDefect_eq_six`: `Nb(π) ∪ Nb(π')` is closed under
  `Pr`-ridges: if `R ≤ H ∩ H'` is a ridge of type `Pr` and the node of the facet `H` lies in
  `Nb(π) ∪ Nb(π')`, so does the node of `H'`.

Proof (Steps 1-4). If the node of `H` is `π` or `π'`, the node of `H'` is a prism
neighbour of it through `R`, which has six vertices (`CombEquiv.prism_faces`). Otherwise, say the
node of `H` is a residual neighbour of `π`: `H` is the facet other than a source `F ∈ π` through a
ridge `P_G ≤ F` with six vertices, and `P = F ∩ F'` for a source `F' ∈ π'`
(`CentralAt.isPrismAdjacent_mk_iff`).
* Step 1 (`mem_commonSquares_and_eq_four`): the three common square orbits of `π, π'` and any
  other nontriangular square orbit would give `V ≥ 8` (`CentralAt.two_mul_finsum_le_polygonDefect`,
  `CentralAt.four_le_orbitFacetMult_of_mem_commonSquares`); so `q = 4` on the common orbits and
  `q = 3` on every other square, in particular on the squares of `F` not in `P`
  (`le_of_mem_commonSquares`, `facetMult_eq_three`).
* Step 2: `Q₀ = P ∩ P_G` is a square (`PolytopeSet.exists_square_eq_inter_of_typeA`), and every
  other square of `P_G` is capped in `H` (`CentralAt.ncard_extremePoints_qpRidge`,
  `Face.ncard_Ioo_eq_two`).
* Step 4, first half: if `R = P_G`, then `H' = F` (`CentralAt.existsUnique_ridge_neighbour`).
  Otherwise the prism-mate lemma in the four-polytope `H` (`f₀ H ≤ 9`,
  `CentralAt.two_mul_ncard_extremePoints_le_of_isFaceOf`; `exists_square_eq_inter_of_prism_of_le`,
  the transfer of `PolytopeSet.exists_square_eq_inter_of_prism`) makes `R ∩ P_G` an uncapped square,
  hence `Q₀ ⊆ R`.
* Step 3: let `P'` be the other ridge of `F'` through `Q₀`
  (`PolytopeSet.exists_prismRidges_of_square`) and `G'` the facet other than `F'` through it, a
  prism neighbour of `π'`. The triangle test
  (`PolytopeSet.triangle_test`, `q_{Q₀} = 4`) gives `F' ∩ H = Q₀`. The four facets through `Q₀` are
  `F, F', H` and one more; both `H'` and `G'` are that one, so `H' = G'`.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Private helpers -/

/-- Two faces of a polytope, one below the other, with the same rank are equal. -/
private theorem eq_of_le_of_rank_eq (hX : PolytopeSet X) {A B : Face X} (hAB : A ≤ B)
    (h : A.rank = B.rank) : A = B :=
  hAB.lt_or_eq.resolve_left fun hlt ↦ by have := Face.rank_strictMono hX hlt; omega

/-- Two members of the same antipodal pair are equal or antipodal as sets. -/
private theorem coe_eq_or_eq_neg {k : ℕ} {G H : {G : Face X // G.rank = k}}
    (h : Quotient.mk (antipodalSetoid X k) G = Quotient.mk _ H) :
    (G.val : Set E) = H.val ∨ (G.val : Set E) = -(H.val : Set E) :=
  Quotient.exact h.symm

/-- The vertices of a face `K ≤ H` are vertices of `H`. -/
private theorem extremePoints_subset_of_le {K H : Face X} (hKH : K ≤ H) :
    extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ (H : Set E) := fun x hx ↦ by
  have hx' := Set.ext_iff.1 K.isFaceOf.extremePoints_eq x |>.1 hx
  exact Set.ext_iff.1 H.isFaceOf.extremePoints_eq x |>.2 ⟨hKH hx'.1, hx'.2⟩

/-- **Prism mate capacity (a)** inside a facet `G` of `X` with at most nine vertices: if the
prism ridge `R ≤ G` has a square capped in `G`, every other prism ridge `K ≤ G` meets `R` in a
square that is not capped in `G`. The transfer of `PolytopeSet.exists_square_eq_inter_of_prism`
to the four-polytope `G`, as in `PolytopeSet.eq_of_prism_of_capped_of_le`. -/
private theorem exists_square_eq_inter_of_prism_of_le (hX : PolytopeSet X) {G R : Face X}
    (hG : G.rank = 5) (h9 : (extremePoints ℝ (G : Set E)).ncard ≤ 9) (hR : R.rank = 4)
    (hRG : R ≤ G) (hRP : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1))
    (hj : ∃ Q : Face X, Q.rank = 3 ∧ (extremePoints ℝ (Q : Set E)).ncard = 4 ∧ Q ≤ R ∧
      ∃ Y : Face X, Y.rank = 4 ∧ Q ≤ Y ∧ Y ≤ G ∧ Y ≠ R ∧
        (extremePoints ℝ (Y : Set E)).ncard = 5)
    {K : Face X} (hK : K.rank = 4) (hKG : K ≤ G)
    (hKP : CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)) (hKR : K ≠ R) :
    ∃ Q : Face X, Q.rank = 3 ∧ (extremePoints ℝ (Q : Set E)).ncard = 4 ∧
      (Q : Set E) = (R : Set E) ∩ K ∧
      ¬ ∃ Y : Face X, Y.rank = 4 ∧ Q ≤ Y ∧ Y ≤ G ∧ Y ≠ R ∧
        (extremePoints ℝ (Y : Set E)).ncard = 5 := by
  have hGP : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (G : Set E)) = 4 :=
    G.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hG
  obtain ⟨R', rfl⟩ := Face.exists_ofFace_eq G R hRG
  obtain ⟨K', rfl⟩ := Face.exists_ofFace_eq G K hKG
  obtain ⟨Q, hQ, hQ4, hQeq, hQc⟩ := hGP.exists_square_eq_inter_of_prism h4 h9 hR hRP (by
    obtain ⟨Q, hQ, hQ4, hQR, Y, hY, hQY, hYG, hYR, hY5⟩ := hj
    obtain ⟨Q', rfl⟩ := Face.exists_ofFace_eq G Q fun x hx ↦ hRG (hQR hx)
    obtain ⟨Y', rfl⟩ := Face.exists_ofFace_eq G Y hYG
    exact ⟨Q', hQ, hQ4, fun x hx ↦ hQR hx, Y', hY, fun x hx ↦ hQY hx,
      fun h ↦ hYR (by rw [h]), hY5⟩) hK hKP (fun h ↦ hKR (by rw [h]))
  refine ⟨G.ofFace Q, hQ, hQ4, hQeq, fun ⟨Y, hY, hQY, hYG, hYR, hY5⟩ ↦ hQc ?_⟩
  obtain ⟨Y', rfl⟩ := Face.exists_ofFace_eq G Y hYG
  exact ⟨Y', hY, fun x hx ↦ hQY hx, fun h ↦ hYR (by rw [h]), hY5⟩

namespace CentralAt

variable [FiniteDimensional ℝ E]

/-! ### Step 1: the payment -/

/-- **Step 1**: at `V = 6`, every nontriangular square orbit `σ` (`q_σ ≥ 4`) is one of the three
common square orbits of the prism-adjacent source pairs `π, π'`, and `q_σ = 4`. Otherwise
`CentralAt.two_mul_finsum_le_polygonDefect` on the common orbits and `σ` gives `V ≥ 8`; and
`q_σ ≥ 5` would give `V ≥ 2 (2 + 2) = 8`. -/
private theorem mem_commonSquares_and_eq_four (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {π π' : AntipodalPairs X 5} (hπ : IsSourcePair π) (hπ' : IsSourcePair π')
    (h : IsPrismAdjacent π π') (hV : polygonDefect X = 6) {σ : AntipodalPairs X 3}
    (hσ : ∃ C, Quotient.mk _ C = σ ∧ (extremePoints ℝ (C.val : Set E)).ncard = 4)
    (h4 : 4 ≤ orbitFacetMult σ) : σ ∈ commonSquares π π' ∧ orbitFacetMult σ = 4 := by
  classical
  have := hX.finite_face
  have : Finite (AntipodalPairs X 3) := Quotient.finite _
  have := Fintype.ofFinite (AntipodalPairs X 3)
  have h3 := ncard_commonSquares_of_isPrismAdjacent hX hfull hc h5 hπ h
  have hT4 : ∀ τ ∈ commonSquares π π', 4 ≤ orbitFacetMult τ := fun τ hτ ↦
    four_le_orbitFacetMult_of_mem_commonSquares hX hfull hc h5 h18 hπ hπ' h.1 hτ
  have hsq : ∀ τ ∈ insert σ (commonSquares π π'),
      ∃ C, Quotient.mk _ C = τ ∧ (extremePoints ℝ (C.val : Set E)).ncard = 4 := by
    rintro τ (rfl | ⟨⟨C, F, hC, -, hC4, -⟩, -⟩)
    · exact hσ
    · exact ⟨C, hC, hC4⟩
  obtain ⟨-, hle⟩ := two_mul_finsum_le_polygonDefect hX hfull hc h5 _ hsq
  have hσT : σ ∈ (insert σ (commonSquares π π')).toFinset := Set.mem_toFinset.2 (mem_insert _ _)
  rw [finsum_mem_eq_toFinset_sum, ← Finset.add_sum_erase _ _ hσT] at hle
  set s := (insert σ (commonSquares π π')).toFinset.erase σ
  have hrest : (s.card : ℤ) ≤ ∑ τ ∈ s, ((orbitFacetMult τ : ℤ) - 3) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun τ hτ ↦ ?_
    rcases Set.mem_toFinset.1 (Finset.mem_of_mem_erase hτ) with rfl | hτ'
    · exact absurd rfl (Finset.ne_of_mem_erase hτ)
    · have := hT4 τ hτ'
      push_cast
      omega
  have hcard : s.card + 1 = (insert σ (commonSquares π π')).ncard := by
    rw [Finset.card_erase_add_one hσT, Set.ncard_eq_toFinset_card']
  by_cases hmem : σ ∈ commonSquares π π'
  · rw [Set.insert_eq_of_mem hmem, h3] at hcard
    refine ⟨hmem, ?_⟩
    omega
  · rw [Set.ncard_insert_of_notMem hmem (Set.toFinite _), h3] at hcard
    omega

omit [FiniteDimensional ℝ E] in
/-- A square `C` of the source `F` whose orbit is common to the pairs of `F` and of `F'` lies in the
ridge `P = F ∩ F'` with six vertices: `C ⊆ F'` gives `C ⊆ F ∩ F' = P`, and `C ⊆ -F'` is impossible,
since then the four vertices of `C` and the six of `P` would be ten distinct vertices of `F`, which
has eight. -/
private theorem le_of_mem_commonSquares (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) {F F' P C : Face X} (hF : F.rank = 5)
    (hF' : F'.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hP : P.rank = 4) (hPF : P ≤ F) (hPF' : P ≤ F') (hP6 : (extremePoints ℝ (P : Set E)).ncard = 6)
    (hF'F : F' ≠ F) (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4)
    (hCF : C ≤ F)
    (hσ : Quotient.mk _ ⟨C, hC⟩ ∈ commonSquares (X := X) (Quotient.mk _ ⟨F, hF⟩)
      (Quotient.mk _ ⟨F', hF'⟩)) : C ≤ P := by
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have hFF' : (F : Set E) ∩ F' = P :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hPF hPF' (by omega) (by omega) hF'F.symm
  obtain ⟨D, F'', hD, hF'', -, hDF''⟩ := hσ.2
  -- `C ⊆ F'` or `C ⊆ -F'`
  have hCF' : (C : Set E) ⊆ F' ∨ (C : Set E) ⊆ -(F' : Set E) := by
    rcases coe_eq_or_eq_neg hD with h₁ | h₁ <;> rcases coe_eq_or_eq_neg hF'' with h₂ | h₂
    · exact Or.inl (by rw [← h₁, ← h₂]; exact hDF'')
    · exact Or.inr (by rw [← h₁, ← h₂]; exact hDF'')
    · refine Or.inr ?_
      rw [← neg_neg (C : Set E), Set.neg_subset_neg]
      change -((⟨C, hC⟩ : {G : Face X // G.rank = 3}).val : Set E) ⊆ _
      rw [← h₁, ← h₂]
      exact hDF''
    · refine Or.inl ?_
      rw [← Set.neg_subset_neg]
      change -((⟨C, hC⟩ : {G : Face X // G.rank = 3}).val : Set E) ⊆
        -((⟨F', hF'⟩ : {G : Face X // G.rank = 5}).val : Set E)
      rw [← h₁, ← h₂]
      exact hDF''
  rcases hCF' with hCF' | hCF'
  · intro x hx
    change x ∈ (P : Set E)
    rw [← hFF']
    exact ⟨hCF hx, hCF' hx⟩
  · exfalso
    have hF'X := F'.coe_ne_of_rank_eq_finrank (hF'.trans hd.symm) (by omega)
    have hdisj : Disjoint (extremePoints ℝ (C : Set E)) (extremePoints ℝ (P : Set E)) :=
      Set.disjoint_left.2 fun x hx hx' ↦ (hc.inter_neg_eq_empty F'.isFaceOf hF'X).subset
        ⟨hPF' (extremePoints_subset hx'), hCF' (extremePoints_subset hx)⟩
    have hfin : ∀ K : Face X, (extremePoints ℝ (K : Set E)).Finite := fun K ↦
      (K.isFaceOf.polytopeSet hX).extremePoints_finite
    have h8 : (extremePoints ℝ (F : Set E)).ncard = 8 :=
      (F.isFaceOf.polytopeSet hX).natCard_rank_eq_one.symm.trans
        (CombEquiv.typeA_faces (F.isFaceOf.polytopeSet hX) hA).1.1
    have hU := ncard_le_ncard (union_subset (extremePoints_subset_of_le hCF)
      (extremePoints_subset_of_le hPF)) (hfin F)
    rw [ncard_union_eq hdisj (hfin C) (hfin P), hC4, hP6, h8] at hU
    omega

/-- **Step 1**, the triangular squares: with `π = {F, -F}`, `π' = {F', -F'}` and `P = F ∩ F'` a
ridge with six vertices, a square `C` of the source `F` not contained in `P` has `q_C = 3`. Its
orbit is not common (`le_of_mem_commonSquares`), so `q_C ≥ 4` is excluded by
`mem_commonSquares_and_eq_four`, and `q_C ≥ 3` holds for every `2`-face. -/
private theorem facetMult_eq_three (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18) {π π' : AntipodalPairs X 5}
    (hπ : IsSourcePair π) (hπ' : IsSourcePair π') (h : IsPrismAdjacent π π')
    (hV : polygonDefect X = 6) {F F' P C : Face X} (hF : F.rank = 5) (hF' : F'.rank = 5)
    (hFπ : Quotient.mk _ ⟨F, hF⟩ = π) (hF'π' : Quotient.mk _ ⟨F', hF'⟩ = π') (hP : P.rank = 4)
    (hPF : P ≤ F) (hPF' : P ≤ F') (hP6 : (extremePoints ℝ (P : Set E)).ncard = 6) (hF'F : F' ≠ F)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hCF : C ≤ F)
    (hCP : ¬ C ≤ P) : facetMult X (C : Set E) = 3 := by
  have hcore : ∀ x : E, ∃ t : ℝ, 0 < t ∧ (0 : E) + t • x ∈ X := by
    simpa using hc.core_zero hX hfull
  have h3 := hX.three_le_natCard_facets_ge_twoFace h5 hcore C hC
  rw [← facetMult_coe] at h3
  by_contra hne
  have h4 : 4 ≤ orbitFacetMult (Quotient.mk _ ⟨C, hC⟩ : AntipodalPairs X 3) := by
    rw [orbitFacetMult_mk hc]
    change 4 ≤ facetMult X (C : Set E)
    omega
  have hmem := (mem_commonSquares_and_eq_four hX hfull hc h5 h18 hπ hπ' h hV
    ⟨⟨C, hC⟩, rfl, hC4⟩ h4).1
  subst hFπ hF'π'
  exact hCP (le_of_mem_commonSquares hX hfull hc h5 hF hF' ((isSourcePair_mk_iff ⟨F, hF⟩).1 hπ)
    hP hPF hPF' hP6 hF'F hC hC4 hCF hmem)

/-! ### Steps 2-4: a residual neighbour -/

/-- **Steps 2-4** of packet rows (e), for a residual neighbour of `π`: if the node of the
facet `H` is a prism neighbour of the source pair `π` other than `π'`, and `R ≤ H ∩ H'` is a ridge
of type `Pr` with `H' ≠ H`, then the node of `H'` is a prism neighbour of `π` or of `π'`. -/
private theorem isPrismAdjacent_or_of_residual (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {π π' : AntipodalPairs X 5} (hπ : IsSourcePair π) (hπ' : IsSourcePair π')
    (h : IsPrismAdjacent π π') (hV : polygonDefect X = 6) {H H' R : Face X} (hH : H.rank = 5)
    (hH' : H'.rank = 5) (hR : R.rank = 4) (hRH : R ≤ H) (hRH' : R ≤ H')
    (hRP : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1)) (hHH' : H' ≠ H)
    (hν : IsPrismAdjacent π (Quotient.mk _ ⟨H, hH⟩))
    (hne : Quotient.mk (antipodalSetoid X 5) ⟨H, hH⟩ ≠ π') :
    IsPrismAdjacent π (Quotient.mk _ ⟨H', hH'⟩) ∨
      IsPrismAdjacent π' (Quotient.mk _ ⟨H', hH'⟩) := by
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have := hX.finite_face
  -- the source `F ∈ π` with `F ∩ H = P_G`, and the source `F' ∈ π'` with `F ∩ F' = P`
  obtain ⟨PG, ⟨F, hF⟩, hPG, hPGH, hPG6, hPGF, hFH, hFπ⟩ :=
    (isPrismAdjacent_mk_iff hX hfull hc h5 hH π).1 hν.symm
  have hA := (isSourcePair_mk_iff ⟨F, hF⟩).1 (hFπ ▸ hπ)
  have hFH' : (F : Set E) ∩ H = PG :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hPGF hPGH (by omega) (by omega) hFH
  obtain ⟨P, ⟨F', hF'⟩, hP, hPF, hP6, hPF', hF'F, hF'π'⟩ :=
    (isPrismAdjacent_mk_iff hX hfull hc h5 hF π').1 (hFπ ▸ h)
  have hA' := (isSourcePair_mk_iff ⟨F', hF'⟩).1 (hF'π' ▸ hπ')
  have hFF' : (F : Set E) ∩ F' = P :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hPF hPF' (by omega) (by omega) hF'F.symm
  have hF'H : F' ≠ H := by
    rintro rfl
    exact hne hF'π'
  have hPPG : P ≠ PG := by
    rintro rfl
    obtain ⟨G, -, hG⟩ := existsUnique_ridge_neighbour hX hfull (by omega) (hF.trans h5.symm)
      (by rw [h5]; omega) hPF
    exact hF'H ((hG F' ⟨hF'.trans h5.symm, hPF', hF'F⟩).trans
      (hG H ⟨hH.trans h5.symm, hPGH, hFH.symm⟩).symm)
  -- Step 1: the square `Q₀ = P ∩ P_G` has `q = 4`
  obtain ⟨Q0, hQ0, hQ04, hQ0eq, -⟩ :=
    hX.exists_square_eq_inter_of_typeA hF hA hP hPG hPF hPGF hP6 hPG6 hPPG
  have hQ0P : Q0 ≤ P := fun x hx ↦ (show x ∈ (P : Set E) ∩ PG by rw [← hQ0eq]; exact hx).1
  have hQ0PG : Q0 ≤ PG := fun x hx ↦ (show x ∈ (P : Set E) ∩ PG by rw [← hQ0eq]; exact hx).2
  have hq0 : facetMult X (Q0 : Set E) = 4 := by
    have hmem : Quotient.mk _ ⟨Q0, hQ0⟩ ∈ commonSquares π π' :=
      ⟨⟨⟨Q0, hQ0⟩, ⟨F, hF⟩, rfl, hFπ, hQ04, hQ0P.trans hPF⟩,
        ⟨⟨Q0, hQ0⟩, ⟨F', hF'⟩, rfl, hF'π', hQ04, hQ0P.trans hPF'⟩⟩
    have e : orbitFacetMult (Quotient.mk _ ⟨Q0, hQ0⟩ : AntipodalPairs X 3) =
        facetMult X (Q0 : Set E) := orbitFacetMult_mk hc ⟨Q0, hQ0⟩
    rw [← e]
    exact (mem_commonSquares_and_eq_four hX hfull hc h5 h18 hπ hπ' h hV ⟨⟨Q0, hQ0⟩, rfl, hQ04⟩
      (four_le_orbitFacetMult_of_mem_commonSquares hX hfull hc h5 h18 hπ hπ' h.1 hmem)).2
  -- Step 2: every square of `P_G` other than `Q₀` is capped in `H`
  have hcap : ∀ C : Face X, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 4 → C ≤ PG →
      C ≠ Q0 → ∃ Y : Face X, Y.rank = 4 ∧ C ≤ Y ∧ Y ≤ H ∧ Y ≠ PG ∧
        (extremePoints ℝ (Y : Set E)).ncard = 5 := by
    intro C hC hC4 hCPG hCQ0
    have hCP : ¬ C ≤ P := fun hCP ↦ hCQ0 (eq_of_le_of_rank_eq hX
      (fun x hx ↦ show x ∈ (Q0 : Set E) by rw [hQ0eq]; exact ⟨hCP hx, hCPG hx⟩) (by rw [hC, hQ0]))
    have hq := facetMult_eq_three hX hfull hc h5 h18 hπ hπ' h hV hF hF' hFπ hF'π' hP hPF hPF' hP6
      hF'F hC hC4 (hCPG.trans hPGF) hCP
    obtain ⟨hcard, hmid⟩ := Face.ncard_Ioo_eq_two hX (hCPG.trans hPGH) (by rw [hH, hC])
    obtain ⟨Y, hY, hYPG⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < (Ioo C H).ncard) PG
    have hYr := hmid Y hY
    have hYF : ¬ Y ≤ F := fun hYF ↦ hYPG (eq_of_le_of_rank_eq hX
      (fun x hx ↦ show x ∈ (PG : Set E) by rw [← hFH']; exact ⟨hYF hx, hY.2.le hx⟩) (by omega))
    exact ⟨Y, by omega, hY.1.le, hY.2.le, hYPG, ncard_extremePoints_qpRidge hX hfull hc h5 h18 hF
      hA hC hC4 (hCPG.trans hPGF) hq (by omega) hY.1.le hYF⟩
  -- Step 4, `R = P_G`: then `H'` is `F`, whose node is `π`
  by_cases hRPG : R = PG
  · subst hRPG
    obtain ⟨G, -, hG⟩ := existsUnique_ridge_neighbour hX hfull (by omega) (hH.trans h5.symm)
      (by rw [h5]; omega) hRH
    have hH'F : H' = F := (hG H' ⟨hH'.trans h5.symm, hRH', hHH'⟩).trans
      (hG F ⟨hF.trans h5.symm, hPGF, hFH⟩).symm
    subst hH'F
    rw [← hFπ] at h
    exact Or.inr h.symm
  -- Step 4, `R ≠ P_G`: the prism-mate lemma in `H` gives `Q₀ ≤ R`
  have hHX := H.coe_ne_of_rank_eq_finrank (hH.trans hd.symm) (by omega)
  have h9 : (extremePoints ℝ (H : Set E)).ncard ≤ 9 := by
    have : 2 * (extremePoints ℝ (H : Set E)).ncard ≤ (extremePoints ℝ X).ncard :=
      two_mul_ncard_extremePoints_le_of_isFaceOf hX hc H.isFaceOf hHX
    omega
  have hPGP := hX.combEquiv_prism_of_le_typeA hA hPG hPGF hPG6
  have hj : ∃ Q : Face X, Q.rank = 3 ∧ (extremePoints ℝ (Q : Set E)).ncard = 4 ∧ Q ≤ PG ∧
      ∃ Y : Face X, Y.rank = 4 ∧ Q ≤ Y ∧ Y ≤ H ∧ Y ≠ PG ∧
        (extremePoints ℝ (Y : Set E)).ncard = 5 := by
    obtain ⟨Q0', hQ0'⟩ := Face.exists_ofFace_eq PG Q0 hQ0PG
    set S := {C : Face (PG : Set E) | C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4}
    have h3 : S.ncard = 3 := by
      rw [← Nat.card_coe_set_eq]
      exact (CombEquiv.prism_faces (PG.isFaceOf.polytopeSet hX) hPGP).2.2.2.2.2.1
    obtain ⟨C, ⟨hC, hC4⟩, hCQ⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < S.ncard) Q0'
    have hCPG : PG.ofFace C ≤ PG := fun x hx ↦ C.isFaceOf.isExtreme.subset hx
    exact ⟨PG.ofFace C, hC, hC4, hCPG, hcap _ hC hC4 hCPG fun e ↦
      hCQ (Face.ofFace_injective PG (e.trans hQ0'.symm))⟩
  obtain ⟨Q, hQ, hQ4, hQeq, hQc⟩ :=
    exists_square_eq_inter_of_prism_of_le hX hH h9 hPG hPGH hPGP hj hR hRH hRP hRPG
  have hQQ0 : Q = Q0 := by
    by_contra hQQ0
    exact hQc (hcap Q hQ hQ4
      (fun x hx ↦ (show x ∈ (PG : Set E) ∩ R by rw [← hQeq]; exact hx).1) hQQ0)
  subst hQQ0
  have hQR : Q ≤ R := fun x hx ↦ (show x ∈ (PG : Set E) ∩ R by rw [← hQeq]; exact hx).2
  -- Step 3: the other ridge `P'` of `F'` through `Q₀`, and the facet `G'` across it
  obtain ⟨P₁, P₂, hP₁₂, hP₁, hP₂, hQP₁, hQP₂, hP₁F', hP₂F', hP₁6, hP₂6, -, -, huniq⟩ :=
    hX.exists_prismRidges_of_square hF' hA' hQ0 hQ04 (hQ0P.trans hPF')
  obtain ⟨P', hP', hQP', hP'F', hP'6, hP'P⟩ : ∃ P' : Face X, P'.rank = 4 ∧ Q ≤ P' ∧ P' ≤ F' ∧
      (extremePoints ℝ (P' : Set E)).ncard = 6 ∧ P' ≠ P := by
    rcases huniq P hP hQ0P hPF' with rfl | rfl
    · exact ⟨P₂, hP₂, hQP₂, hP₂F', hP₂6, hP₁₂.symm⟩
    · exact ⟨P₁, hP₁, hQP₁, hP₁F', hP₁6, hP₁₂⟩
  obtain ⟨G', ⟨hG', hP'G', hG'F'⟩, -⟩ := existsUnique_ridge_neighbour hX hfull (by omega)
    (hF'.trans h5.symm) (by rw [h5]; omega) hP'F'
  have hG'5 : G'.rank = 5 := hG'.trans h5
  have hadj : IsPrismAdjacent π' (Quotient.mk _ ⟨G', hG'5⟩) := hF'π' ▸
    (isPrismAdjacent_mk_iff hX hfull hc h5 hF' _).2
      ⟨P', ⟨G', hG'5⟩, hP', hP'F', hP'6, hP'G', hG'F', rfl⟩
  -- the triangle test at `Q₀`: `q_{Q₀} = 4 ≠ 3` gives `F' ∩ H = Q₀`
  have hF'H' : (F' : Set E) ∩ H = Q := by
    have ht := hX.triangle_test hd (C := Q) (by omega) hF (hQ0P.trans hPF) (P := P) (P' := PG)
      (by omega) (by omega) hPPG hQ0P hQ0PG hPF hPGF hF' hH hPF' hPGH hF'F hFH.symm
    rw [← facetMult_coe, hq0] at ht
    by_contra hne
    exact absurd (ht.2 hne) (by norm_num)
  have hrk : ∀ K : Face X, K.rank = 4 → K ≤ F' → K ≤ H → False := fun K hK hKF' hKH ↦ by
    have := (Face.rank_strictMono hX).monotone (show K ≤ Q from fun x hx ↦
      show x ∈ (Q : Set E) by rw [← hF'H']; exact ⟨hKF' hx, hKH hx⟩)
    omega
  -- the four facets through `Q₀` are `F, F', H` and one more, which is both `H'` and `G'`
  have hH'F : H' ≠ F := by
    rintro rfl
    exact hRPG (eq_of_le_of_rank_eq hX
      (fun x hx ↦ show x ∈ (PG : Set E) by rw [← hFH']; exact ⟨hRH' hx, hRH hx⟩) (by rw [hR, hPG]))
  have hH'F' : H' ≠ F' := by
    rintro rfl
    exact hrk R hR hRH' hRH
  have hG'F : G' ≠ F := by
    rintro rfl
    exact hP'P (eq_of_le_of_rank_eq hX
      (fun x hx ↦ show x ∈ (P : Set E) by rw [← hFF']; exact ⟨hP'G' hx, hP'F' hx⟩)
      (by rw [hP', hP]))
  have hG'H : G' ≠ H := by
    rintro rfl
    exact hrk P' hP' hP'F' hP'G'
  have hfacets : {K : Face X | Q ≤ K ∧ K.rank = 5}.ncard = 4 := by
    rw [← hq0, facetMult_coe, ← Nat.card_coe_set_eq]
    rfl
  have hsub : ({F, F', H} : Set (Face X)) ⊆ {K | Q ≤ K ∧ K.rank = 5} := by
    rintro K (rfl | rfl | rfl)
    · exact ⟨hQ0P.trans hPF, hF⟩
    · exact ⟨hQ0P.trans hPF', hF'⟩
    · exact ⟨hQ0PG.trans hPGH, hH⟩
  have h3 : ({F, F', H} : Set (Face X)).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨F, F', H, hF'F.symm, hFH, hF'H, rfl⟩
  have h1 : ({K : Face X | Q ≤ K ∧ K.rank = 5} \ {F, F', H}).ncard = 1 := by
    rw [Set.ncard_sdiff hsub (Set.toFinite _), hfacets, h3]
  obtain ⟨K, hK⟩ := Set.ncard_eq_one.1 h1
  have hH'K : H' ∈ ({K} : Set (Face X)) := hK ▸ ⟨⟨hQR.trans hRH', hH'⟩, by
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨hH'F, hH'F', hHH'⟩⟩
  have hG'K : G' ∈ ({K} : Set (Face X)) := hK ▸ ⟨⟨hQP'.trans hP'G', hG'5⟩, by
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨hG'F, hG'F', hG'H⟩⟩
  have hH'G' : H' = G' := (mem_singleton_iff.1 hH'K).trans (mem_singleton_iff.1 hG'K).symm
  subst hH'G'
  exact Or.inr hadj

/-! ### Packet rows (e) -/

/-- **Packet rows (e)**, the closure: let
`π, π'` be prism-adjacent source pairs of `X` and `V = 6`. If `H, H'` are facets, `R ≤ H ∩ H'` is a
ridge of type `Pr = Δ₂ × Δ₁` and the node of `H` lies in `Nb(π) ∪ Nb(π')`, then so does the node of
`H'`. If the node of `H` is `π` or `π'`, the node of `H'` is a prism neighbour of it through `R`,
which has six vertices (`CombEquiv.prism_faces`, `CentralAt.isPrismAdjacent_mk_iff`); otherwise
Steps 2-4 apply (`isPrismAdjacent_or_of_residual`), with `π, π'` exchanged if the node of `H` is a
residual neighbour of `π'`. -/
theorem mem_prismNeighbours_of_polygonDefect_eq_six (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {π π' : AntipodalPairs X 5} (hπ : IsSourcePair π) (hπ' : IsSourcePair π')
    (h : IsPrismAdjacent π π') (hV : polygonDefect X = 6) {H H' R : Face X} (hH : H.rank = 5)
    (hH' : H'.rank = 5) (hR : R.rank = 4) (hRH : R ≤ H) (hRH' : R ≤ H')
    (hRP : CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1))
    (hmem : Quotient.mk (antipodalSetoid X 5) ⟨H, hH⟩ ∈
      {ν | IsPrismAdjacent π ν} ∪ {ν | IsPrismAdjacent π' ν}) :
    Quotient.mk (antipodalSetoid X 5) ⟨H', hH'⟩ ∈
      {ν | IsPrismAdjacent π ν} ∪ {ν | IsPrismAdjacent π' ν} := by
  by_cases hHH' : H' = H
  · subst hHH'
    exact hmem
  have hR6 := (CombEquiv.prism_faces (R.isFaceOf.polytopeSet hX) hRP).2.1
  -- through `R`, the node of `H'` is a prism neighbour of the node of `H`
  have hadj : IsPrismAdjacent (Quotient.mk _ ⟨H, hH⟩) (Quotient.mk _ ⟨H', hH'⟩) :=
    (isPrismAdjacent_mk_iff hX hfull hc h5 hH _).2 ⟨R, ⟨H', hH'⟩, hR, hRH, hR6, hRH', hHH', rfl⟩
  rcases hmem with hν | hν
  · by_cases hHπ' : Quotient.mk (antipodalSetoid X 5) ⟨H, hH⟩ = π'
    · exact Or.inr (hHπ' ▸ hadj)
    · exact isPrismAdjacent_or_of_residual hX hfull hc h5 h18 hπ hπ' h hV hH hH' hR hRH hRH' hRP
        hHH' hν hHπ'
  · by_cases hHπ : Quotient.mk (antipodalSetoid X 5) ⟨H, hH⟩ = π
    · exact Or.inl (hHπ ▸ hadj)
    · exact (isPrismAdjacent_or_of_residual hX hfull hc h5 h18 hπ' hπ h.symm hV hH hH' hR hRH
        hRH' hRP hHH' hν hHπ).symm

end CentralAt

end KalaiD5
