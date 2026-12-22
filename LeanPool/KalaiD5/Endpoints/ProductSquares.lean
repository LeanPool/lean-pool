/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.TypeDSquares
public import LeanPool.KalaiD5.LocalGeometry.TypeARidges
public import LeanPool.KalaiD5.Endpoints.ProductCap
public import LeanPool.KalaiD5.Endpoints.NontriangularOrbits
public import LeanPool.KalaiD5.Geometry.HyperplaneSection.FacetBound
public import LeanPool.KalaiD5.Geometry.PolygonLink2
public import LeanPool.KalaiD5.LocalGeometry.SmallPieces

/-!
# Simple neighbours of a facet of type `D` force nontriangular squares

Let `X` be a full-dimensional polytope in a five-dimensional space, centred at `0` and centrally
symmetric, with at most `20` vertices, and `F` a facet of `X` of type `D = Δ₂ × Δ₂`. A *square* is
a face of rank `3` with four vertices; it is *triangular* if exactly three facets contain it
(`facetMult X C = 3`).

* `simpleRidgeCount F` is `t(F)`: the number of faces `R` of rank `4` below `F` whose neighbour
  across `R` (the unique other facet through `R`, `CentralAt.existsUnique_ridge_neighbour`) is
  simple (charge `0`).
* (a) `CentralAt.exists_nontriangular_square_of_simple_neighbour`: if the neighbour `G` of `F`
  across the ridge `R` is simple, some square of `F` contained in `R` is nontriangular.
* (b) `CentralAt.simpleRidgeCount_le_two_mul_natCard_nontriangular`: `t(F) ≤ 2 N(F)`, where `N(F)`
  counts the nontriangular squares of `F`.

Proof of (a). Write `f₀ K` for the number of vertices of `K`.
Step 1 (`vertex_budget`): `f₀(F) + f₀(K) ≤ f₀(F ∩ K) + f₀(F ∩ -K) + 10` for faces `F, K ≠ X`,
by signed intersections (c) with at most ten antipodal representatives.
Step 2 (`simple_neighbour`): `G` has type `S`, `A` or `D` (small pieces (a), since
`2 f₀(G) ≤ 20`); `S` is excluded since `G` strictly contains `R`, with six vertices. So
`f₀(G) ≤ 9`, and every ridge `Y ≤ G` containing a square has six vertices
(type A ridges (b), product type faces (c)).
Steps 3 and 4 (`exists_of_triangular`): for a triangular square `C ≤ R` of `F`, let `R'` be the
second ridge of `F` through `C` (the diamond property) and `G'` the neighbour across `R'`. By the
triangle test `Y = G ∩ G'` is a ridge; `F ∩ Y = R ∩ R' = C`. The vertices `w` of `F ∩ -Y` lie in
`F` but not in `R ∪ R'` (else `G` or `G'` would contain `w, -w`), and `R ∪ R'` has `8` of the `9`
vertices of `F`, so `f₀(F ∩ -Y) ≤ 1`; Step 1 with `f₀(Y) = 6` gives `F ∩ -Y = {w}`, and then `Y` has
a vertex `x` with `x, -x ∉ F`. Put `z = -w ∈ G`.
Step 5: the three squares `C₁, C₂, C₃` of `F` in `R` (type D squares (a)), if all triangular,
give pairwise different `z₁, z₂, z₃` by type D squares (b) (`ne_of_typeD`). With the six
vertices of `R` and `x₁`, `G` would have ten vertices.

Proof of (b): choose for every ridge `R` counted by `t(F)` a nontriangular square `C_R ≤ R`
by (a). A square of `F` lies in exactly two ridges of `F` (`Face.ncard_Ioo_eq_two`), so every fibre
of `R ↦ C_R` has at most two elements (`Finset.card_le_mul_card_image_of_maps_to`).

No hypothesis is a count of squares, a facet multiplicity or an incidence certificate.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- **`t(F)` of D squares**: the number of faces `R` of rank `4` below the face `F` such
that every facet `G ≠ F` through `R` is simple (charge `0`). For a facet `F` of a full-dimensional
polytope there is exactly one such `G` (`CentralAt.existsUnique_ridge_neighbour`), the neighbour
of `F` across `R`, so this counts the ridges of `F` whose neighbour is simple. -/
noncomputable def simpleRidgeCount (F : Face X) : ℕ :=
  Nat.card {R : Face X // R.rank = 4 ∧ R ≤ F ∧
    ∀ G : Face X, G.rank = 5 → R ≤ G → G ≠ F → charge (G : Set E) = 0}

/-- The vertices of a face `K` of `X` are the vertices of `X` in `K` (faces below a face (a)). -/
private theorem extremePoints_face_eq (K : Face X) :
    extremePoints ℝ (K : Set E) = (K : Set E) ∩ extremePoints ℝ X :=
  K.isFaceOf.extremePoints_eq

/-! ### Step 1: the vertex budget -/

/-- Antipodal representatives of a polytope with at most `20` vertices have at most `10`
indices (as the private `IsAntipodalReps.card_le_ten` of `KalaiD5.Endpoints.ProductCap`). -/
private theorem IsAntipodalReps.fintypeCard_le_ten {ι : Type*} [Fintype ι] {v : ι → E}
    (h : IsAntipodalReps X v) (h20 : (extremePoints ℝ X).ncard ≤ 20) :
    Fintype.card ι ≤ 10 := by
  have hf : (range v).Finite := finite_range v
  rw [h.extremePoints_eq, ncard_union_eq h.disjoint hf hf.neg, ncard_neg,
    ncard_range_of_injective h.injective, Nat.card_eq_fintype_card] at h20
  omega

/-- Step 1 of D squares: for faces `F, K ≠ X` of a polytope with at most `20` vertices,
`f₀(F) + f₀(K) ≤ f₀(F ∩ K) + f₀(F ∩ -K) + 10` (signed intersections (c)). -/
private theorem vertex_budget [FiniteDimensional ℝ E] (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h20 : (extremePoints ℝ X).ncard ≤ 20)
    {F K : Face X} (hFX : (F : Set E) ≠ X) (hKX : (K : Set E) ≠ X) :
    (extremePoints ℝ (F : Set E)).ncard + (extremePoints ℝ (K : Set E)).ncard ≤
      (extremePoints ℝ ((F : Set E) ∩ K)).ncard +
        (extremePoints ℝ ((F : Set E) ∩ -(K : Set E))).ncard + 10 := by
  classical
  have hX0 : X ≠ {0} := by
    rintro rfl
    have h10 := hc.two_mul_finrank_le_ncard_extremePoints hX hfull
    rw [extremePoints_singleton, ncard_singleton] at h10
    omega
  obtain ⟨S, hSfin, hS⟩ := hc.exists_isAntipodalReps hX hX0
  have : Fintype S := hSfin.fintype
  have hι := hS.fintypeCard_le_ten h20
  have hcount := hS.ncard_inter_add_ncard_inter_neg hc hFX hKX
  omega

/-! ### Step 2: a simple neighbour -/

/-- Step 2 of D squares: a simple facet `G` of `X` strictly containing a face `R` with six
vertices has at most `9` vertices, and every face `Y ≤ G` of rank `4` containing a square has six
vertices. `G` has type `S`, `A` or `D` (`PolytopeSet.combEquiv_of_charge_eq_zero`, with
`2 f₀(G) ≤ f₀(X) ≤ 20`), and `S` has only `5` vertices. -/
private theorem simple_neighbour [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ X).ncard ≤ 20) {G R : Face X} (hG : G.rank = 5)
    (hu : charge (G : Set E) = 0) (hRG : R < G)
    (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6) :
    (extremePoints ℝ (G : Set E)).ncard ≤ 9 ∧
      ∀ C Y : Face X, C.rank = 3 → (extremePoints ℝ (C : Set E)).ncard = 4 → C ≤ Y →
        Y.rank = 4 → Y ≤ G → (extremePoints ℝ (Y : Set E)).ncard = 6 := by
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have hGX := G.coe_ne_of_rank_eq_finrank (hG.trans hd.symm) (by omega)
  have h2G : 2 * (extremePoints ℝ (G : Set E)).ncard ≤ (extremePoints ℝ X).ncard :=
    hc.two_mul_ncard_extremePoints_le_of_isFaceOf hX G.isFaceOf hGX
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (G : Set E)) = 4 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one G (k := 4) hG
  have h7 := ncard_lt_ncard (Face.extremePoints_ssubset_of_lt hX hRG) hGp.extremePoints_finite
  rcases hGp.combEquiv_of_charge_eq_zero h4 hu (by omega) with hS | hA | hD
  · have := (CombEquiv.signature_simplex hGp h4 hS).1
    omega
  · refine ⟨by rw [(CombEquiv.signature_typeA hGp h4 hA).1]; omega,
      fun C Y hC hC4 hCY hY hYG ↦ ?_⟩
    exact (CombEquiv.typeA_ridges hGp hA).2.2.1
      ⟨C, C.isFaceOf.of_subset G.isFaceOf (hCY.trans hYG)⟩
      ⟨Y, Y.isFaceOf.of_subset G.isFaceOf hYG⟩ hC hC4 hCY hY
  · refine ⟨by rw [(CombEquiv.signature_typeD hGp h4 hD).1], fun C Y hC hC4 hCY hY hYG ↦ ?_⟩
    exact (CombEquiv.typeD_faces hGp hD).2.1 ⟨Y, Y.isFaceOf.of_subset G.isFaceOf hYG⟩ hY

/-! ### Steps 3 and 4: a triangular square -/

/-- Steps 3 and 4 of D squares: let `C ≤ R` be a triangular square of the facet `F` of
type `D`, `R ≤ G` with `G ≠ F` a facet whose ridges through `C` have at least six vertices. Then
the second ridge `R'` of `F` through `C` satisfies `R ∩ R' = C`, and `G` contains a vertex `z`
with `-z ∈ F \ R'` and a vertex `x` with `x, -x ∉ F`. -/
private theorem exists_of_triangular [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ X).ncard ≤ 20) {F : Face X} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2))
    {R G C : Face X} (hR : R.rank = 4) (hRF : R ≤ F) (hG : G.rank = 5) (hRG : R ≤ G)
    (hGF : G ≠ F)
    (hY6 : ∀ Y : Face X, Y.rank = 4 → C ≤ Y → Y ≤ G → 6 ≤ (extremePoints ℝ (Y : Set E)).ncard)
    (hC : C.rank = 3) (hCR : C ≤ R) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4)
    (hq : facetMult X (C : Set E) = 3) :
    ∃ R' : Face X, R'.rank = 4 ∧ R' ≤ F ∧ R' ≠ R ∧ (R : Set E) ∩ R' = C ∧
      ∃ z ∈ extremePoints ℝ X, z ∈ (G : Set E) ∧ -z ∈ (F : Set E) ∧ -z ∉ (R' : Set E) ∧
        ∃ x ∈ extremePoints ℝ X, x ∈ (G : Set E) ∧ x ∉ (F : Set E) ∧ -x ∉ (F : Set E) := by
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have hFX := F.coe_ne_of_rank_eq_finrank (hF.trans hd.symm) (by omega)
  have hGX := G.coe_ne_of_rank_eq_finrank (hG.trans hd.symm) (by omega)
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  obtain ⟨h9, -, h6, -⟩ := hX.ridges_of_combEquiv_D hD
  -- Step 3: the second ridge `R'` of `F` through `C`, and the neighbour `G'` across it
  obtain ⟨hIoo, hmid⟩ := Face.ncard_Ioo_eq_two hX (hCR.trans hRF) (by rw [hF, hC])
  obtain ⟨R', hR'mem, hR'R⟩ := exists_ne_of_one_lt_ncard (s := Ioo C F) (by omega) R
  have hR' : R'.rank = 4 := by rw [hmid R' hR'mem, hC]
  have hCR' : C ≤ R' := hR'mem.1.le
  have hR'F : R' ≤ F := hR'mem.2.le
  have hRR' : (R : Set E) ∩ R' = C :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hCR hCR' (by rw [hR, hC]) (by rw [hR', hC])
      hR'R.symm
  obtain ⟨G', ⟨hG'5, hR'G', hG'F⟩, -⟩ := CentralAt.existsUnique_ridge_neighbour hX hfull
    (by omega) (hF.trans h5.symm) (by rw [hR', h5]) hR'F
  have hG' : G'.rank = 5 := hG'5.trans h5
  have hG'X := G'.coe_ne_of_rank_eq_finrank (hG'.trans hd.symm) (by omega)
  have hFG : (F : Set E) ∩ G = R :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hRF hRG (by rw [hF, hR]) (by rw [hG, hR]) hGF.symm
  have hFG' : (F : Set E) ∩ G' = R' :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hR'F hR'G' (by rw [hF, hR']) (by rw [hG', hR'])
      hG'F.symm
  -- Step 4: the triangle test gives the ridge `Y = G ∩ G'` through `C`
  have hq3 : Nat.card {H : Face X // C ≤ H ∧ H.rank = 5} = 3 := (facetMult_coe C).symm.trans hq
  obtain ⟨Y, hY, hYeq, -⟩ := hX.exists_qpRidge_of_natCard_facets_eq_three hd (by rw [hC]) hF
    (hCR.trans hRF) (by rw [hR]) (by rw [hR']) hR'R.symm hCR hCR' hRF hR'F hG hG' hRG hR'G' hGF
    hG'F hq3
  have hYG : Y ≤ G := by
    change (Y : Set E) ⊆ G
    rw [hYeq]
    exact inter_subset_left
  have hYG' : (Y : Set E) ⊆ G' := by
    rw [hYeq]
    exact inter_subset_right
  have hCY : C ≤ Y := by
    change (C : Set E) ⊆ Y
    rw [hYeq]
    exact subset_inter (hCR.trans hRG) (hCR'.trans hR'G')
  have hY6' := hY6 Y (by omega) hCY hYG
  have hFY : (F : Set E) ∩ Y = C := by
    rw [hYeq, ← hRR', ← hFG, ← hFG']
    ext y
    simp only [mem_inter_iff]
    tauto
  have hYX : (Y : Set E) ≠ X := fun h ↦
    hGX (Subset.antisymm G.isFaceOf.isExtreme.subset fun x hx ↦
      hYG (show x ∈ (Y : Set E) by rw [h]; exact hx))
  have hbud := vertex_budget hX hfull hc h5 h20 hFX hYX
  rw [hFY, hC4, h9] at hbud
  -- the vertices `w` of `F ∩ -Y` are vertices of `F` outside `R ∪ R'`
  set T := extremePoints ℝ ((F : Set E) ∩ -(Y : Set E)) with hT
  have hTX : T = ((F : Set E) ∩ -(Y : Set E)) ∩ extremePoints ℝ X :=
    (hc.isFaceOf_inter_neg F Y).extremePoints_eq
  have hTF : T ⊆ extremePoints ℝ (F : Set E) := by
    rw [hTX, extremePoints_face_eq F]
    exact fun w hw ↦ ⟨hw.1.1, hw.2⟩
  have hTR : ∀ w ∈ T, w ∉ (R : Set E) ∧ w ∉ (R' : Set E) := by
    intro w hw
    rw [hTX] at hw
    have hwY : -w ∈ (Y : Set E) := mem_neg.1 hw.1.2
    exact ⟨fun hwR ↦ hGX (hc.eq_of_mem_of_neg_mem G.isFaceOf (hRG hwR) (hYG hwY)),
      fun hwR' ↦ hG'X (hc.eq_of_mem_of_neg_mem G'.isFaceOf (hR'G' hwR') (hYG' hwY))⟩
  have hsubF : ∀ K : Face X, K ≤ F → extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ (F : Set E) :=
    fun K hK ↦ (K.isFaceOf.of_subset F.isFaceOf hK).isExtreme.extremePoints_subset_extremePoints
  have hfin : ∀ K : Face X, (extremePoints ℝ (K : Set E)).Finite := fun K ↦
    (K.isFaceOf.polytopeSet hX).extremePoints_finite
  have hU : (extremePoints ℝ (R : Set E) ∪ extremePoints ℝ (R' : Set E)).ncard = 8 := by
    have h := ncard_union_add_ncard_inter (extremePoints ℝ (R : Set E))
      (extremePoints ℝ (R' : Set E)) (hfin R) (hfin R')
    rw [Face.extremePoints_inter_eq_of_rank_eq_add_one hX hCR hCR' (by rw [hR, hC])
      (by rw [hR', hC]) hR'R.symm, hC4, h6 R hR hRF, h6 R' hR' hR'F] at h
    omega
  have hT1 : T.ncard ≤ 1 := by
    have hdisj : Disjoint T (extremePoints ℝ (R : Set E) ∪ extremePoints ℝ (R' : Set E)) :=
      Set.disjoint_left.2 fun w hw hw' ↦ by
        rcases hw' with h | h
        · exact (hTR w hw).1 (extremePoints_subset h)
        · exact (hTR w hw).2 (extremePoints_subset h)
    have hle := ncard_le_ncard (union_subset hTF (union_subset (hsubF R hRF) (hsubF R' hR'F)))
      hFp.extremePoints_finite
    rw [ncard_union_eq hdisj (hFp.extremePoints_finite.subset hTF) ((hfin R).union (hfin R')),
      hU, h9] at hle
    omega
  obtain ⟨w, hw⟩ := ncard_eq_one.1 (show T.ncard = 1 by omega)
  have hwT : w ∈ T := by rw [hw]; exact mem_singleton w
  have hw' := hwT
  rw [hTX] at hw'
  have hzV : -w ∈ extremePoints ℝ X := by
    rw [← hc.neg_extremePoints, mem_neg, neg_neg]
    exact hw'.2
  refine ⟨R', hR', hR'F, hR'R, hRR', -w, hzV, hYG (mem_neg.1 hw'.1.2),
    by rw [neg_neg]; exact hw'.1.1, by rw [neg_neg]; exact (hTR w hwT).2, ?_⟩
  -- a vertex of `Y` outside `F ∪ -F`
  by_contra! hno
  have hYsub : extremePoints ℝ (Y : Set E) ⊆ insert (-w) (extremePoints ℝ (C : Set E)) := by
    intro v hv
    rw [extremePoints_face_eq Y] at hv
    rw [mem_insert_iff]
    by_cases hvF : v ∈ (F : Set E)
    · right
      rw [extremePoints_face_eq C, ← hFY]
      exact ⟨⟨hvF, hv.1⟩, hv.2⟩
    · left
      have hv' : -v ∈ T := by
        rw [hTX]
        refine ⟨⟨hno v hv.2 (hYG hv.1) hvF, by rw [mem_neg, neg_neg]; exact hv.1⟩, ?_⟩
        rw [← hc.neg_extremePoints, mem_neg, neg_neg]
        exact hv.2
      rw [hw, mem_singleton_iff] at hv'
      exact neg_eq_iff_eq_neg.1 hv'
  have := (ncard_le_ncard hYsub ((hfin C).insert _)).trans (ncard_insert_le _ _)
  omega

/-! ### Step 5: the three squares of a ridge -/

/-- Step 5 of D squares, through type D squares (b) on the polytope `F`: let
`R₁, R₂ ≠ R` be ridges of the facet `F` of type `D` with `R ∩ R₁ = C₁` and `R ∩ R₂ = C₂` two
different squares. A vertex `w₁` of `F` outside `R₁` lies in `R₂`, so it differs from every
`w₂ ∉ R₂`. -/
private theorem ne_of_typeD (hX : PolytopeSet X) {F : Face X}
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2))
    {R R₁ R₂ C₁ C₂ : Face X} (hR : R.rank = 4) (hRF : R ≤ F) (hR₁ : R₁.rank = 4)
    (hR₁F : R₁ ≤ F) (hR₂ : R₂.rank = 4) (hR₂F : R₂ ≤ F) (hR₁R : R₁ ≠ R) (hR₂R : R₂ ≠ R)
    (hC₁ : C₁.rank = 3) (hC₂ : C₂.rank = 3) (hC₁4 : (extremePoints ℝ (C₁ : Set E)).ncard = 4)
    (hC₂4 : (extremePoints ℝ (C₂ : Set E)).ncard = 4) (h₁ : (R : Set E) ∩ R₁ = C₁)
    (h₂ : (R : Set E) ∩ R₂ = C₂) (hC : C₁ ≠ C₂) {w₁ w₂ : E} (hw₁ : w₁ ∈ extremePoints ℝ X)
    (hw₁F : w₁ ∈ (F : Set E)) (hw₁R : w₁ ∉ (R₁ : Set E)) (hw₂R : w₂ ∉ (R₂ : Set E)) :
    w₁ ≠ w₂ := by
  rintro rfl
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have hR₁₂ : R₁ ≠ R₂ := by
    rintro rfl
    exact hC (SetLike.coe_injective (h₁.symm.trans h₂))
  have hne : ∀ {A B : Face X} (hA : A ≤ F) (hB : B ≤ F), A ≠ B →
      (⟨A, A.isFaceOf.of_subset F.isFaceOf hA⟩ : Face (F : Set E)) ≠
        ⟨B, B.isFaceOf.of_subset F.isFaceOf hB⟩ := fun _ _ h e ↦
    h (SetLike.coe_injective (congrArg (fun K : Face (F : Set E) ↦ (K : Set E)) e))
  have hC₁R : C₁ ≤ R := fun _ hx ↦ (h₁.ge hx).1
  have hC₁R₁ : C₁ ≤ R₁ := fun _ hx ↦ (h₁.ge hx).2
  have hC₂R : C₂ ≤ R := fun _ hx ↦ (h₂.ge hx).1
  have hC₂R₂ : C₂ ≤ R₂ := fun _ hx ↦ (h₂.ge hx).2
  have hw : w₁ ∈ extremePoints ℝ (F : Set E) := by
    rw [extremePoints_face_eq F]
    exact ⟨hw₁F, hw₁⟩
  rcases (CombEquiv.typeD_squares hFp hD).2 ⟨R, R.isFaceOf.of_subset F.isFaceOf hRF⟩
      ⟨R₁, R₁.isFaceOf.of_subset F.isFaceOf hR₁F⟩ ⟨R₂, R₂.isFaceOf.of_subset F.isFaceOf hR₂F⟩
      ⟨C₁, C₁.isFaceOf.of_subset F.isFaceOf (hC₁R.trans hRF)⟩
      ⟨C₂, C₂.isFaceOf.of_subset F.isFaceOf (hC₂R.trans hRF)⟩ hR hR₁ hR₂
      (hne hR₁F hR₂F hR₁₂) (hne hR₁F hRF hR₁R) (hne hR₂F hRF hR₂R) hC₁ hC₂ hC₁4 hC₂4 hC₁R hC₁R₁
      hC₂R hC₂R₂ w₁ hw with h | h
  · exact hw₁R h
  · exact hw₂R h

/-! ### (a) and (b) -/

/-- **D squares (a)**: let `X` be a full-dimensional polytope in a five-dimensional space,
centred at `0` and centrally symmetric, with at most `20` vertices, and `F` a facet of type
`D = Δ₂ × Δ₂`. If `R ≤ F` is a ridge and the facet `G ≠ F` through `R` is simple (charge `0`),
some square of `F` (a face of rank `3` with four vertices) contained in `R` is nontriangular: it
does not lie in exactly three facets.

Otherwise the three squares of `R` (type D squares (a)) give, by the triangle test, three
different vertices `z₁, z₂, z₃` of `G` in `-F` and a vertex `x₁` of `G` outside `F ∪ -F`; with the
six vertices of `R`, `G` would have ten, while a simple facet has at most nine. -/
theorem CentralAt.exists_nontriangular_square_of_simple_neighbour [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ X).ncard ≤ 20) {F : Face X} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2))
    {R G : Face X} (hR : R.rank = 4) (hRF : R ≤ F) (hG : G.rank = 5) (hRG : R ≤ G)
    (hGF : G ≠ F) (hu : charge (G : Set E) = 0) :
    ∃ C : Face X, C.rank = 3 ∧ C ≤ R ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
      facetMult X (C : Set E) ≠ 3 := by
  by_contra! hall
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have hFX := F.coe_ne_of_rank_eq_finrank (hF.trans hd.symm) (by omega)
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  obtain ⟨-, -, h6, -⟩ := hX.ridges_of_combEquiv_D hD
  have hR6 := h6 R hR hRF
  obtain ⟨hG9, hY6⟩ :=
    simple_neighbour hX hfull hc h5 h20 hG hu (lt_of_le_of_ne hRG (by rintro rfl; omega)) hR6
  -- the three squares of `F` in `R`
  set RF : Face (F : Set E) := ⟨R, R.isFaceOf.of_subset F.isFaceOf hRF⟩ with hRFdef
  have h3 : {C : Face (F : Set E) | C ≤ RF ∧ C.rank = 3 ∧
      (extremePoints ℝ (C : Set E)).ncard = 4}.ncard = 3 := by
    rw [← Nat.card_coe_set_eq]
    exact (CombEquiv.typeD_squares hFp hD).1 RF hR
  obtain ⟨C₁, C₂, C₃, h12, h13, h23, hset⟩ := ncard_eq_three.1 h3
  have hmem : ∀ C ∈ ({C₁, C₂, C₃} : Set (Face (F : Set E))),
      C ≤ RF ∧ C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 := fun C hC ↦ by
    rw [← hset] at hC
    exact hC
  have key : ∀ C ∈ ({C₁, C₂, C₃} : Set (Face (F : Set E))),
      ∃ R' : Face X, R'.rank = 4 ∧ R' ≤ F ∧ R' ≠ R ∧ (R : Set E) ∩ R' = C ∧
        ∃ z ∈ extremePoints ℝ X, z ∈ (G : Set E) ∧ -z ∈ (F : Set E) ∧ -z ∉ (R' : Set E) ∧
          ∃ x ∈ extremePoints ℝ X, x ∈ (G : Set E) ∧ x ∉ (F : Set E) ∧
            -x ∉ (F : Set E) := fun C hC ↦ by
    obtain ⟨hCR, hC3, hC4⟩ := hmem C hC
    exact exists_of_triangular (C := F.ofFace C) hX hfull hc h5 h20 hF hD hR hRF hG hRG hGF
      (fun Y hY hCY hYG ↦ (hY6 (F.ofFace C) Y hC3 hC4 hCY hY hYG).ge) hC3 hCR hC4
      (hall (F.ofFace C) hC3 hCR hC4)
  obtain ⟨R₁, hR₁, hR₁F, hR₁R, hRR₁, z₁, hz₁, hz₁G, hz₁F, hz₁R, x₁, hx₁, hx₁G, hx₁F, hx₁F'⟩ :=
    key C₁ (by simp)
  obtain ⟨R₂, hR₂, hR₂F, hR₂R, hRR₂, z₂, hz₂, hz₂G, hz₂F, hz₂R, -⟩ := key C₂ (by simp)
  obtain ⟨R₃, hR₃, hR₃F, hR₃R, hRR₃, z₃, hz₃, hz₃G, hz₃F, hz₃R, -⟩ := key C₃ (by simp)
  obtain ⟨-, hC₁3, hC₁4⟩ := hmem C₁ (by simp)
  obtain ⟨-, hC₂3, hC₂4⟩ := hmem C₂ (by simp)
  obtain ⟨-, hC₃3, hC₃4⟩ := hmem C₃ (by simp)
  have hofne : ∀ {A B : Face (F : Set E)}, A ≠ B → F.ofFace A ≠ F.ofFace B := fun h e ↦
    h (SetLike.coe_injective (congrArg (fun K : Face X ↦ (K : Set E)) e))
  have hneg : ∀ {a b : E}, -a ≠ -b → a ≠ b := fun h e ↦ h (by rw [e])
  have hV : ∀ {z : E}, z ∈ extremePoints ℝ X → -z ∈ extremePoints ℝ X := fun hz ↦ by
    rw [← hc.neg_extremePoints, mem_neg, neg_neg]
    exact hz
  have h12' : z₁ ≠ z₂ := hneg (ne_of_typeD hX hD hR hRF hR₁ hR₁F hR₂ hR₂F hR₁R hR₂R
    (C₁ := F.ofFace C₁) (C₂ := F.ofFace C₂) hC₁3 hC₂3 hC₁4 hC₂4 hRR₁ hRR₂ (hofne h12) (hV hz₁)
    hz₁F hz₁R hz₂R)
  have h13' : z₁ ≠ z₃ := hneg (ne_of_typeD hX hD hR hRF hR₁ hR₁F hR₃ hR₃F hR₁R hR₃R
    (C₁ := F.ofFace C₁) (C₂ := F.ofFace C₃) hC₁3 hC₃3 hC₁4 hC₃4 hRR₁ hRR₃ (hofne h13) (hV hz₁)
    hz₁F hz₁R hz₃R)
  have h23' : z₂ ≠ z₃ := hneg (ne_of_typeD hX hD hR hRF hR₂ hR₂F hR₃ hR₃F hR₂R hR₃R
    (C₁ := F.ofFace C₂) (C₂ := F.ofFace C₃) hC₂3 hC₃3 hC₂4 hC₃4 hRR₂ hRR₃ (hofne h23) (hV hz₂)
    hz₂F hz₂R hz₃R)
  -- ten vertices of `G`
  have hzF : ∀ {z : E}, -z ∈ (F : Set E) → z ∉ (F : Set E) := fun hz h ↦
    hFX (hc.eq_of_mem_of_neg_mem F.isFaceOf h hz)
  have hGV : ∀ {v : E}, v ∈ extremePoints ℝ X → v ∈ (G : Set E) →
      v ∈ extremePoints ℝ (G : Set E) := fun hv hvG ↦ by
    rw [extremePoints_face_eq G]
    exact ⟨hvG, hv⟩
  have hRV : ∀ {v : E}, v ∈ extremePoints ℝ (R : Set E) → v ∈ (F : Set E) := fun hv ↦
    hRF (extremePoints_subset hv)
  have hfinR : (extremePoints ℝ (R : Set E)).Finite :=
    (R.isFaceOf.polytopeSet hX).extremePoints_finite
  have hsub : insert x₁ (insert z₁ (insert z₂ (insert z₃ (extremePoints ℝ (R : Set E))))) ⊆
      extremePoints ℝ (G : Set E) :=
    insert_subset (hGV hx₁ hx₁G) (insert_subset (hGV hz₁ hz₁G) (insert_subset (hGV hz₂ hz₂G)
      (insert_subset (hGV hz₃ hz₃G)
        (R.isFaceOf.of_subset G.isFaceOf hRG).isExtreme.extremePoints_subset_extremePoints)))
  have hn3 : z₃ ∉ extremePoints ℝ (R : Set E) := fun h ↦ hzF hz₃F (hRV h)
  have hn2 : z₂ ∉ insert z₃ (extremePoints ℝ (R : Set E)) := by
    rintro (h | h)
    · exact h23' h
    · exact hzF hz₂F (hRV h)
  have hn1 : z₁ ∉ insert z₂ (insert z₃ (extremePoints ℝ (R : Set E))) := by
    rintro (h | h | h)
    · exact h12' h
    · exact h13' h
    · exact hzF hz₁F (hRV h)
  have hn0 : x₁ ∉ insert z₁ (insert z₂ (insert z₃ (extremePoints ℝ (R : Set E)))) := by
    rintro (h | h | h | h)
    · exact hx₁F' (by rw [h]; exact hz₁F)
    · exact hx₁F' (by rw [h]; exact hz₂F)
    · exact hx₁F' (by rw [h]; exact hz₃F)
    · exact hx₁F (hRV h)
  have hle := ncard_le_ncard hsub (G.isFaceOf.polytopeSet hX).extremePoints_finite
  rw [ncard_insert_of_notMem hn0 (((hfinR.insert _).insert _).insert _),
    ncard_insert_of_notMem hn1 ((hfinR.insert _).insert _),
    ncard_insert_of_notMem hn2 (hfinR.insert _), ncard_insert_of_notMem hn3 hfinR, hR6] at hle
  omega

/-- **D squares (b)**: let `X` be a full-dimensional polytope in a five-dimensional space,
centred at `0` and centrally symmetric, with at most `20` vertices, and `F` a facet of type
`D = Δ₂ × Δ₂`. The number `t(F)` of ridges of `F` with a simple neighbour is at most twice the
number `N(F)` of nontriangular squares of `F`.

Choose for every ridge `R` counted by `t(F)` a nontriangular square `C_R ≤ R` by (a); a square of
`F` lies in exactly two ridges of `F` (`Face.ncard_Ioo_eq_two`), so each square is chosen at most
twice. -/
theorem CentralAt.simpleRidgeCount_le_two_mul_natCard_nontriangular [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ X).ncard ≤ 20) {F : Face X} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) :
    simpleRidgeCount F ≤ 2 * Nat.card {C : Face X // C.rank = 3 ∧ C ≤ F ∧
      (extremePoints ℝ (C : Set E)).ncard = 4 ∧ facetMult X (C : Set E) ≠ 3} := by
  classical
  have := hX.finite_face
  -- the choice `R ↦ C_R`
  have hex : ∀ R : {R : Face X // R.rank = 4 ∧ R ≤ F ∧
      ∀ G : Face X, G.rank = 5 → R ≤ G → G ≠ F → charge (G : Set E) = 0},
      ∃ C : Face X, C.rank = 3 ∧ C ≤ R.1 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
        facetMult X (C : Set E) ≠ 3 := by
    rintro ⟨R, hR, hRF, hsimple⟩
    obtain ⟨G, ⟨hG, hRG, hGF⟩, -⟩ := CentralAt.existsUnique_ridge_neighbour hX hfull
      (by omega) (hF.trans h5.symm) (by rw [hR, h5]) hRF
    exact hc.exists_nontriangular_square_of_simple_neighbour hX hfull h5 h20 hF hD hR hRF
      (hG.trans h5) hRG hGF (hsimple G (hG.trans h5) hRG hGF)
  choose f hf using hex
  let g : {R : Face X // R.rank = 4 ∧ R ≤ F ∧
      ∀ G : Face X, G.rank = 5 → R ≤ G → G ≠ F → charge (G : Set E) = 0} →
      {C : Face X // C.rank = 3 ∧ C ≤ F ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧
        facetMult X (C : Set E) ≠ 3} := fun R ↦
    ⟨f R, (hf R).1, (hf R).2.1.trans R.2.2.1, (hf R).2.2.1, (hf R).2.2.2⟩
  have := Fintype.ofFinite {R : Face X // R.rank = 4 ∧ R ≤ F ∧
      ∀ G : Face X, G.rank = 5 → R ≤ G → G ≠ F → charge (G : Set E) = 0}
  have := Fintype.ofFinite {C : Face X // C.rank = 3 ∧ C ≤ F ∧
      (extremePoints ℝ (C : Set E)).ncard = 4 ∧ facetMult X (C : Set E) ≠ 3}
  unfold simpleRidgeCount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.card_univ]
  refine Finset.card_le_mul_card_image_of_maps_to (f := g) (fun _ _ ↦ Finset.mem_univ _) 2
    fun C _ ↦ ?_
  -- a fibre of `g` lies in the two ridges of `F` through the square `C`
  obtain ⟨hIoo, -⟩ := Face.ncard_Ioo_eq_two hX C.2.2.1 (by rw [hF, C.2.1])
  rw [← hIoo, ← ncard_coe_finset]
  refine ncard_le_ncard_of_injOn (fun R ↦ R.1) (fun R hR ↦ ?_) Subtype.val_injective.injOn
  have hgR : g R = C := (Finset.mem_filter.1 (Finset.mem_coe.1 hR)).2
  have hCR : C.1 ≤ R.1 := by
    rw [← hgR]
    exact (hf R).2.1
  refine ⟨lt_of_le_of_ne hCR fun h ↦ ?_, lt_of_le_of_ne R.2.2.1 fun h ↦ ?_⟩
  · have h3 := C.2.1
    have h4 := R.2.1
    rw [h] at h3
    omega
  · have h4 := R.2.1
    rw [h, hF] at h4
    omega

end KalaiD5
