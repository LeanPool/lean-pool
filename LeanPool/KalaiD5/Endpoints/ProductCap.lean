/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.SlackBudget
public import LeanPool.KalaiD5.Geometry.FaceInputs
public import LeanPool.KalaiD5.Geometry.SupportFunctionals
public import LeanPool.KalaiD5.LocalGeometry.ProductTypeFaces
public import LeanPool.KalaiD5.LocalGeometry.SignedIntersections

/-!
# The `D`-product cap

Let `X` be a full-dimensional polytope in a five-dimensional space, centred at `0` and centrally
symmetric, and `F` a facet of `X` of type `D = Δ₂ × Δ₂` (`CombEquiv (F : Set E) D`). Then:
* (a) `F` has `9` vertices and exactly six faces of rank `4` (ridges of `X`), each with `6`
  vertices, and any two of them meet (`PolytopeSet.ridges_of_combEquiv_D`). The faces of `X`
  below `F` are the faces of the polytope `F`, with the same ranks, so this is
  `CombEquiv.typeD_faces` read in `X`.
* (b) If `X` has at most `20` vertices, every facet `G ∉ {F, -F}` with `f₀(G) ≥ 9` or of type
  `A = Δ₃ × Δ₁` is *prism-adjacent* to `F`: `F ∩ G` or `F ∩ -G` is a face of rank `4`
  (`CentralAt.exists_ridge_eq_inter_of_combEquiv_D`). The vertex bound is used only through
  `|ι| ≤ 10` for antipodal representatives `v : ι → E`.
* (c) The nodes `{G, -G} ≠ {F, -F}` with `G` prism-adjacent to `F` are exactly the six nodes of
  the neighbours of `F` across its six ridges, and these are pairwise distinct
  (`CentralAt.natCard_prismAdjacent_nodes_of_combEquiv_D`). No vertex bound is needed.
* (d) If `X` has at most `20` vertices, at most seven nodes have a facet with at least nine
  vertices or of type `A` (`CentralAt.natCard_nodes_le_seven_of_combEquiv_D`): `{F, -F}` and, by
  (b) and (c), the six neighbour nodes.

Nodes are elements of `AntipodalPairs X 5`. The node sets of (c) and (d) are written with an
existential over representatives, so (d) follows from (b) and (c) for the representative itself,
without an invariance lemma under `G ↦ -G`.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Small facts about faces -/

/-- A polytope of type `D` has `9` vertices. -/
private theorem ncard_extremePoints_of_combEquiv_D {Y : Set E} (hY : PolytopeSet Y)
    (hD : CombEquiv Y (simplexModel 2 ×ˢ simplexModel 2)) : (extremePoints ℝ Y).ncard = 9 := by
  have hM := (polytopeSet_simplexModel 2).prod (polytopeSet_simplexModel 2)
  let f : Fin 3 × Fin 3 → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun ij ↦
    ((Pi.single ij.1 1 : Fin 3 → ℝ), (Pi.single ij.2 1 : Fin 3 → ℝ))
  have hf : Function.Injective f := by
    intro ij ij' h
    simp only [f, Prod.mk.injEq] at h
    refine Prod.ext ?_ ?_
    · simpa [Pi.single_apply, eq_comm] using congrFun h.1 ij.1
    · simpa [Pi.single_apply, eq_comm] using congrFun h.2 ij.2
  rw [← hY.natCard_rank_eq_one, hD.natCard_rank_eq hY hM 1, hM.natCard_rank_eq_one,
    extremePoints_simplexModel_prod]
  change (range f).ncard = 9
  rw [ncard_range_of_injective hf]
  simp

/-- A polytope of type `A` has `8` vertices. -/
private theorem ncard_extremePoints_of_combEquiv_A {Y : Set E} (hY : PolytopeSet Y)
    (hA : CombEquiv Y (simplexModel 3 ×ˢ simplexModel 1)) : (extremePoints ℝ Y).ncard = 8 := by
  rw [← hY.natCard_rank_eq_one]
  exact (CombEquiv.typeA_faces hY hA).1.1

/-- A face of rank at most `2` has at most two vertices (faces below a face (e)). -/
private theorem ncard_extremePoints_le_two (hX : PolytopeSet X) (K : Face X) (hK : K.rank ≤ 2) :
    (extremePoints ℝ (K : Set E)).ncard ≤ 2 := by
  rcases (show K.rank = 0 ∨ K.rank = 1 ∨ K.rank = 2 by omega) with h | h | h
  · rw [(Face.rank_eq_zero_iff K).1 h, extremePoints_empty, ncard_empty]
    omega
  · obtain ⟨v, -, hv⟩ := (Face.rank_eq_one_iff hX K).1 h
    rw [hv, extremePoints_singleton, ncard_singleton]
    omega
  · obtain ⟨v, -, w, -, -, hvw⟩ := (Face.rank_eq_two_iff hX K).1 h
    rw [hvw, extremePoints_segment]
    exact (ncard_insert_le _ _).trans (by rw [ncard_singleton])

/-- Two faces of a polytope, one below the other, with the same rank are equal
(faces below a face (d)). -/
private theorem eq_of_le_of_rank_eq (hX : PolytopeSet X) {A B : Face X} (hAB : A ≤ B)
    (h : A.rank = B.rank) : A = B := by
  by_contra hne
  exact absurd h (Face.rank_strictMono hX (lt_of_le_of_ne hAB hne)).ne

/-- A face of rank `finrank E` of a full-dimensional set is nonempty and proper. -/
private theorem nonempty_and_ne_of_rank_eq (hfull : FullDim X) (hd : 1 ≤ finrank ℝ E)
    {G : Face X} (hG : G.rank = finrank ℝ E) : (G : Set E).Nonempty ∧ (G : Set E) ≠ X := by
  have hne : (G : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff, hG]
    omega
  refine ⟨hne, fun h ↦ ?_⟩
  have := Face.rank_eq_finrank_vectorSpan_add_one G hne
  rw [hG, h, ← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top] at this
  omega

/-- The face `-G` of a centred centrally symmetric set, as an element of `Face X`. -/
private def negFace (hc : CentralAt 0 X) (G : Face X) : Face X :=
  ⟨-(G : Set E), hc.isFaceOf_neg G.isFaceOf⟩

/-- Antipodal representatives of a polytope with at most `20` vertices have at most `10`
indices. -/
private theorem IsAntipodalReps.card_le_ten {ι : Type*} [Fintype ι] {v : ι → E}
    (h : IsAntipodalReps X v) (h20 : (extremePoints ℝ X).ncard ≤ 20) :
    Fintype.card ι ≤ 10 := by
  have hf : (range v).Finite := finite_range v
  rw [h.extremePoints_eq, ncard_union_eq h.disjoint hf hf.neg, ncard_neg,
    ncard_range_of_injective h.injective, Nat.card_eq_fintype_card] at h20
  omega

/-! ### (a) The ridges of a facet of type `D` -/

/-- **Product cap (a)**: a face `F` of type `D = Δ₂ × Δ₂` of a polytope `X` has `9`
vertices and exactly six faces of rank `4` below it in `X`, each with `6` vertices, and any two of
them meet. The faces of `X` below `F` are the faces of the polytope `F`, with the same ranks
(faces below a face (a)), so this is `CombEquiv.typeD_faces`; two of the six have `6 + 6 > 9`
vertices in the vertex set of `F`. -/
theorem PolytopeSet.ridges_of_combEquiv_D (hX : PolytopeSet X) {F : Face X}
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) :
    (extremePoints ℝ (F : Set E)).ncard = 9 ∧ Nat.card {R : Face X // R.rank = 4 ∧ R ≤ F} = 6 ∧
      (∀ R : Face X, R.rank = 4 → R ≤ F → (extremePoints ℝ (R : Set E)).ncard = 6) ∧
      ∀ R R' : Face X, R.rank = 4 → R'.rank = 4 → R ≤ F → R' ≤ F →
        ((R : Set E) ∩ R').Nonempty := by
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  obtain ⟨-, h6, hc6, -⟩ := CombEquiv.typeD_faces hFp hD
  have h9 := ncard_extremePoints_of_combEquiv_D hFp hD
  have hv6 : ∀ R : Face X, R.rank = 4 → R ≤ F → (extremePoints ℝ (R : Set E)).ncard = 6 :=
    fun R hR hRF ↦ h6 ⟨R, R.isFaceOf.of_subset F.isFaceOf hRF⟩ hR
  refine ⟨h9, ?_, hv6, fun R R' hR hR' hRF hR'F ↦ ?_⟩
  · rw [← hc6]
    exact Nat.card_congr
      { toFun := fun R ↦ ⟨⟨R.val, R.val.isFaceOf.of_subset F.isFaceOf R.property.2⟩, R.property.1⟩
        invFun := fun K ↦ ⟨F.ofFace K.val, K.property, K.val.isFaceOf.isExtreme.subset⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  · by_contra hne
    have hsub : ∀ K : Face X, K ≤ F → extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ (F : Set E) :=
      fun K hKF x hx ↦ by
        have hK : extremePoints ℝ (K : Set E) = (K : Set E) ∩ extremePoints ℝ X :=
          K.isFaceOf.extremePoints_eq
        have hF : extremePoints ℝ (F : Set E) = (F : Set E) ∩ extremePoints ℝ X :=
          F.isFaceOf.extremePoints_eq
        rw [hK] at hx
        rw [hF]
        exact ⟨hKF hx.1, hx.2⟩
    have hdisj : Disjoint (extremePoints ℝ (R : Set E)) (extremePoints ℝ (R' : Set E)) :=
      Set.disjoint_left.2 fun x hx hx' ↦
        hne ⟨x, (extremePoints_subset hx), (extremePoints_subset hx')⟩
    have hle := ncard_le_ncard (union_subset (hsub R hRF) (hsub R' hR'F))
      hFp.extremePoints_finite
    rw [ncard_union_eq hdisj (R.isFaceOf.polytopeSet hX).extremePoints_finite
      (R'.isFaceOf.polytopeSet hX).extremePoints_finite, hv6 R hR hRF, hv6 R' hR' hR'F, h9] at hle
    omega

/-! ### (b) Prism adjacency -/

/-- **Product cap (b)**: let `X` be a full-dimensional polytope in dimension five, centred at
`0` and centrally symmetric, with at most `20` vertices, and `F` a facet of type `D`. A facet
`G ∉ {F, -F}` with at least nine vertices, or of type `A = Δ₃ × Δ₁`, is prism-adjacent to `F`:
`F ∩ G` or `F ∩ -G` is a face of rank `4`.

The signed intersections `I₁ = F ∩ G` and `I₂ = F ∩ -G` are disjoint faces of `F` with
`f₀(I₁) + f₀(I₂) ≥ f₀(F) + f₀(G) - 10` (`IsAntipodalReps.ncard_inter_add_ncard_inter_neg`).
Neither is `F`; if neither has rank `4`, both have rank at most `3`, so at most `4` vertices each
and not both `4` (`CombEquiv.typeD_faces`). This contradicts `f₀(G) ≥ 9`; for `G` of type `A`
(`8` vertices) it forces a quadrilateral `I₁` or `-I₂` of `G` disjoint from a triangle, against
the quadrilateral clause of `CombEquiv.typeA_faces`. -/
theorem CentralAt.exists_ridge_eq_inter_of_combEquiv_D
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ X).ncard ≤ 20) {F : Face X} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) {G : Face X}
    (hG : G.rank = 5) (hGF : (G : Set E) ≠ F) (hGF' : (G : Set E) ≠ -(F : Set E))
    (hG9 : 9 ≤ (extremePoints ℝ (G : Set E)).ncard ∨
      CombEquiv (G : Set E) (simplexModel 3 ×ˢ simplexModel 1)) :
    ∃ R : Face X, R.rank = 4 ∧
      ((R : Set E) = (F : Set E) ∩ G ∨ (R : Set E) = (F : Set E) ∩ -(G : Set E)) := by
  classical
  by_contra hno
  push Not at hno
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have hFX := (nonempty_and_ne_of_rank_eq hfull (by omega) (hF.trans h5.symm)).2
  have hGX := (nonempty_and_ne_of_rank_eq hfull (by omega) (hG.trans h5.symm)).2
  obtain ⟨hle4, -, -, hmeet⟩ := CombEquiv.typeD_faces hFp hD
  have h9 := ncard_extremePoints_of_combEquiv_D hFp hD
  -- the signed intersections, as faces of `X` below `F`
  let I₁ : Face X := ⟨(F : Set E) ∩ G, F.isFaceOf.inter G.isFaceOf⟩
  let I₂ : Face X := ⟨(F : Set E) ∩ -(G : Set E), hc.isFaceOf_inter_neg F G⟩
  have hI₁F : I₁ ≤ F := inter_subset_left
  have hI₂F : I₂ ≤ F := inter_subset_left
  have hrk : ∀ K : Face X, K ≤ F → K.rank ≤ 5 := fun K hKF ↦
    hF ▸ (Face.rank_strictMono hX).monotone hKF
  have hr₁ : I₁.rank ≤ 3 := by
    have h4 : I₁.rank ≠ 4 := fun h ↦ (hno I₁ h).1 rfl
    have h5' : I₁.rank ≠ 5 := fun h ↦ by
      have hFI := eq_of_le_of_rank_eq hX hI₁F (h.trans hF.symm)
      have hFG : F ≤ G := fun x hx ↦ (show x ∈ (I₁ : Set E) by rw [hFI]; exact hx).2
      exact hGF (congrArg _ (eq_of_le_of_rank_eq hX hFG (hF.trans hG.symm))).symm
    have := hrk I₁ hI₁F
    omega
  have hr₂ : I₂.rank ≤ 3 := by
    have h4 : I₂.rank ≠ 4 := fun h ↦ (hno I₂ h).2 rfl
    have h5' : I₂.rank ≠ 5 := fun h ↦ by
      have hFI := eq_of_le_of_rank_eq hX hI₂F (h.trans hF.symm)
      have hFG : F ≤ negFace hc G := fun x hx ↦
        (show x ∈ (I₂ : Set E) by rw [hFI]; exact hx).2
      have hrG : (negFace hc G).rank = 5 := (Face.rank_eq_of_coe_eq_neg rfl).trans hG
      have : (F : Set E) = -(G : Set E) := congrArg (fun K : Face X ↦ (K : Set E))
        (eq_of_le_of_rank_eq hX hFG (hF.trans hrG.symm))
      exact hGF' (by rw [this, neg_neg])
    have := hrk I₂ hI₂F
    omega
  have hle₁ : (extremePoints ℝ ((F : Set E) ∩ G)).ncard ≤ 4 :=
    hle4 ⟨I₁, I₁.isFaceOf.of_subset F.isFaceOf hI₁F⟩ hr₁
  have hle₂ : (extremePoints ℝ ((F : Set E) ∩ -(G : Set E))).ncard ≤ 4 :=
    hle4 ⟨I₂, I₂.isFaceOf.of_subset F.isFaceOf hI₂F⟩ hr₂
  have hdisj := hc.disjoint_inter_inter_neg F hGX
  have hnot44 : ¬ ((extremePoints ℝ ((F : Set E) ∩ G)).ncard = 4 ∧
      (extremePoints ℝ ((F : Set E) ∩ -(G : Set E))).ncard = 4) := fun ⟨h₁, h₂⟩ ↦
    Set.not_nonempty_iff_eq_empty.2 (Set.disjoint_iff_inter_eq_empty.1 hdisj)
      (hmeet ⟨I₁, I₁.isFaceOf.of_subset F.isFaceOf hI₁F⟩
        ⟨I₂, I₂.isFaceOf.of_subset F.isFaceOf hI₂F⟩ hr₁ hr₂ h₁ h₂)
  -- the vertex count through antipodal representatives, with `|ι| ≤ 10`
  have hX0 : X ≠ {0} := by
    rintro rfl
    have h10 := hc.two_mul_finrank_le_ncard_extremePoints hX hfull
    rw [extremePoints_singleton, ncard_singleton] at h10
    omega
  obtain ⟨S, hSfin, hS⟩ := hc.exists_isAntipodalReps hX hX0
  have : Fintype S := hSfin.fintype
  have hι := hS.card_le_ten h20
  have hcount := hS.ncard_inter_add_ncard_inter_neg hc hFX hGX
  rcases hG9 with hG9 | hA
  · omega
  · have hG8 := ncard_extremePoints_of_combEquiv_A hGp hA
    obtain ⟨-, -, -, -, hquad⟩ := CombEquiv.typeA_faces hGp hA
    -- `I₁` and `-I₂ = (-F) ∩ G` as faces of `G`
    have hJX : IsFaceOf (-((F : Set E) ∩ -(G : Set E))) X :=
      hc.isFaceOf_neg (hc.isFaceOf_inter_neg F G)
    have hJG : -((F : Set E) ∩ -(G : Set E)) ⊆ G := fun x hx ↦ by
      simpa using (mem_neg.1 hx).2
    let K₁ : Face (G : Set E) := ⟨(F : Set E) ∩ G, I₁.isFaceOf.of_subset G.isFaceOf
      inter_subset_right⟩
    let J : Face (G : Set E) := ⟨-((F : Set E) ∩ -(G : Set E)), hJX.of_subset G.isFaceOf hJG⟩
    have hJrk : J.rank = I₂.rank := Face.rank_eq_of_coe_eq_neg rfl
    have hJv : (extremePoints ℝ (J : Set E)).ncard =
        (extremePoints ℝ ((F : Set E) ∩ -(G : Set E))).ncard := by
      change (extremePoints ℝ (-((F : Set E) ∩ -(G : Set E)))).ncard = _
      rw [extremePoints_neg, ncard_neg]
    have hFF : (F : Set E) ∩ -(F : Set E) = ∅ := hc.inter_neg_eq_empty F.isFaceOf hFX
    have hKJ : Disjoint (K₁ : Set E) (J : Set E) := Set.disjoint_left.2 fun x hx hx' ↦ by
      have : x ∈ (F : Set E) ∩ -(F : Set E) := ⟨hx.1, mem_neg.2 (mem_neg.1 hx').1⟩
      rw [hFF] at this
      exact this
    have hK₁rk : K₁.rank = I₁.rank := rfl
    have hK₁v : (extremePoints ℝ (K₁ : Set E)).ncard =
        (extremePoints ℝ ((F : Set E) ∩ G)).ncard := rfl
    rcases (show (extremePoints ℝ ((F : Set E) ∩ G)).ncard = 4 ∨
        (extremePoints ℝ ((F : Set E) ∩ -(G : Set E))).ncard = 4 by omega) with h4 | h4
    · -- `I₁` is a quadrilateral of `G`, so the face `-I₂` disjoint from it is one too
      have hr : K₁.rank = 3 := by
        by_contra hne
        have : (extremePoints ℝ ((F : Set E) ∩ G)).ncard ≤ 2 :=
          ncard_extremePoints_le_two hX I₁ (by omega)
        omega
      have := (hquad K₁ J hr (hK₁v.trans h4) hKJ (by omega)).2
      omega
    · -- `-I₂` is a quadrilateral of `G`, so the face `I₁` disjoint from it is one too
      have hr : J.rank = 3 := by
        by_contra hne
        have : (extremePoints ℝ ((F : Set E) ∩ -(G : Set E))).ncard ≤ 2 :=
          ncard_extremePoints_le_two hX I₂ (by omega)
        omega
      have := (hquad J K₁ hr (hJv.trans h4) hKJ.symm (by omega)).2
      omega

/-! ### (c) The six neighbour nodes -/

/-- **Product cap (c)**: let `X` be a full-dimensional polytope in dimension five, centred
at `0` and centrally symmetric, and `F` a facet of type `D`. The nodes `{G, -G} ≠ {F, -F}` with a
representative `G` prism-adjacent to `F` (`F ∩ G` or `F ∩ -G` a face of rank `4`) are exactly
six. They are the nodes of the neighbours `ν_F(R)` across the six ridges `R` of `F`
(`PolytopeSet.ridges_of_combEquiv_D`), which are pairwise distinct since the ridges pairwise meet
(`CentralAt.ridge_neighbour_ne`), and every prism-adjacent `G` is `ν_F(R)` or `-ν_F(R)`
(`CentralAt.eq_ridge_neighbour_of_inter_eq`, `CentralAt.eq_neg_ridge_neighbour_of_inter_neg_eq`).
-/
theorem CentralAt.natCard_prismAdjacent_nodes_of_combEquiv_D
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    {F : Face X} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) :
    Nat.card {π : AntipodalPairs X 5 // π ≠ Quotient.mk _ ⟨F, hF⟩ ∧
      ∃ G : {G : Face X // G.rank = 5}, Quotient.mk _ G = π ∧
        ∃ R : Face X, R.rank = 4 ∧
          ((R : Set E) = (F : Set E) ∩ G.val ∨ (R : Set E) =
              (F : Set E) ∩ -(G.val : Set E))} = 6 := by
  obtain ⟨-, hcard, -, hmeet⟩ := hX.ridges_of_combEquiv_D hD
  have hd : 2 ≤ finrank ℝ E := by omega
  have hF' : F.rank = finrank ℝ E := hF.trans h5.symm
  have hrR : ∀ R : {R : Face X // R.rank = 4 ∧ R ≤ F}, R.val.rank + 1 = finrank ℝ E := fun R ↦ by
    rw [R.property.1, h5]
  -- the neighbour across each ridge of `F`
  choose N hN using fun R : {R : Face X // R.rank = 4 ∧ R ≤ F} ↦
    (CentralAt.existsUnique_ridge_neighbour hX hfull hd hF' (hrR R) R.property.2).exists
  have hN5 : ∀ R, (N R).rank = 5 := fun R ↦ (hN R).1.trans h5
  have hinter : ∀ R, (F : Set E) ∩ N R = R.val := fun R ↦
    Face.coe_inter_eq_of_rank_eq_add_one hX R.property.2 (hN R).2.1 (by rw [hF', hrR R])
      (by rw [(hN R).1, hrR R]) (hN R).2.2.symm
  have hneF : ∀ R, (N R : Set E) ≠ F := fun R h ↦ (hN R).2.2 (SetLike.coe_injective h)
  have hnenF : ∀ R, (N R : Set E) ≠ -(F : Set E) := fun R ↦
    hc.ridge_neighbour_ne_neg hfull hd hF' (hrR R) R.property.2 (hN R).2.1
  let ν : {R : Face X // R.rank = 4 ∧ R ≤ F} → {π : AntipodalPairs X 5 //
      π ≠ Quotient.mk _ ⟨F, hF⟩ ∧ ∃ G : {G : Face X // G.rank = 5}, Quotient.mk _ G = π ∧
        ∃ R : Face X, R.rank = 4 ∧
          ((R : Set E) = (F : Set E) ∩ G.val ∨ (R : Set E) = (F : Set E) ∩ -(G.val : Set E))} := fun
              R ↦
    ⟨Quotient.mk _ ⟨N R, hN5 R⟩, fun h ↦ by
      rcases Quotient.exact h with h | h
      · exact hneF R h.symm
      · exact hnenF R (by rw [h, neg_neg]),
      ⟨N R, hN5 R⟩, rfl, R.val, R.property.1, Or.inl (hinter R).symm⟩
  have hinj : Function.Injective ν := by
    intro R R' h
    by_contra hRR'
    have hRR'1 : R.val ≠ R'.val := fun e ↦ hRR' (Subtype.ext e)
    obtain ⟨h₁, h₂⟩ := hc.ridge_neighbour_ne hX hfull hF' (hN R).1 (hN R').1 (hrR R) (hrR R')
      hRR'1 (hmeet R.val R'.val R.property.1 R'.property.1 R.property.2 R'.property.2) R.property.2
          R'.property.2 (hN R).2.1 (hN R').2.1
      (hN R).2.2 (hN R').2.2
    rcases Quotient.exact (congrArg Subtype.val h) with h | h
    · exact h₁ h.symm
    · exact h₂ (by rw [h, neg_neg])
  have hsurj : Function.Surjective ν := by
    rintro ⟨π, hπF, ⟨G, hG⟩, rfl, R, hR4, hRG⟩
    have hRF : R ≤ F := by
      change (R : Set E) ⊆ F
      rcases hRG with h | h <;> rw [h] <;> exact inter_subset_left
    let R₀ : {R : Face X // R.rank = 4 ∧ R ≤ F} := ⟨R, hR4, hRF⟩
    refine ⟨R₀, Subtype.ext ?_⟩
    change Quotient.mk (antipodalSetoid X 5) (⟨N R₀, hN5 R₀⟩ : {G : Face X // G.rank = 5}) =
      Quotient.mk (antipodalSetoid X 5) ⟨G, hG⟩
    apply Quotient.sound
    have hG' : G.rank = finrank ℝ E := hG.trans h5.symm
    rcases hRG with h | h
    · have hGF : G ≠ F := fun e ↦ hπF (by subst e; rfl)
      exact Or.inl (congrArg _ (CentralAt.eq_ridge_neighbour_of_inter_eq hX hfull hd hF'
        (hrR R₀) hRF hG' (hN R₀).1 (hN R₀).2.1 (hN R₀).2.2 hGF h.symm))
    · have hGF : (G : Set E) ≠ -(F : Set E) := fun e ↦
        hπF (Quotient.sound (Or.inr (by rw [e, neg_neg])))
      exact Or.inr (hc.eq_neg_ridge_neighbour_of_inter_neg_eq hX hfull hd hF' (hrR R₀) hRF hG'
        (hN R₀).1 (hN R₀).2.1 (hN R₀).2.2 hGF h.symm)
  rw [← hcard]
  exact (Nat.card_congr (Equiv.ofBijective ν ⟨hinj, hsurj⟩)).symm

/-! ### (d) At most seven large nodes -/

/-- **Product cap (d)**: let `X` be a full-dimensional polytope in dimension five, centred
at `0` and centrally symmetric, with at most `20` vertices, and `F` a facet of type `D`. At most
seven nodes `{G, -G}` have a facet `G` with at least nine vertices or of type `A = Δ₃ × Δ₁`:
besides `{F, -F}`, each is prism-adjacent to `F` (`CentralAt.exists_ridge_eq_inter_of_combEquiv_D`)
and so one of the six nodes of `CentralAt.natCard_prismAdjacent_nodes_of_combEquiv_D`. -/
theorem CentralAt.natCard_nodes_le_seven_of_combEquiv_D
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h20 : (extremePoints ℝ X).ncard ≤ 20) {F : Face X} (hF : F.rank = 5)
    (hD : CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 2)) :
    Nat.card {π : AntipodalPairs X 5 // ∃ G : {G : Face X // G.rank = 5}, Quotient.mk _ G = π ∧
      (9 ≤ (extremePoints ℝ (G.val : Set E)).ncard ∨
        CombEquiv (G.val : Set E) (simplexModel 3 ×ˢ simplexModel 1))} ≤ 7 := by
  set T : Set (AntipodalPairs X 5) := {π | π ≠ Quotient.mk _ ⟨F, hF⟩ ∧
      ∃ G : {G : Face X // G.rank = 5}, Quotient.mk _ G = π ∧
        ∃ R : Face X, R.rank = 4 ∧
          ((R : Set E) = (F : Set E) ∩ G.val ∨ (R : Set E) = (F : Set E) ∩ -(G.val : Set E))} with
              hT
  have hT6 : T.ncard = 6 := by
    rw [hT, ← Nat.card_coe_set_eq]
    exact hc.natCard_prismAdjacent_nodes_of_combEquiv_D hX hfull h5 hF hD
  have hsub : {π : AntipodalPairs X 5 | ∃ G : {G : Face X // G.rank = 5}, Quotient.mk _ G = π ∧
      (9 ≤ (extremePoints ℝ (G.val : Set E)).ncard ∨
        CombEquiv (G.val : Set E) (simplexModel 3 ×ˢ simplexModel 1))} ⊆
      insert (Quotient.mk _ ⟨F, hF⟩) T := by
    rintro π ⟨G, rfl, hG9⟩
    by_cases hπ : Quotient.mk _ G = (Quotient.mk _ ⟨F, hF⟩ : AntipodalPairs X 5)
    · exact Or.inl hπ
    · refine Or.inr ⟨hπ, G, rfl, ?_⟩
      have hGF : (G.val : Set E) ≠ F := fun e ↦ hπ (Quotient.sound (Or.inl e.symm))
      have hGF' : (G.val : Set E) ≠ -(F : Set E) := fun e ↦ hπ (Quotient.sound (Or.inr (by
        rw [e, neg_neg])))
      exact hc.exists_ridge_eq_inter_of_combEquiv_D hX hfull h5 h20 hF hD G.property hGF hGF' hG9
  have hTfin : T.Finite := Set.finite_of_ncard_ne_zero (by rw [hT6]; norm_num)
  change Nat.card ↑{π : AntipodalPairs X 5 | ∃ G : {G : Face X // G.rank = 5},
    Quotient.mk _ G = π ∧ (9 ≤ (extremePoints ℝ (G.val : Set E)).ncard ∨
      CombEquiv (G.val : Set E) (simplexModel 3 ×ˢ simplexModel 1))} ≤ 7
  rw [Nat.card_coe_set_eq]
  calc _ ≤ (insert (Quotient.mk _ ⟨F, hF⟩) T).ncard := ncard_le_ncard hsub (hTfin.insert _)
    _ ≤ T.ncard + 1 := ncard_insert_le _ _
    _ = 7 := by rw [hT6]

end KalaiD5
