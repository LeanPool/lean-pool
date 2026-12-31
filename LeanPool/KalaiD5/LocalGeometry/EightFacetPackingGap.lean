/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.IntrinsicPolarFacets
public import LeanPool.KalaiD5.LocalGeometry.PackingEquality
public import LeanPool.KalaiD5.LocalGeometry.SharedSquareBases

/-!
# The eight-facet packing gap

Let `X` be a polytope of dimension `4` with eight facets (`e = 3`) and `(u, z) = (3, 4)`. Then
`d(X) + g ≤ 1`, in the doubled form `D + 2 g ≤ 2` with `D = disjointFacetPairs X = 2 d(X)`. Hence no
four-polytope has signature `(v, u, z, e, g) = (4, 3, 4, 3, 2)` or `(3, 4, 7, 4, 2)`.

* `PolytopeSet.disjointFacetPairs_add_two_mul_toricG2_le_two`: the packing bound
  (`disjointFacetPairs_add_le_flagDefect`) gives `D + 2 g ≤ 4`, and `D` is even
  (`disjointFacetPairs_eq_two_mul`). If `D + 2 g = 4`, the defect packing is an equality
  (`packing_defect_eq_iff`): five vertices have label `(1, 1)` and one, `p`, has label `(1, 2)`
  (`ncard_label_of_packing_defect_eq`). In the intrinsic polar `Y` (`exists_polar_vertexFacets`),
  with `f_0(Y) = 8`, the five facets `Φ w` of label `(1, 1)` are square pyramids, `R = Φ p` has six
  vertices and nine edges, and the other facets are tetrahedra.
  Each pyramid has a square `C` (`exists_square_le_pyramid`, from `Δ₂ = 1`), lying in exactly two
  facets (`Face.ncard_covers_eq_two_of_rank_add_two`); the second one is not a tetrahedron
  (`false_of_square_tetrahedron`), is not a square pyramid (`ten_le_natCard_edges_of_shared_base`
  would give `f_1(R) ≥ 10`), so it is `R` (`exists_square_of_pyramid`). Distinct pyramids have
  distinct squares, since a common square would lie in three facets (`false_of_three_facets`). So
  `R`
  has five squares, while `Δ₂(R) = 3` allows at most three
  (`card_le_twoFaceExcess_of_squares`, `twoFaceExcess_eq_of_finrank_eq_three`).
* `PolytopeSet.not_signature_four_three_four_three_two`: `g = 2` contradicts `D + 2 g ≤ 2`.
* `PolytopeSet.not_signature_three_four_seven_four_two`: the intrinsic polar of such a polytope has
  signature `(4, 3, 4, 3, 2)` (`exists_polar_signature`).

The only hypotheses are `PolytopeSet X` and `finrank ℝ (vectorSpan ℝ X) = 4`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-! ### Faces of rank `3` and vertex numbers -/

/-- The vertices of a face `K ≤ H` are vertices of `H`. -/
private theorem extremePoints_subset_of_le {K H : Face X} (hKH : K ≤ H) :
    extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ (H : Set E) := fun x hx ↦ by
  have hx' := Set.ext_iff.1 K.isFaceOf.extremePoints_eq x |>.1 hx
  exact Set.ext_iff.1 H.isFaceOf.extremePoints_eq x |>.2 ⟨hKH hx'.1, hx'.2⟩

/-- A face has at least as many vertices as its rank. -/
private theorem rank_le_ncard_extremePoints (hX : PolytopeSet X) (K : Face X) :
    K.rank ≤ (extremePoints ℝ (K : Set E)).ncard := by
  rcases (K : Set E).eq_empty_or_nonempty with h | h
  · rw [(Face.rank_eq_zero_iff K).2 h]
    exact Nat.zero_le _
  · have := PolytopeSet.finrank_vectorSpan_add_one_le_ncard (K.isFaceOf.polytopeSet hX) h
    rw [Face.rank_eq_finrank_vectorSpan_add_one K h]
    exact this

/-- A tetrahedron has no square: a face `C` of rank `3` with four vertices below a face `G` of rank
`4` with four vertices is impossible, since then `V(C) = V(G)` and so `C = G`. -/
private theorem false_of_square_tetrahedron (hX : PolytopeSet X) {C G : Face X} (hCG : C ≤ G)
    (hC : C.rank = 3) (hG : G.rank = 4) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4)
    (hG4 : (extremePoints ℝ (G : Set E)).ncard = 4) : False := by
  have hCP : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hX
  have hGP : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have hV := Set.eq_of_subset_of_ncard_le (extremePoints_subset_of_le hCG) (by omega)
    hGP.extremePoints_finite
  have := Face.rank_eq_of_coe_eq (hCP.eq_of_extremePoints_eq hGP hV)
  omega

/-- A face `C` of rank `3` of a polytope of dimension `4` lies in no three distinct facets. -/
private theorem false_of_three_facets (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {C A B D : Face X} (hC : C.rank = 3) (hA : A.rank = 4) (hB : B.rank = 4) (hD : D.rank = 4)
    (hCA : C ≤ A) (hCB : C ≤ B) (hCD : C ≤ D) (hAB : A ≠ B) (hAD : A ≠ D) (hBD : B ≠ D) :
    False := by
  have hne : X.Nonempty := ne_empty_iff_nonempty.1 fun h0 ↦ by
    rw [h0, vectorSpan_empty, finrank_bot] at h4
    exact absurd h4 (by norm_num)
  have htop : (⟨X, IsFaceOf.self hX.convex⟩ : Face X).rank = 5 := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one _ hne]
    change finrank ℝ (vectorSpan ℝ X) + 1 = 5
    omega
  have h2 := Face.ncard_covers_eq_two_of_rank_add_two hX C (by rw [htop, hC])
  have hlt : ∀ H : Face X, C ≤ H → H.rank = 4 → H ∈ {H : Face X | C < H ∧ H.rank = C.rank + 1} :=
    fun H hCH hH ↦ ⟨lt_of_le_of_ne hCH fun h ↦ by rw [← h] at hH; omega, by omega⟩
  have hsub : ({A, B, D} : Set (Face X)) ⊆ {H : Face X | C < H ∧ H.rank = C.rank + 1} := by
    intro H hH
    rcases hH with rfl | rfl | rfl
    · exact hlt _ hCA hA
    · exact hlt _ hCB hB
    · exact hlt _ hCD hD
  have hfin : {H : Face X | C < H ∧ H.rank = C.rank + 1}.Finite :=
    Set.finite_of_ncard_ne_zero (by rw [h2]; norm_num)
  have := Set.ncard_le_ncard hsub hfin
  rw [h2, Set.ncard_eq_three.2 ⟨A, B, D, hAB, hAD, hBD, rfl⟩] at this
  omega

/-- **Step 1 of the QQ price theorem, existence of the base**: a facet `Q` with five vertices and
five
facets (a square pyramid) has a face `C ≤ Q` of rank `3` with four vertices, since its excess
`Δ₂(Q) = 2 (5 - 4) - (5 - 4) = 1` is a sum of nonnegative terms. -/
private theorem exists_square_le_pyramid (hX : PolytopeSet X) {Q : Face X} (hQ : Q.rank = 4)
    (hS : (extremePoints ℝ (Q : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q : Set E) // K.rank = 3} = 5) :
    ∃ C : Face X, C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4 ∧ C ≤ Q := by
  classical
  have hQP : PolytopeSet (Q : Set E) := Q.isFaceOf.polytopeSet hX
  have hd : finrank ℝ (vectorSpan ℝ (Q : Set E)) = 3 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one Q hQ
  have hexc : twoFaceExcess (Q : Set E) = 1 := by
    rw [PolytopeSet.twoFaceExcess_eq_of_finrank_eq_three hQP hd, hS.1, hS.2]
    norm_num
  have := hQP.finite_face
  have : Fintype {K : Face (Q : Set E) // K.rank = 3} := Fintype.ofFinite _
  set f : {K : Face (Q : Set E) // K.rank = 3} → ℤ :=
    fun K ↦ ((extremePoints ℝ (K.val : Set E)).ncard : ℤ) - 3 with hf
  have hnonneg : ∀ K, 0 ≤ f K := fun K ↦ by
    have := rank_le_ncard_extremePoints hQP K.val
    have h3 := K.property
    simp only [hf]
    omega
  have hsum : ∑ K, f K = 1 := by
    rw [← hexc, twoFaceExcess, finsum_eq_sum_of_fintype]
  obtain ⟨K, -, hK0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := f)
    (by rw [hsum]; exact one_ne_zero)
  have hle : f K ≤ ∑ K, f K :=
    Finset.single_le_sum (fun K _ ↦ hnonneg K) (Finset.mem_univ K)
  have hK1 : f K = 1 := by have := hnonneg K; omega
  refine ⟨Q.ofFace K.val, by simpa using K.property, ?_, K.val.isFaceOf.isExtreme.subset⟩
  simp only [hf] at hK1
  change (extremePoints ℝ (K.val : Set E)).ncard = 4
  omega

/-- At most `Δ₂(R)` faces of rank `3` of a polytope `R` have four vertices: every face of rank `3`
has at least three vertices, so the terms of `Δ₂(R) = ∑_C (f_0(C) - 3)` are nonnegative, and each
square contributes `1`. Here the squares are the images of an injective map `g` on a finite set. -/
private theorem card_le_twoFaceExcess_of_squares {R : Set E} (hR : PolytopeSet R) {ι : Type*}
    (s : Finset ι) (g : ι → Face R)
    (hg : ∀ i ∈ s, (g i).rank = 3 ∧ (extremePoints ℝ (g i : Set E)).ncard = 4)
    (hinj : Set.InjOn g s) : (s.card : ℤ) ≤ twoFaceExcess R := by
  classical
  have := hR.finite_face
  have : Fintype (Face R) := Fintype.ofFinite _
  have h1 : twoFaceExcess R = ∑ K ∈ (Finset.univ.filter fun K : Face R ↦ K.rank = 3),
      (((extremePoints ℝ (K : Set E)).ncard : ℤ) - 3) := by
    rw [twoFaceExcess, finsum_eq_sum_of_fintype]
    exact (Finset.sum_subtype (p := fun K : Face R ↦ K.rank = 3)
      (Finset.univ.filter fun K : Face R ↦ K.rank = 3) (fun K ↦ by simp)
      (fun K ↦ (((extremePoints ℝ (K : Set E)).ncard : ℤ) - 3))).symm
  rw [h1]
  have hcard : (s.card : ℤ) = ∑ K ∈ s.image g, (((extremePoints ℝ (K : Set E)).ncard : ℤ) - 3) := by
    rw [Finset.sum_image hinj, Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := (hg i hi).2
    omega
  rw [hcard]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun K hK _ ↦ ?_
  · intro K hK
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hK
    simpa using (hg i hi).1
  · have := rank_le_ncard_extremePoints hR K
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
    omega

/-- **Step 3 of the proof**, the facet beyond the square of a pyramid. Let `Y` be a polytope of
dimension `4` with at most eight vertices, `R` a facet with six vertices and nine edges, and `Q ≠ R`
a square-pyramid facet. Suppose every facet of `Y` is a tetrahedron, a square pyramid, or `R`. Then
some square of `Q` is a square of `R`: the square `C` of `Q` lies in exactly two facets, `Q` and
`G`; `G` is not a tetrahedron, and not a square pyramid by `ten_le_natCard_edges_of_shared_base`
(which would give `f_1(R) ≥ 10`), so `G = R`. -/
private theorem exists_square_of_pyramid (hY : PolytopeSet X)
    (hYd : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard ≤ 8)
    {R Q : Face X} (hR : R.rank = 4) (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6)
    (hR9 : Nat.card {K : Face (R : Set E) // K.rank = 2} = 9) (hQ : Q.rank = 4)
    (hQS : (extremePoints ℝ (Q : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q : Set E) // K.rank = 3} = 5)
    (hall : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 4 ∨
      ((extremePoints ℝ (G : Set E)).ncard = 5 ∧
        Nat.card {K : Face (G : Set E) // K.rank = 3} = 5) ∨ G = R) :
    ∃ B : Face (R : Set E), B.rank = 3 ∧ (extremePoints ℝ (B : Set E)).ncard = 4 ∧
      (B : Set E) ⊆ Q := by
  obtain ⟨C, hC, hC4, hCQ⟩ := exists_square_le_pyramid hY hQ hQS
  have hne : X.Nonempty := ne_empty_iff_nonempty.1 fun h0 ↦ by
    rw [h0, vectorSpan_empty, finrank_bot] at hYd
    exact absurd hYd (by norm_num)
  have htop : (⟨X, IsFaceOf.self hY.convex⟩ : Face X).rank = 5 := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one _ hne]
    change finrank ℝ (vectorSpan ℝ X) + 1 = 5
    omega
  have h2 := Face.ncard_covers_eq_two_of_rank_add_two hY C (by rw [htop, hC])
  have hQmem : Q ∈ {H : Face X | C < H ∧ H.rank = C.rank + 1} :=
    ⟨lt_of_le_of_ne hCQ fun h ↦ by rw [← h] at hQ; omega, by omega⟩
  obtain ⟨G, ⟨hCG, hGr⟩, hGQ⟩ : ∃ G ∈ {H : Face X | C < H ∧ H.rank = C.rank + 1}, G ≠ Q := by
    by_contra hcon
    have hsub : {H : Face X | C < H ∧ H.rank = C.rank + 1} ⊆ {Q} := fun G hG ↦ by
      by_contra hne
      exact hcon ⟨G, hG, hne⟩
    have := Set.ncard_le_ncard hsub (Set.finite_singleton Q)
    rw [h2, Set.ncard_singleton] at this
    omega
  have hG4 : G.rank = 4 := by omega
  have hCG' : C ≤ G := hCG.le
  rcases hall G hG4 with h | ⟨h1, h2'⟩ | hGR
  · exact (false_of_square_tetrahedron hY hCG' hC hG4 hC4 h).elim
  · have := ten_le_natCard_edges_of_shared_base hY hYd h8 hQ hG4 hGQ.symm hQS ⟨h1, h2'⟩ hC hC4
      hCQ hCG' R hR hR6
    omega
  · rw [hGR] at hCG'
    obtain ⟨B, hB⟩ := Face.exists_ofFace_eq R C hCG'
    refine ⟨B, ?_, ?_, ?_⟩
    · rw [← Face.rank_ofFace, hB]
      exact hC
    · have : (B : Set E) = C := by rw [← hB]; rfl
      rw [this]
      exact hC4
    · have : (B : Set E) = C := by rw [← hB]; rfl
      rw [this]
      exact hCQ

/-! ### The equality case -/

/-- **Steps 1-3 of the eight facet packing gaps corollary**: equality in the defect packing bound is
impossible at `(e, u, z) = (3, 3, 4)`. By `ncard_label_of_packing_defect_eq`, five vertices have
label `(1, 1)` and exactly one, `p`, has label `(1, 2)`. In the intrinsic polar `Y`, the facet
`R = Φ p` has six vertices, nine edges and five facets, so `Δ₂(R) = 3`, and the five square-pyramid
facets `Φ w` each give a square of `R`, pairwise distinct, which is more than `Δ₂(R)` allows. -/
private theorem false_of_defect_packing_eq (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (he : facetSurplus X = 3) (hu : charge X = 3)
    (hz : flagDefect X = 4)
    (heq : (disjointFacetPairs X : ℤ) + 2 * toricG2 X + 2 * flagDefect X =
      facetSurplus X * (facetSurplus X + 1)) : False := by
  classical
  have hlab := (hX.packing_defect_eq_iff h4).1 heq
  obtain ⟨hS5, hP1⟩ := hX.ncard_label_of_packing_defect_eq h4 heq
  rw [hu, hz] at hS5 hP1
  obtain ⟨Y, Φ, hY, hYd, hY8, hsurj, hinj, hfac, -⟩ := hX.exists_polar_vertexFacets h4
  have hf3 : Nat.card {K : Face X // K.rank = 4} = 8 := by
    unfold facetSurplus at he
    omega
  rw [hf3] at hY8
  set S := {w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (1, 1)} with hSdef
  set P := {w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (1, 2)} with hPdef
  have hS5' : S.ncard = 5 := by omega
  have hP1' : P.ncard = 1 := by omega
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.1 hP1'
  obtain ⟨hpV, hplab⟩ : p ∈ P := by rw [hp]; exact mem_singleton p
  simp only [Prod.mk.injEq] at hplab
  -- the facet `R = Φ p`
  obtain ⟨hRr, hR6, hR9, hR5⟩ := hfac p hpV
  have hR6' : (extremePoints ℝ (Φ p : Set (Module.Dual ℝ (vectorSpan ℝ X)))).ncard = 6 := by omega
  have hR9' : Nat.card {K : Face (Φ p : Set (Module.Dual ℝ (vectorSpan ℝ X))) // K.rank = 2} = 9
    := by
    omega
  have hR5' : Nat.card {K : Face (Φ p : Set (Module.Dual ℝ (vectorSpan ℝ X))) // K.rank = 3} = 5
    := by
    omega
  -- every facet is a tetrahedron, a square pyramid, or `R`
  have hall : ∀ G : Face Y, G.rank = 4 → (extremePoints ℝ (G : Set (Module.Dual ℝ (vectorSpan ℝ
    X)))).ncard = 4 ∨
      ((extremePoints ℝ (G : Set (Module.Dual ℝ (vectorSpan ℝ X)))).ncard = 5 ∧
        Nat.card {K : Face (G : Set (Module.Dual ℝ (vectorSpan ℝ X))) // K.rank = 3} = 5) ∨ G
          = Φ p := fun G hG ↦ by
    obtain ⟨w, hwV, rfl⟩ := hsurj G hG
    obtain ⟨-, h0, -, h3⟩ := hfac w hwV
    have hw := hlab w hwV
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hw
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · refine Or.inr (Or.inr (congrArg Φ ?_))
      have : w ∈ P := ⟨hwV, by simp [h1, h2]⟩
      rw [hp] at this
      exact this
  have hY8' : (extremePoints ℝ Y).ncard ≤ 8 := hY8.le
  -- each pyramid gives a square of `R`
  have hex : ∀ w ∈ S, ∃ B : Face (Φ p : Set (Module.Dual ℝ (vectorSpan ℝ X))), B.rank = 3 ∧
      (extremePoints ℝ (B : Set (Module.Dual ℝ (vectorSpan ℝ X)))).ncard = 4 ∧ (B : Set
        (Module.Dual ℝ (vectorSpan ℝ X))) ⊆ Φ w := fun w hw ↦ by
    obtain ⟨hwV, hwl⟩ := hw
    simp only [Prod.mk.injEq] at hwl
    obtain ⟨hwr, -, -, -⟩ := hfac w hwV
    obtain ⟨-, h0, -, h3⟩ := hfac w hwV
    exact exists_square_of_pyramid hY hYd hY8' hRr hR6' hR9' hwr ⟨by omega, by omega⟩ hall
  have : Nonempty (Face (Φ p : Set (Module.Dual ℝ (vectorSpan ℝ X)))) := ⟨⟨∅, IsFaceOf.empty⟩⟩
  choose! B hB using hex
  have hpS : ∀ w ∈ S, w ≠ p := fun w hw hwp ↦ by
    obtain ⟨-, hwl⟩ := hw
    rw [hwp] at hwl
    simp only [Prod.mk.injEq] at hwl hplab
    omega
  have hinjB : Set.InjOn B S := fun w hw w' hw' hww ↦ by
    by_contra hne
    have hCr : ((Φ p).ofFace (B w)).rank = 3 := (hB w hw).1
    have hCw : (((Φ p).ofFace (B w) : Face Y) : Set (Module.Dual ℝ (vectorSpan ℝ X))) ⊆ Φ w :=
      (hB w hw).2.2
    have hCw' : (((Φ p).ofFace (B w) : Face Y) : Set (Module.Dual ℝ (vectorSpan ℝ X))) ⊆ Φ w' := by
      rw [hww]
      exact (hB w' hw').2.2
    have hCp : (Φ p).ofFace (B w) ≤ Φ p := (B w).isFaceOf.isExtreme.subset
    refine false_of_three_facets hY hYd hCr (A := Φ w) (B := Φ w') (D := Φ p)
      (hfac w hw.1).1 (hfac w' hw'.1).1 hRr hCw hCw' hCp ?_ ?_ ?_
    · exact fun h ↦ hne (hinj w hw.1 w' hw'.1 h)
    · exact fun h ↦ hpS w hw (hinj w hw.1 p hpV h)
    · exact fun h ↦ hpS w' hw' (hinj w' hw'.1 p hpV h)
  -- `Δ₂(R) = 3` allows at most three squares
  have hRP : PolytopeSet (Φ p : Set (Module.Dual ℝ (vectorSpan ℝ X))) := (Φ
    p).isFaceOf.polytopeSet hY
  have hRd : finrank ℝ (vectorSpan ℝ (Φ p : Set (Module.Dual ℝ (vectorSpan ℝ X)))) = 3 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one (Φ p) hRr
  have hexc : twoFaceExcess (Φ p : Set (Module.Dual ℝ (vectorSpan ℝ X))) = 3 := by
    rw [PolytopeSet.twoFaceExcess_eq_of_finrank_eq_three hRP hRd, hR6', hR5']
    norm_num
  have hSfin : S.Finite := (hX.extremePoints_finite).subset fun w hw ↦ hw.1
  have := card_le_twoFaceExcess_of_squares hRP hSfin.toFinset B
    (fun w hw ↦ ⟨(hB w (hSfin.mem_toFinset.1 hw)).1, (hB w (hSfin.mem_toFinset.1 hw)).2.1⟩)
    (fun w hw w' hw' h ↦ hinjB (hSfin.mem_toFinset.1 hw) (hSfin.mem_toFinset.1 hw') h)
  rw [hexc, ← Set.ncard_eq_toFinset_card S hSfin, hS5'] at this
  norm_num at this

/-! ### The corollary -/

/-- **The eight facet packing gaps corollary**, doubled: a polytope `X` of dimension `4` with `e =
3` and
`(u, z) = (3, 4)` satisfies `D + 2 g ≤ 2`, i.e. `d(X) + g ≤ 1`, where `D = disjointFacetPairs X =
2 d(X)`
counts ordered pairs. The defect packing bound gives `D + 2 g ≤ 4` with `D` even; equality is
excluded by `false_of_defect_packing_eq`, through the intrinsic polar. -/
theorem disjointFacetPairs_add_two_mul_toricG2_le_two (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (he : facetSurplus X = 3) (hu : charge X = 3)
    (hz : flagDefect X = 4) :
    (disjointFacetPairs X : ℤ) + 2 * toricG2 X ≤ 2 := by
  have hle := hX.disjointFacetPairs_add_le_flagDefect h4
  have heven := hX.disjointFacetPairs_eq_two_mul
  rw [he, hz] at hle
  by_contra hlt
  refine false_of_defect_packing_eq hX h4 he hu hz ?_
  rw [he, hz]
  omega

/-- **The eight facet packing gaps corollary**: no polytope of dimension `4` has signature
`(v, u, z, e, g) = (4, 3, 4, 3, 2)`: it would have `D + 2 g ≥ 4 > 2`. -/
theorem not_signature_four_three_four_three_two (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ¬ (vertexSurplus X = 4 ∧ charge X = 3 ∧ flagDefect X = 4 ∧ facetSurplus X = 3 ∧
      toricG2 X = 2) := by
  rintro ⟨-, hu, hz, he, hg⟩
  have := hX.disjointFacetPairs_add_two_mul_toricG2_le_two h4 he hu hz
  have h0 : (0 : ℤ) ≤ disjointFacetPairs X := Int.natCast_nonneg _
  omega

/-- **The eight facet packing gaps corollary**: no polytope of dimension `4` has signature
`(v, u, z, e, g) = (3, 4, 7, 4, 2)`: its intrinsic polar (`exists_polar_signature`) would have
signature `(e, u + v - e, z + 3 (v - e), v, g) = (4, 3, 4, 3, 2)`. -/
theorem not_signature_three_four_seven_four_two (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ¬ (vertexSurplus X = 3 ∧ charge X = 4 ∧ flagDefect X = 7 ∧ facetSurplus X = 4 ∧
      toricG2 X = 2) := by
  rintro ⟨hv, hu, hz, he, hg⟩
  obtain ⟨Y, hY, hYd, -, hvY, heY, huY, hzY, hgY⟩ := hX.exists_polar_signature h4
  exact hY.not_signature_four_three_four_three_two hYd
    ⟨by omega, by omega, by omega, by omega, by omega⟩

end PolytopeSet

end KalaiD5
