/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.SourceSquares
public import LeanPool.KalaiD5.Geometry.FaceInputs
public import LeanPool.KalaiD5.Geometry.PolygonLink2
public import LeanPool.KalaiD5.LocalGeometry.SignedIntersections
public import LeanPool.KalaiD5.LocalGeometry.TypeARidges
public import LeanPool.KalaiD5.Recognition.TenPairs

/-!
# A source on nine antipodal vertex pairs, and triangular source-square links

Notation: `A = simplexModel 3 ×ˢ simplexModel 1`, `f₀ K = (extremePoints ℝ (K : Set E)).ncard`. `X`
is a full-dimensional five-polytope centred at `0` and centrally symmetric with `f₀ X = 18`, `F` is
a facet of type `A` (a *source*) and `C ≤ F` a square (a face of rank `3` with four vertices).

* `CentralAt.exists_omittedPair_of_source` (nine pair source (a)): `f₀ F = 8`, and the vertex
  set of `X` is `V(F) ∪ -V(F) ∪ {w, -w}`.
* `PolytopeSet.exists_prismRidges_of_square` (b): exactly two ridges `P ≠ P'` between `C` and `F`;
  both have six vertices, `P ∩ P' = C` and `V(P) ∪ V(P') = V(F)`.
* `CentralAt.ncard_extremePoints_inter_neighbours_le` (c): the neighbours `G, G'` of `F` across
  `P, P'` satisfy `f₀ (G ∩ G') ≤ 5`.
* source triangles (b), (c): `CentralAt.ncard_extremePoints_qpRidge`,
  `CentralAt.seven_le_ncard_of_qpRidge_le`, `PolytopeSet.eq_of_le_of_ncard_eq_four` and
  `CentralAt.eq_of_combEquiv_of_facetMult_eq_three`. Clause (a) is
  `PolytopeSet.exists_qpRidge_of_natCard_facets_eq_three` with `P, P', G, G'` as above; clause (d)
  is assembled elsewhere.
* source triangles (e): `CentralAt.ncard_inter_add_ncard_inter_neg_le_nine`.

Each declaration takes only the hypotheses it uses; in particular `FiniteDimensional ℝ E` is never
needed, since `finrank ℝ E = 5` already gives it.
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

/-- A face of rank at most `2` has at most two vertices. -/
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

/-- A face of rank `finrank E` of a full-dimensional set is proper. -/
private theorem coe_ne_of_rank_eq (hfull : FullDim X) {G : Face X} (hG : G.rank = finrank ℝ E)
    (hd : 1 ≤ finrank ℝ E) : (G : Set E) ≠ X := by
  have hne : (G : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff, hG]
    omega
  intro h
  have := Face.rank_eq_finrank_vectorSpan_add_one G hne
  rw [hG, h, ← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top] at this
  omega

/-- The vertices of a face of `X` are the vertices of `X` that it contains. -/
private theorem mem_extremePoints_iff (F : Face X) {x : E} :
    x ∈ extremePoints ℝ (F : Set E) ↔ x ∈ (F : Set E) ∧ x ∈ extremePoints ℝ X :=
  Set.ext_iff.1 F.isFaceOf.extremePoints_eq x

/-- A polytope of type `A` has `8` vertices. -/
private theorem ncard_extremePoints_of_combEquiv_A {Y : Set E} (hY : PolytopeSet Y)
    (hA : CombEquiv Y (simplexModel 3 ×ˢ simplexModel 1)) : (extremePoints ℝ Y).ncard = 8 := by
  rw [← hY.natCard_rank_eq_one]
  exact (CombEquiv.typeA_faces hY hA).1.1

/-- In a facet `H` of type `A`, a ridge containing a square has six vertices
(type A ridges (b), through `Face.ofFace`). -/
private theorem ncard_extremePoints_eq_six_of_combEquiv_A (hX : PolytopeSet X) {H C R : Face X}
    (hH : CombEquiv (H : Set E) (simplexModel 3 ×ˢ simplexModel 1)) (hC : C.rank = 3)
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hR : R.rank = 4) (hCR : C ≤ R) (hRH : R ≤ H) :
    (extremePoints ℝ (R : Set E)).ncard = 6 := by
  obtain ⟨C', rfl⟩ := Face.exists_ofFace_eq H C (hCR.trans hRH)
  obtain ⟨R', rfl⟩ := Face.exists_ofFace_eq H R hRH
  have hH' : PolytopeSet (H : Set E) := H.isFaceOf.polytopeSet hX
  exact (CombEquiv.typeA_ridges hH' hH).2.2.1 C' R' hC hC4 hCR hR

/-- `-a = a` forces `a = 0` in a real vector space. -/
private theorem eq_zero_of_neg_eq_self {a : E} (h : -a = a) : a = 0 := by
  have : (2 : ℝ) • a = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    simp
  simpa using this

/-! ### Nine pair source (a) -/

/-- **Nine pair source (a)**: a source `F` of `X` has eight vertices, and the vertices of `X`
are those of `F`, those of `-F`, and one antipodal pair `±w`. -/
theorem CentralAt.exists_omittedPair_of_source (hX : PolytopeSet X) (hc : CentralAt 0 X)
    (h18 : (extremePoints ℝ X).ncard = 18) {F : Face X}
    (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) :
    (extremePoints ℝ (F : Set E)).ncard = 8 ∧ ∃ w ∈ extremePoints ℝ X, w ∉ (F : Set E) ∧
      -w ∉ (F : Set E) ∧ ∀ x ∈ extremePoints ℝ X,
        x ∈ (F : Set E) ∨ -x ∈ (F : Set E) ∨ x = w ∨ x = -w := by
  have h8 : (extremePoints ℝ (F : Set E)).ncard = 8 :=
    ncard_extremePoints_of_combEquiv_A (F.isFaceOf.polytopeSet hX) hA
  refine ⟨h8, ?_⟩
  have hVfin : (extremePoints ℝ X).Finite := hX.extremePoints_finite
  have hFfin : (extremePoints ℝ (F : Set E)).Finite :=
    (F.isFaceOf.polytopeSet hX).extremePoints_finite
  have hFX : (F : Set E) ≠ X := fun h ↦ by
    have := congrArg (fun S ↦ (extremePoints ℝ S).ncard) h
    simp only [h8, h18] at this
    omega
  have hXne : X ≠ {0} := fun h ↦ by
    rw [h, extremePoints_singleton, ncard_singleton] at h18
    omega
  have h0 := hc.zero_notMem_extremePoints hXne
  -- the sets `V(F)` and `-V(F)` are disjoint subsets of `V(X)`
  have hsub : extremePoints ℝ (F : Set E) ⊆ extremePoints ℝ X := fun x hx ↦
    ((mem_extremePoints_iff F).1 hx).2
  have hsub' : -extremePoints ℝ (F : Set E) ⊆ extremePoints ℝ X := fun x hx ↦ by
    rw [← hc.neg_extremePoints]
    exact neg_subset_neg.2 hsub hx
  have hdisj : Disjoint (extremePoints ℝ (F : Set E)) (-extremePoints ℝ (F : Set E)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have hx' : -x ∈ extremePoints ℝ (F : Set E) := by simpa using hx'
    exact hFX (hc.eq_of_mem_of_neg_mem F.isFaceOf ((mem_extremePoints_iff F).1 hx).1
      ((mem_extremePoints_iff F).1 hx').1)
  set T := extremePoints ℝ X \ (extremePoints ℝ (F : Set E) ∪ -extremePoints ℝ (F : Set E))
    with hT
  have hTcard : T.ncard = 2 := by
    have hU : (extremePoints ℝ (F : Set E) ∪ -extremePoints ℝ (F : Set E)).ncard = 16 := by
      rw [ncard_union_eq hdisj hFfin hFfin.neg, ncard_neg, h8]
    rw [hT, ncard_sdiff (union_subset hsub hsub') (hFfin.union hFfin.neg), h18, hU]
  have hTneg : ∀ x ∈ T, -x ∈ T := by
    rintro x ⟨hx, hx'⟩
    refine ⟨by simpa [hc.neg_extremePoints] using neg_mem_neg.2 hx, fun h ↦ hx' ?_⟩
    rcases h with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl (by simpa using h)
  obtain ⟨a, b, hab, hTab⟩ := (ncard_eq_two).1 hTcard
  have ha : a ∈ T := hTab ▸ mem_insert _ _
  have hna : -a ∈ T := hTneg a ha
  have hne : -a ≠ a := fun h ↦ h0 (eq_zero_of_neg_eq_self h ▸ ha.1)
  have hT' : ∀ x ∈ T, x = a ∨ x = -a := fun x hx ↦ by
    have hmem : ∀ y ∈ T, y = a ∨ y = b := fun y hy ↦ by simpa [hTab] using hy
    rcases hmem x hx with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      rcases hmem (-a) hna with h' | h'
      · exact absurd h' hne
      · rw [h, h']
  have hFa : a ∉ (F : Set E) := fun h ↦ ha.2 (Or.inl ((mem_extremePoints_iff F).2 ⟨h, ha.1⟩))
  have hFna : -a ∉ (F : Set E) := fun h ↦
    hna.2 (Or.inl ((mem_extremePoints_iff F).2 ⟨h, hna.1⟩))
  refine ⟨a, ha.1, hFa, hFna, fun x hx ↦ ?_⟩
  by_cases h1 : x ∈ extremePoints ℝ (F : Set E)
  · exact Or.inl ((mem_extremePoints_iff F).1 h1).1
  by_cases h2 : x ∈ -extremePoints ℝ (F : Set E)
  · have : -x ∈ extremePoints ℝ (F : Set E) := by simpa using h2
    exact Or.inr (Or.inl ((mem_extremePoints_iff F).1 this).1)
  exact Or.inr (Or.inr (hT' x ⟨hx, fun h ↦ h.elim h1 h2⟩))

/-! ### Nine pair source (b) -/

/-- **Nine pair source (b)**: a square `C` of a source `F` lies in exactly two ridges
`P ≠ P'` of `F`; both have six vertices, `P ∩ P' = C` and `V(P) ∪ V(P') = V(F)`. -/
theorem PolytopeSet.exists_prismRidges_of_square (hX : PolytopeSet X) {F C : Face X}
    (hF : F.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hCF : C ≤ F) :
    ∃ P P' : Face X, P ≠ P' ∧ P.rank = 4 ∧ P'.rank = 4 ∧ C ≤ P ∧ C ≤ P' ∧ P ≤ F ∧ P' ≤ F ∧
      (extremePoints ℝ (P : Set E)).ncard = 6 ∧ (extremePoints ℝ (P' : Set E)).ncard = 6 ∧
      (P : Set E) ∩ P' = C ∧
      extremePoints ℝ (F : Set E) = extremePoints ℝ (P : Set E) ∪ extremePoints ℝ (P' : Set E) ∧
      ∀ R : Face X, R.rank = 4 → C ≤ R → R ≤ F → R = P ∨ R = P' := by
  obtain ⟨hcard, hmid⟩ := Face.ncard_Ioo_eq_two hX hCF (by omega)
  obtain ⟨P, P', hPP', hI⟩ := ncard_eq_two.1 hcard
  have hP : P ∈ Ioo C F := hI ▸ mem_insert _ _
  have hP' : P' ∈ Ioo C F := hI ▸ mem_insert_of_mem _ (mem_singleton _)
  have hr := hmid P hP
  have hr' := hmid P' hP'
  have h6 := ncard_extremePoints_eq_six_of_combEquiv_A hX hA hC hC4 (R := P) (by omega) hP.1.le
    hP.2.le
  have h6' := ncard_extremePoints_eq_six_of_combEquiv_A hX hA hC hC4 (R := P') (by omega)
    hP'.1.le hP'.2.le
  have hinter : (P : Set E) ∩ P' = C :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hP.1.le hP'.1.le (by omega) (by omega) hPP'
  have hvinter := Face.extremePoints_inter_eq_of_rank_eq_add_one hX hP.1.le hP'.1.le (by omega)
    (by omega) hPP'
  have hpP : PolytopeSet (P : Set E) := P.isFaceOf.polytopeSet hX
  have hpP' : PolytopeSet (P' : Set E) := P'.isFaceOf.polytopeSet hX
  have h8 := ncard_extremePoints_of_combEquiv_A (F.isFaceOf.polytopeSet hX) hA
  refine ⟨P, P', hPP', by omega, by omega, hP.1.le, hP'.1.le, hP.2.le, hP'.2.le, h6, h6', hinter,
    ?_, fun R hR hCR hRF ↦ ?_⟩
  · refine (eq_of_subset_of_ncard_le (union_subset (fun x hx ↦ ?_) (fun x hx ↦ ?_)) ?_
      (F.isFaceOf.polytopeSet hX).extremePoints_finite).symm
    · exact (mem_extremePoints_iff F).2 (((mem_extremePoints_iff P).1 hx).imp_left (hP.2.le ·))
    · exact (mem_extremePoints_iff F).2 (((mem_extremePoints_iff P').1 hx).imp_left (hP'.2.le ·))
    · have := ncard_union_add_ncard_inter (extremePoints ℝ (P : Set E))
        (extremePoints ℝ (P' : Set E)) hpP.extremePoints_finite hpP'.extremePoints_finite
      rw [hvinter, h6, h6', hC4] at this
      omega
  · have hlt : C < R := lt_of_le_of_ne hCR fun h ↦ by rw [h] at hC; omega
    have hlt' : R < F := lt_of_le_of_ne hRF fun h ↦ by rw [h] at hR; omega
    have : R ∈ ({P, P'} : Set (Face X)) := hI ▸ ⟨hlt, hlt'⟩
    simpa using this

/-! ### Quadrilaterals in a five-vertex ridge, and the nine-pair bound -/

/-- **Source triangles (b)**, general form: a ridge with five vertices contains at most one
square. Two squares in it would meet in a face with at least three vertices but rank at most two. -/
theorem PolytopeSet.eq_of_le_of_ncard_eq_four (hX : PolytopeSet X) {Y C C' : Face X}
    (_hY : Y.rank = 4) (hY5 : (extremePoints ℝ (Y : Set E)).ncard = 5) (hC : C.rank = 3)
    (hC' : C'.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4)
    (hC'4 : (extremePoints ℝ (C' : Set E)).ncard = 4) (hCY : C ≤ Y) (hC'Y : C' ≤ Y) :
    C = C' := by
  by_contra hne
  let I : Face X := ⟨(C : Set E) ∩ C', C.isFaceOf.inter C'.isFaceOf⟩
  have hIC : I ≤ C := inter_subset_left
  have hIlt : I.rank < C.rank := by
    rcases hIC.lt_or_eq with h | h
    · exact Face.rank_strictMono hX h
    · exfalso
      refine hne (eq_of_le_of_rank_eq hX (fun x hx ↦ ?_) (hC.trans hC'.symm))
      exact (show x ∈ (I : Set E) from h.symm ▸ hx).2
  have hI2 := ncard_extremePoints_le_two hX I (by omega)
  have hVI : extremePoints ℝ (I : Set E) =
      extremePoints ℝ (C : Set E) ∩ extremePoints ℝ (C' : Set E) :=
    C.isFaceOf.extremePoints_inter C'.isFaceOf
  have hVY : ∀ K : Face X, K ≤ Y → extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ (Y : Set E) :=
    fun K hK x hx ↦ (mem_extremePoints_iff Y).2 (((mem_extremePoints_iff K).1 hx).imp_left (hK ·))
  have hfin : ∀ K : Face X, (extremePoints ℝ (K : Set E)).Finite := fun K ↦
    (K.isFaceOf.polytopeSet hX).extremePoints_finite
  have hU := ncard_le_ncard (union_subset (hVY C hCY) (hVY C' hC'Y)) (hfin Y)
  have := ncard_union_add_ncard_inter (extremePoints ℝ (C : Set E))
    (extremePoints ℝ (C' : Set E)) (hfin C) (hfin C')
  rw [← hVI] at this
  omega

namespace CentralAt

/-! ### Nine pair source (c) -/

/-- **Nine pair source (c)**: let `P ≠ P'` be the two prism ridges of the source `F` through
its square `C`, and `G ≠ F`, `G' ≠ F` facets through `P`, `P'`. Then `V(G ∩ G') ⊆ V(C) ∪ {εw}` for
one sign `ε`, so `f₀ (G ∩ G') ≤ 5`. -/
theorem ncard_extremePoints_inter_neighbours_le (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {F C : Face X} (hF : F.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hCF : C ≤ F)
    {P P' G G' : Face X} (hP : P.rank = 4) (hP' : P'.rank = 4) (hPP' : P ≠ P') (hCP : C ≤ P)
    (hCP' : C ≤ P') (hPF : P ≤ F) (hP'F : P' ≤ F) (hG : G.rank = 5) (hG' : G'.rank = 5)
    (hPG : P ≤ G) (hP'G' : P' ≤ G') (hGF : G ≠ F) (hG'F : G' ≠ F) :
    (extremePoints ℝ ((G : Set E) ∩ G')).ncard ≤ 5 := by
  obtain ⟨Q, Q', hQQ', -, -, -, -, -, -, -, -, hQQ'C, hVF, huniq⟩ :=
    hX.exists_prismRidges_of_square hF hA hC hC4 hCF
  -- `{P, P'} = {Q, Q'}`, by the uniqueness clause
  have hPPC : (P : Set E) ∩ P' = C ∧
      extremePoints ℝ (F : Set E) = extremePoints ℝ (P : Set E) ∪ extremePoints ℝ (P' : Set E) := by
    rcases huniq P hP hCP hPF with rfl | rfl <;> rcases huniq P' hP' hCP' hP'F with rfl | rfl
    · exact absurd rfl hPP'
    · exact ⟨hQQ'C, hVF⟩
    · exact ⟨by rw [inter_comm]; exact hQQ'C, by rw [hVF, union_comm]⟩
    · exact absurd rfl hPP'
  obtain ⟨w, -, -, -, hall⟩ := (CentralAt.exists_omittedPair_of_source hX hc h18 hA).2
  have hFG : (F : Set E) ∩ G = P :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hPF hPG (by omega) (by omega) hGF.symm
  have hFG' : (F : Set E) ∩ G' = P' :=
    Face.coe_inter_eq_of_rank_eq_add_one hX hP'F hP'G' (by omega) (by omega) hG'F.symm
  have hGX : (G : Set E) ≠ X := coe_ne_of_rank_eq hfull (by omega) (by omega)
  have hG'X : (G' : Set E) ≠ X := coe_ne_of_rank_eq hfull (by omega) (by omega)
  have hfin : ∀ K : Face X, (extremePoints ℝ (K : Set E)).Finite := fun K ↦
    (K.isFaceOf.polytopeSet hX).extremePoints_finite
  have hVGG : extremePoints ℝ ((G : Set E) ∩ G') =
      extremePoints ℝ (G : Set E) ∩ extremePoints ℝ (G' : Set E) :=
    G.isFaceOf.extremePoints_inter G'.isFaceOf
  let S : Set E := {x ∈ extremePoints ℝ ((G : Set E) ∩ G') | x = w ∨ x = -w}
  have hSfin : S.Finite := (hVGG ▸ (hfin G).inter_of_left _).subset fun x hx ↦ by
    simpa [hVGG] using hx.1
  have hS : S.ncard ≤ 1 := by
    refine (ncard_le_one hSfin).2 fun a ha b hb ↦ ?_
    have hmem : ∀ x ∈ S, x ∈ (G : Set E) := fun x hx ↦
      (((mem_inter_iff _ _ _).1 (extremePoints_subset hx.1))).1
    by_contra hab
    refine hGX (hc.eq_of_mem_of_neg_mem G.isFaceOf (x := w) ?_ ?_)
    · rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
      · exact absurd rfl hab
      · exact hmem _ ha
      · simpa using hmem _ hb
      · exact absurd rfl hab
    · rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
      · exact absurd rfl hab
      · exact hmem _ hb
      · simpa using hmem _ ha
      · exact absurd rfl hab
  have hsub : extremePoints ℝ ((G : Set E) ∩ G') ⊆ extremePoints ℝ (C : Set E) ∪ S := by
    intro x hx
    have hxG := (hVGG ▸ hx : x ∈ extremePoints ℝ (G : Set E) ∩ extremePoints ℝ (G' : Set E))
    have hxGs := ((mem_extremePoints_iff G).1 hxG.1)
    have hxG's := ((mem_extremePoints_iff G').1 hxG.2)
    rcases hall x hxGs.2 with h | h | h | h
    · refine Or.inl ((mem_extremePoints_iff C).2 ⟨?_, hxGs.2⟩)
      rw [← hPPC.1, ← hFG, ← hFG']
      exact ⟨⟨h, hxGs.1⟩, ⟨h, hxG's.1⟩⟩
    · exfalso
      have hnx : -x ∈ extremePoints ℝ (F : Set E) :=
        (mem_extremePoints_iff F).2 ⟨h, by rw [← hc.neg_extremePoints]; simpa using hxGs.2⟩
      rw [hPPC.2] at hnx
      rcases hnx with hn | hn
      · exact hGX (hc.eq_of_mem_of_neg_mem G.isFaceOf hxGs.1
          (hPG ((mem_extremePoints_iff P).1 hn).1))
      · exact hG'X (hc.eq_of_mem_of_neg_mem G'.isFaceOf hxG's.1
          (hP'G' ((mem_extremePoints_iff P').1 hn).1))
    · exact Or.inr ⟨hx, Or.inl h⟩
    · exact Or.inr ⟨hx, Or.inr h⟩
  calc (extremePoints ℝ ((G : Set E) ∩ G')).ncard
      ≤ (extremePoints ℝ (C : Set E) ∪ S).ncard := ncard_le_ncard hsub ((hfin C).union hSfin)
    _ ≤ (extremePoints ℝ (C : Set E)).ncard + S.ncard := ncard_union_le _ _
    _ ≤ 5 := by omega

/-! ### Source triangles (a)-(c) -/

/-- The triangular link of a source square `C` with `q_C = 3` (source triangles (a), (b)):
the facets through `C` are `F, G, G'`, the ridge `Y = G ∩ G'` is the only ridge through `C` outside
`F`, it has five vertices, and `G, G'` have at least seven. -/
private theorem exists_triangle_link (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18) {F C : Face X}
    (hF : F.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hCF : C ≤ F)
    (hq : facetMult X (C : Set E) = 3) :
    ∃ G G' Y : Face X, G.rank = 5 ∧ G'.rank = 5 ∧ Y.rank = 4 ∧ C ≤ Y ∧ Y ≤ G ∧ Y ≤ G' ∧
      ¬ Y ≤ F ∧ (extremePoints ℝ (Y : Set E)).ncard = 5 ∧ 7 ≤ (extremePoints ℝ (G : Set E)).ncard ∧
      7 ≤ (extremePoints ℝ (G' : Set E)).ncard ∧
      (∀ H : Face X, H.rank = 5 → C ≤ H → H = F ∨ H = G ∨ H = G') ∧
      ∀ R : Face X, R.rank = 4 → C ≤ R → ¬ R ≤ F → R = Y := by
  obtain ⟨P, P', hPP', hP, hP', hCP, hCP', hPF, hP'F, h6, h6', -, -, -⟩ :=
    hX.exists_prismRidges_of_square hF hA hC hC4 hCF
  obtain ⟨G, ⟨hG, hPG, hGF⟩, -⟩ := existsUnique_ridge_neighbour hX hfull (by omega) (F := F)
    (R := P) (by omega) (by omega) hPF
  obtain ⟨G', ⟨hG', hP'G', hG'F⟩, -⟩ := existsUnique_ridge_neighbour hX hfull (by omega) (F := F)
    (R := P') (by omega) (by omega) hP'F
  replace hG : G.rank = 5 := by omega
  replace hG' : G'.rank = 5 := by omega
  have hdim : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  obtain ⟨Y, hY, hYGG, hYF, hall, huniq⟩ := hX.exists_qpRidge_of_natCard_facets_eq_three hdim
    (by omega : C.rank + 2 = 5) hF hCF (by omega : P.rank + 1 = 5) (by omega : P'.rank + 1 = 5)
    hPP' hCP hCP' hPF hP'F hG hG' hPG hP'G' hGF hG'F ((facetMult_coe C).symm.trans hq)
  have hYG : Y ≤ G := fun x hx ↦ (hYGG ▸ hx : x ∈ (G : Set E) ∩ G').1
  have hYG' : Y ≤ G' := fun x hx ↦ (hYGG ▸ hx : x ∈ (G : Set E) ∩ G').2
  have hCY : C ≤ Y := fun x hx ↦ show x ∈ (Y : Set E) from hYGG ▸
    (⟨hCP.trans hPG hx, hCP'.trans hP'G' hx⟩ : x ∈ (G : Set E) ∩ G')
  have hfin : ∀ K : Face X, (extremePoints ℝ (K : Set E)).Finite := fun K ↦
    (K.isFaceOf.polytopeSet hX).extremePoints_finite
  have hY5 : (extremePoints ℝ (Y : Set E)).ncard = 5 := by
    have hle : (extremePoints ℝ (Y : Set E)).ncard ≤ 5 := by
      rw [show (Y : Set E) = (G : Set E) ∩ G' from hYGG]
      exact ncard_extremePoints_inter_neighbours_le hX hfull hc h5 h18 hF hA hC hC4 hCF hP hP'
        hPP' hCP hCP' hPF hP'F hG hG' hPG hP'G' hGF hG'F
    have hlt : C < Y := lt_of_le_of_ne hCY fun h ↦ by rw [h] at hC; omega
    have := ncard_lt_ncard (Face.extremePoints_ssubset_of_lt hX hlt) (hfin Y)
    omega
  have h7 : ∀ (K : Face X) (Z : Face X), Z.rank = 4 → (extremePoints ℝ (Z : Set E)).ncard = 6 →
      Z ≤ K → K.rank = 5 → 7 ≤ (extremePoints ℝ (K : Set E)).ncard := fun K Z hZ hZ6 hZK hK ↦ by
    have hlt : Z < K := lt_of_le_of_ne hZK fun h ↦ by rw [h] at hZ; omega
    have := ncard_lt_ncard (Face.extremePoints_ssubset_of_lt hX hlt) (hfin K)
    omega
  exact ⟨G, G', Y, hG, hG', by omega, hCY, hYG, hYG', hYF, hY5, h7 G P hP h6 hPG hG,
    h7 G' P' hP' h6' hP'G' hG', hall, fun R hR ↦ huniq R (by omega)⟩

/-- **Source triangles (b)**: if the source square `C` lies in exactly three facets, the only
ridge through `C` outside the source `F` has five vertices. -/
theorem ncard_extremePoints_qpRidge (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18) {F C : Face X}
    (hF : F.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hCF : C ≤ F)
    (hq : facetMult X (C : Set E) = 3) {Y : Face X} (hY : Y.rank = 4) (hCY : C ≤ Y)
    (hYF : ¬ Y ≤ F) : (extremePoints ℝ (Y : Set E)).ncard = 5 := by
  obtain ⟨-, -, Y₀, -, -, -, -, -, -, -, hY₀5, -, -, -, huniq⟩ :=
    exists_triangle_link hX hfull hc h5 h18 hF hA hC hC4 hCF hq
  rw [huniq Y hY hCY hYF]
  exact hY₀5

/-- **Source triangles (b)**: if the source square `C` lies in exactly three facets, every
facet through the ridge `Y ⊄ F` has at least seven vertices. -/
theorem seven_le_ncard_of_qpRidge_le (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18) {F C : Face X}
    (hF : F.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hCF : C ≤ F)
    (hq : facetMult X (C : Set E) = 3) {Y H : Face X} (hY : Y.rank = 4) (hCY : C ≤ Y)
    (hYF : ¬ Y ≤ F) (hH : H.rank = 5) (hYH : Y ≤ H) : 7 ≤ (extremePoints ℝ (H : Set E)).ncard := by
  obtain ⟨G, G', Y₀, -, -, -, -, -, -, -, -, hG7, hG'7, hall, huniq⟩ :=
    exists_triangle_link hX hfull hc h5 h18 hF hA hC hC4 hCF hq
  have hY₀ := huniq Y hY hCY hYF
  subst hY₀
  rcases hall H hH (hCY.trans hYH) with rfl | rfl | rfl
  · exact absurd hYH hYF
  · exact hG7
  · exact hG'7

/-- **Source triangles (c)**: if the source square `C` lies in exactly three facets, the
source `F` is the only facet of type `A` through `C`. -/
theorem eq_of_combEquiv_of_facetMult_eq_three (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (h18 : (extremePoints ℝ X).ncard = 18)
    {F C : Face X} (hF : F.rank = 5) (hA : CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hCF : C ≤ F)
    (hq : facetMult X (C : Set E) = 3) {H : Face X} (hH : H.rank = 5) (hCH : C ≤ H)
    (hHA : CombEquiv (H : Set E) (simplexModel 3 ×ˢ simplexModel 1)) : H = F := by
  obtain ⟨G, G', Y, -, -, hY, hCY, hYG, hYG', -, hY5, -, -, hall, -⟩ :=
    exists_triangle_link hX hfull hc h5 h18 hF hA hC hC4 hCF hq
  have h6 : ∀ K : Face X, Y ≤ K → CombEquiv (K : Set E) (simplexModel 3 ×ˢ simplexModel 1) →
      False := fun K hYK hK ↦ by
    have := ncard_extremePoints_eq_six_of_combEquiv_A hX hK hC hC4 hY hCY hYK
    omega
  rcases hall H hH hCH with h | h | h
  · exact h
  · subst h
    exact (h6 H hYG hHA).elim
  · subst h
    exact (h6 H hYG' hHA).elim

/-- **Source triangles (e)**: for proper faces `G, H` of `X` with `f₀ X = 18`,
`f₀ (G ∩ H) + f₀ (G ∩ -H) ≤ 9`: both sets of vertices are labelled by the nine antipodal
representatives. -/
theorem ncard_inter_add_ncard_inter_neg_le_nine (hX : PolytopeSet X) (hc : CentralAt 0 X)
    (h18 : (extremePoints ℝ X).ncard = 18) {G H : Face X} (hGX : (G : Set E) ≠ X)
    (hHX : (H : Set E) ≠ X) :
    (extremePoints ℝ ((G : Set E) ∩ H)).ncard + (extremePoints ℝ ((G : Set E) ∩ -(H : Set E))).ncard
      ≤ 9 := by
  obtain ⟨v, hv⟩ := hc.exists_isAntipodalReps_fin hX (n := 9) (by omega)
  rw [hv.ncard_inter_add_ncard_inter_neg_eq hc hGX hHX]
  exact (Finset.card_le_univ _).trans (by simp)

end CentralAt

end KalaiD5
