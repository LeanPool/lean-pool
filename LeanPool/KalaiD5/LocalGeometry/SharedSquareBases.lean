/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.Counting.RidgeMoments
public import LeanPool.KalaiD5.Counting.VertexDegree
public import LeanPool.KalaiD5.Geometry.FaceInterval
public import LeanPool.KalaiD5.LocalGeometry.PrismFaces

/-!
# Shared square bases

Let `X` be a polytope of dimension `4` with at most eight vertices, `Q₁ ≠ Q₂` square-pyramid facets
(five vertices, five facets) and `C` a square (rank `3`, four vertices) with `C ≤ Q₁`, `C ≤ Q₂`.
Write `V(F)` for `extremePoints ℝ (F : Set E)`. For a facet `R` with six vertices:
* `PolytopeSet.ncard_extremePoints_eq_eight_of_shared_base` (a): `|V(X)| = 8`, `R ∩ Q₁` and `R ∩ Q₂`
  have three vertices each and `R ∩ Q₁ ∩ Q₂` has two;
* `PolytopeSet.ten_le_natCard_edges_of_shared_base` (b): `R` has at least ten edges;
* `PolytopeSet.not_combEquiv_prism_of_shared_base` (b): `R` is not a triangular prism.

The proof follows Steps 1-5 below. Step 1 is `pyramid_ncard_le_three`: the excess
`Δ₂(Q_i) = 1` (`twoFaceExcess_eq_of_finrank_eq_three`) is carried by the base `C`, so every other
proper face of `Q_i` has at most three vertices. Step 2 is the diamond property for `C`. Step 3 is
the size count `ncard_counting`, Step 4 identifies faces by their vertex numbers
(`rank_eq_of_ncard_eq_two`, `rank_eq_of_ncard_eq_three`), and Step 5 combines the two triangles
`R ∩ Q₁`, `R ∩ Q₂`, which share an edge, with the squares of a prism (`CombEquiv.prism_faces`,
`CombEquiv.exists_prism_labelling`) and the diamond property for that edge.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Faces and their vertex numbers -/

/-- Two faces of a polytope, one below the other, with the same rank are equal. -/
private theorem eq_of_le_of_rank_eq (hX : PolytopeSet X) {A B : Face X} (hAB : A ≤ B)
    (h : A.rank = B.rank) : A = B :=
  hAB.lt_or_eq.resolve_left fun hlt ↦ by have := Face.rank_strictMono hX hlt; omega

/-- A face of rank at most `2` has at most as many vertices as its rank. -/
private theorem ncard_extremePoints_le_rank (hX : PolytopeSet X) (K : Face X) (hK : K.rank ≤ 2) :
    (extremePoints ℝ (K : Set E)).ncard ≤ K.rank := by
  rcases (show K.rank = 0 ∨ K.rank = 1 ∨ K.rank = 2 by omega) with h | h | h
  · rw [(Face.rank_eq_zero_iff K).1 h, extremePoints_empty, ncard_empty]
    exact Nat.zero_le _
  · obtain ⟨v, -, hv⟩ := (Face.rank_eq_one_iff hX K).1 h
    rw [hv, extremePoints_singleton, ncard_singleton, h]
  · obtain ⟨v, -, w, -, hvw, hvw'⟩ := (Face.rank_eq_two_iff hX K).1 h
    rw [hvw', extremePoints_segment, ncard_pair hvw, h]

/-- A face has at least as many vertices as its rank (the cnt in faces lemma (e)). -/
private theorem rank_le_ncard_extremePoints (hX : PolytopeSet X) (K : Face X) :
    K.rank ≤ (extremePoints ℝ (K : Set E)).ncard := by
  rcases (K : Set E).eq_empty_or_nonempty with h | h
  · rw [(Face.rank_eq_zero_iff K).2 h]
    exact Nat.zero_le _
  · have := PolytopeSet.finrank_vectorSpan_add_one_le_ncard (K.isFaceOf.polytopeSet hX) h
    rw [Face.rank_eq_finrank_vectorSpan_add_one K h]
    exact this

/-- A face with exactly two vertices has rank `2`. -/
private theorem rank_eq_of_ncard_eq_two (hX : PolytopeSet X) {K : Face X}
    (h : (extremePoints ℝ (K : Set E)).ncard = 2) : K.rank = 2 := by
  have h1 := rank_le_ncard_extremePoints hX K
  by_contra h2
  have := ncard_extremePoints_le_rank hX K (by omega)
  omega

/-- A face with exactly three vertices has rank `3`. -/
private theorem rank_eq_of_ncard_eq_three (hX : PolytopeSet X) {K : Face X}
    (h : (extremePoints ℝ (K : Set E)).ncard = 3) : K.rank = 3 := by
  have h1 := rank_le_ncard_extremePoints hX K
  by_contra h2
  have := ncard_extremePoints_le_rank hX K (by omega)
  omega

/-! ### Step 1: the pyramids -/

/-- **Step 1** of the QQ price theorem: let `Q` be a facet of a polytope `X` with five vertices and
five facets, and `C ≤ Q` a square. Then every face `G ≤ Q` other than `Q` and `C` has at most three
vertices: the excess `Δ₂(Q) = 1` is carried by `C`. -/
private theorem ncard_extremePoints_le_three_of_pyramid (hX : PolytopeSet X) {Q C G : Face X}
    (hQ : Q.rank = 4)
    (hS : (extremePoints ℝ (Q : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q : Set E) // K.rank = 3} = 5)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hCQ : C ≤ Q) (hGQ : G ≤ Q)
    (hGQ' : G ≠ Q) (hGC : G ≠ C) : (extremePoints ℝ (G : Set E)).ncard ≤ 3 := by
  classical
  have hrG : G.rank < 4 := hQ ▸ Face.rank_strictMono hX (lt_of_le_of_ne hGQ hGQ')
  by_cases h2 : G.rank ≤ 2
  · have := ncard_extremePoints_le_rank hX G h2
    omega
  have hG3 : G.rank = 3 := by omega
  have hQP : PolytopeSet (Q : Set E) := Q.isFaceOf.polytopeSet hX
  have hd : finrank ℝ (vectorSpan ℝ (Q : Set E)) = 3 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one Q hQ
  have hexc : twoFaceExcess (Q : Set E) = 1 := by
    rw [PolytopeSet.twoFaceExcess_eq_of_finrank_eq_three hQP hd, hS.1, hS.2]
    norm_num
  obtain ⟨C', hC'⟩ := Face.exists_ofFace_eq Q C hCQ
  obtain ⟨G', hG'⟩ := Face.exists_ofFace_eq Q G hGQ
  have hC'c : (C' : Set E) = C := by rw [← hC']; rfl
  have hG'c : (G' : Set E) = G := by rw [← hG']; rfl
  have hC'r : C'.rank = 3 := by rw [← hC]; rw [← hC']; simp
  have hG'r : G'.rank = 3 := by rw [← hG3]; rw [← hG']; simp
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
  have hne : (⟨C', hC'r⟩ : {K : Face (Q : Set E) // K.rank = 3}) ≠ ⟨G', hG'r⟩ := by
    intro h
    apply hGC
    have := congrArg Subtype.val h
    rw [← hG', ← hC'] at *
    exact (congrArg (Face.ofFace Q) this).symm
  have hle : f ⟨C', hC'r⟩ + f ⟨G', hG'r⟩ ≤ ∑ K, f K := by
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun K _ _ ↦ hnonneg K
  have hfC : f ⟨C', hC'r⟩ = 1 := by
    simp only [hf]
    rw [hC'c, hC4]
    norm_num
  have hfG := hnonneg ⟨G', hG'r⟩
  rw [hsum, hfC] at hle
  simp only [hf] at hle hfG
  rw [hG'c] at hle hfG
  omega

/-- Two square-pyramid facets of a polytope with a common square `C` meet exactly in `C`: a face
between `C` and `Q₁` has rank `3` or `4`, and rank `4` forces `Q₁ = Q₂`. -/
private theorem inter_eq_of_shared_base (hX : PolytopeSet X) {Q₁ Q₂ C : Face X}
    (hQ₁ : Q₁.rank = 4) (hQ₂ : Q₂.rank = 4) (hne : Q₁ ≠ Q₂) (hC : C.rank = 3) (hC₁ : C ≤ Q₁)
    (hC₂ : C ≤ Q₂) : (Q₁ : Set E) ∩ Q₂ = C := by
  set G : Face X := ⟨(Q₁ : Set E) ∩ Q₂, Q₁.isFaceOf.inter Q₂.isFaceOf⟩ with hG
  have hCG : C ≤ G := fun x hx ↦ ⟨hC₁ hx, hC₂ hx⟩
  have hG₁ : G ≤ Q₁ := fun x hx ↦ hx.1
  have hG₂ : G ≤ Q₂ := fun x hx ↦ hx.2
  have hmono := (Face.rank_strictMono hX).monotone
  have h1 := hmono hCG
  have h2 := hmono hG₁
  by_cases h4 : G.rank = 4
  · have e₁ : G = Q₁ := eq_of_le_of_rank_eq hX hG₁ (by omega)
    have e₂ : G = Q₂ := eq_of_le_of_rank_eq hX hG₂ (by omega)
    exact absurd (e₁.symm.trans e₂) hne
  · have := eq_of_le_of_rank_eq hX hCG (by omega)
    exact congrArg (fun F : Face X ↦ (F : Set E)) this.symm

/-! ### Step 3: size counting -/

/-- **Step 3** of the QQ price theorem, on finite sets: in a set `V` of at most eight points, let
`B₁, B₂`
have five points and meet in a set `c` of four points, and let `A` have six points and meet each
`B_i` in at most three. Then `V` has eight points, `A` meets each `B_i` in three and `c` in two. -/
private theorem ncard_counting {α : Type*} {V A B₁ B₂ c : Set α} (hV : V.Finite) (hA : A ⊆ V)
    (hB₁ : B₁ ⊆ V) (hB₂ : B₂ ⊆ V) (hc : B₁ ∩ B₂ = c) (hV8 : V.ncard ≤ 8) (hA6 : A.ncard = 6)
    (hB₁5 : B₁.ncard = 5) (hB₂5 : B₂.ncard = 5) (hc4 : c.ncard = 4) (h₁ : (A ∩ B₁).ncard ≤ 3)
    (h₂ : (A ∩ B₂).ncard ≤ 3) :
    V.ncard = 8 ∧ (A ∩ B₁).ncard = 3 ∧ (A ∩ B₂).ncard = 3 ∧ (A ∩ B₁ ∩ B₂).ncard = 2 := by
  have hfA := hV.subset hA
  have hf1 := hV.subset hB₁
  have hf2 := hV.subset hB₂
  have hcB₁ : c ⊆ B₁ := hc ▸ inter_subset_left
  have hcB₂ : c ⊆ B₂ := hc ▸ inter_subset_right
  have hfc : c.Finite := hf1.subset hcB₁
  have hAc : A ∩ B₁ ∩ B₂ = A ∩ c := by rw [← hc, inter_assoc]
  have hinter : A ∩ B₁ ∩ (A ∩ B₂) = A ∩ c := by
    rw [← hc]
    ext x
    simp only [mem_inter_iff]
    tauto
  have hdist : A ∩ (B₁ ∪ B₂) = A ∩ B₁ ∪ A ∩ B₂ := inter_union_distrib_left _ _ _
  have hU : (B₁ ∪ B₂).ncard + c.ncard = B₁.ncard + B₂.ncard := by
    rw [← hc]
    exact ncard_union_add_ncard_inter _ _ hf1 hf2
  have hAB := ncard_union_add_ncard_inter (A ∩ B₁) (A ∩ B₂) (hfA.subset inter_subset_left)
    (hfA.subset inter_subset_left)
  have hAU := ncard_union_add_ncard_inter A (B₁ ∪ B₂) hfA (hf1.union hf2)
  have hle : (A ∪ (B₁ ∪ B₂)).ncard ≤ V.ncard :=
    ncard_le_ncard (union_subset hA (union_subset hB₁ hB₂)) hV
  have hk : ∀ B : Set α, B ⊆ V → c ⊆ B → B.ncard = 5 → (A ∩ c).ncard ≤ (A ∩ B).ncard ∧
      (A ∩ B).ncard ≤ (A ∩ c).ncard + 1 := fun B hBV hcB hB5 ↦ by
    refine ⟨ncard_le_ncard (inter_subset_inter_right _ hcB) (hfA.subset inter_subset_left), ?_⟩
    have hsub : A ∩ B ⊆ (A ∩ c) ∪ (B \ c) := by
      rintro x ⟨hxA, hxB⟩
      by_cases hxc : x ∈ c
      · exact Or.inl ⟨hxA, hxc⟩
      · exact Or.inr ⟨hxB, hxc⟩
    have h1 := ncard_le_ncard hsub ((hfA.subset inter_subset_left).union ((hV.subset hBV).sdiff))
    have h2 := ncard_union_le (A ∩ c) (B \ c)
    have h3 : (B \ c).ncard = 1 := by rw [ncard_sdiff hcB hfc]; omega
    omega
  obtain ⟨hk1, hk1'⟩ := hk B₁ hB₁ hcB₁ hB₁5
  obtain ⟨hk2, hk2'⟩ := hk B₂ hB₂ hcB₂ hB₂5
  rw [hinter, hdist] at *
  rw [hAc]
  omega

/-! ### Step 2: a facet meets a pyramid in at most three vertices -/

/-- The vertices of a face are vertices of the ambient polytope. -/
private theorem extremePoints_face_subset (F : Face X) :
    extremePoints ℝ (F : Set E) ⊆ extremePoints ℝ X := fun _ hx ↦
  (Set.ext_iff.1 F.isFaceOf.extremePoints_eq _ |>.1 hx).2

/-- The vertices of two faces of `X` that lie in both faces are the vertices of their
intersection. -/
private theorem extremePoints_inter_face (F G : Face X) :
    extremePoints ℝ ((F : Set E) ∩ G) = extremePoints ℝ (F : Set E) ∩ extremePoints ℝ (G : Set E) :=
  F.isFaceOf.extremePoints_inter G.isFaceOf

/-- A two-element set has no three distinct elements. -/
private theorem false_of_three_mem {α : Type*} {s : Set α} (hs : s.ncard = 2) {a b c : α}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  obtain ⟨x, y, -, rfl⟩ := Set.ncard_eq_two.1 hs
  simp only [mem_insert_iff, mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp_all

/-- **Step 2** of the QQ price theorem: a face `R` of rank `4` of a polytope of dimension `4` that
is not
one of the two facets above `C`, and has six vertices, meets a pyramid `Q ≥ C` in at most three
vertices. -/
private theorem ncard_inter_le_three (hX : PolytopeSet X) {Q C R : Face X} (hQ : Q.rank = 4)
    (hS : (extremePoints ℝ (Q : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q : Set E) // K.rank = 3} = 5)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hCQ : C ≤ Q)
    (hR : R.rank = 4) (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6) (hCR : ¬ C ≤ R) :
    (extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (Q : Set E)).ncard ≤ 3 := by
  set G : Face X := ⟨(R : Set E) ∩ Q, R.isFaceOf.inter Q.isFaceOf⟩ with hG
  have hGQ : G ≤ Q := fun x hx ↦ hx.2
  have hGQ' : G ≠ Q := by
    intro h
    have hQR : Q ≤ R := fun x hx ↦ (h ▸ hx : x ∈ G).1
    have := eq_of_le_of_rank_eq hX hQR (by omega)
    rw [this, hR6] at hS
    omega
  have hGC : G ≠ C := fun h ↦ hCR (h ▸ fun x hx ↦ hx.1)
  have := ncard_extremePoints_le_three_of_pyramid hX hQ hS hC hC4 hCQ hGQ hGQ' hGC
  rwa [← extremePoints_inter_face R Q]

namespace PolytopeSet

/-- **Part (a)**: let `X` be a four-polytope with at most eight vertices, `Q₁ ≠ Q₂`
square-pyramid facets (five vertices and five facets each) sharing the square `C`, and `R` a facet
with six vertices. Then `X` has eight vertices, `R ∩ Q₁` and `R ∩ Q₂` have three vertices each, and
`R ∩ Q₁ ∩ Q₂` has two (so, by `rank_eq_of_ncard_eq_three` and `rank_eq_of_ncard_eq_two`, the first
two are triangles and the last an edge). -/
theorem ncard_extremePoints_eq_eight_of_shared_base (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard ≤ 8)
    {Q₁ Q₂ C : Face X} (hQ₁ : Q₁.rank = 4) (hQ₂ : Q₂.rank = 4) (hne : Q₁ ≠ Q₂)
    (hS₁ : (extremePoints ℝ (Q₁ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₁ : Set E) // K.rank = 3} = 5)
    (hS₂ : (extremePoints ℝ (Q₂ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₂ : Set E) // K.rank = 3} = 5)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hC₁ : C ≤ Q₁)
    (hC₂ : C ≤ Q₂) (R : Face X) (hR : R.rank = 4)
    (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6) :
    (extremePoints ℝ X).ncard = 8 ∧ (extremePoints ℝ ((R : Set E) ∩ Q₁)).ncard = 3 ∧
      (extremePoints ℝ ((R : Set E) ∩ Q₂)).ncard = 3 ∧
      (extremePoints ℝ ((R : Set E) ∩ Q₁ ∩ Q₂)).ncard = 2 := by
  have hXne : X.Nonempty :=
    (Face.nonempty_of_rank_eq_add_one Q₁ (k := 3) hQ₁).mono Q₁.isFaceOf.isExtreme.subset
  set T : Face X := ⟨X, IsFaceOf.self hX.convex⟩ with hT
  have hTr : T.rank = 5 := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one T hXne]
    exact congrArg (· + 1) h4
  have hdiamond := Face.ncard_covers_eq_two_of_rank_add_two hX C (by rw [hC]; exact hTr.symm)
  have hC₁' : C < Q₁ := lt_of_le_of_ne hC₁ fun h ↦ by rw [h] at hC; omega
  have hC₂' : C < Q₂ := lt_of_le_of_ne hC₂ fun h ↦ by rw [h] at hC; omega
  have hCR : ¬ C ≤ R := fun hCR ↦ by
    have hCR' : C < R := lt_of_le_of_ne hCR fun h ↦ by rw [h] at hC; omega
    have hR₁ : R ≠ Q₁ := fun h ↦ by rw [h, hS₁.1] at hR6; omega
    have hR₂ : R ≠ Q₂ := fun h ↦ by rw [h, hS₂.1] at hR6; omega
    exact false_of_three_mem hdiamond (a := R) (b := Q₁) (c := Q₂) ⟨hCR', by omega⟩
      ⟨hC₁', by omega⟩ ⟨hC₂', by omega⟩ hR₁ hR₂ hne
  have h₁ := ncard_inter_le_three hX hQ₁ hS₁ hC hC4 hC₁ hR hR6 hCR
  have h₂ := ncard_inter_le_three hX hQ₂ hS₂ hC hC4 hC₂ hR hR6 hCR
  have hinter := inter_eq_of_shared_base hX hQ₁ hQ₂ hne hC hC₁ hC₂
  have hc : extremePoints ℝ (Q₁ : Set E) ∩ extremePoints ℝ (Q₂ : Set E) =
      extremePoints ℝ (C : Set E) := by
    rw [← extremePoints_inter_face, hinter]
  have hcount := ncard_counting hX.extremePoints_finite (extremePoints_face_subset R)
    (extremePoints_face_subset Q₁) (extremePoints_face_subset Q₂) hc h8 hR6 hS₁.1 hS₂.1 hC4 h₁ h₂
  have e₁ : extremePoints ℝ ((R : Set E) ∩ Q₁) =
      extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (Q₁ : Set E) := extremePoints_inter_face R Q₁
  have e₂ : extremePoints ℝ ((R : Set E) ∩ Q₂) =
      extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (Q₂ : Set E) := extremePoints_inter_face R Q₂
  have e₃ : extremePoints ℝ ((R : Set E) ∩ Q₁ ∩ Q₂) =
      extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (Q₁ : Set E) ∩ extremePoints ℝ (Q₂ : Set E)
        := by
    calc extremePoints ℝ ((R : Set E) ∩ Q₁ ∩ Q₂)
        = extremePoints ℝ ((R : Set E) ∩ Q₁) ∩ extremePoints ℝ (Q₂ : Set E) :=
          (R.isFaceOf.inter Q₁.isFaceOf).extremePoints_inter Q₂.isFaceOf
      _ = _ := by rw [e₁]
  rw [e₁, e₂, e₃]
  exact hcount

end PolytopeSet

/-! ### Step 5: the prism -/

/-- Any two vertices of a triangular prism lie in a common square. The three squares of the prism
`K` have the vertex sets `ι '' {a | a.1 ∈ P}` for two-element sets `P ⊆ Fin 3`
(`CombEquiv.exists_prism_labelling`); they are three distinct squares, hence all three such sets
occur, and two levels lie in a common two-element set. -/
private theorem exists_square_of_mem {K : Set E} (hK : PolytopeSet K)
    (hP : CombEquiv K (simplexModel 2 ×ˢ simplexModel 1)) {x y : E}
    (hx : x ∈ extremePoints ℝ K) (hy : y ∈ extremePoints ℝ K) :
    ∃ S : Face K, S.rank = 3 ∧ (extremePoints ℝ (S : Set E)).ncard = 4 ∧ x ∈ (S : Set E) ∧
      y ∈ (S : Set E) := by
  classical
  obtain ⟨ι, hinj, hrange, -, hsq⟩ := CombEquiv.exists_prism_labelling hK hP
  obtain ⟨-, -, -, -, -, hcnt, -⟩ := CombEquiv.prism_faces hK hP
  have hV : ∀ (C : Face K) (a : Fin 3 × Fin 2),
      ι a ∈ extremePoints ℝ (C : Set E) ↔ ι a ∈ (C : Set E) := fun C a ↦
    (Set.ext_iff.1 C.isFaceOf.extremePoints_eq (ι a)).trans
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, hrange.subset (mem_range_self a)⟩⟩
  let lvl : Face K → Finset (Fin 3) := fun C ↦
    Finset.univ.filter fun i ↦ ∃ a : Fin 3 × Fin 2, a.1 = i ∧ ι a ∈ (C : Set E)
  have hlvl : ∀ C : {C : Face K // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4},
      ∃ i i' : Fin 3, i ≠ i' ∧ lvl C.val = {i, i'} ∧
        extremePoints ℝ (C.val : Set E) = ι '' {a | a.1 ∈ lvl C.val} := by
    intro C
    obtain ⟨i, i', hii, hCV⟩ := (hsq C.val C.property.1).1 C.property.2
    have hmem : ∀ a : Fin 3 × Fin 2, ι a ∈ (C.val : Set E) ↔ a.1 = i ∨ a.1 = i' := fun a ↦ by
      rw [← hV, hCV]
      exact ⟨fun ⟨b, hb, hba⟩ ↦ hinj hba ▸ hb, fun h ↦ ⟨a, h, rfl⟩⟩
    have hl : lvl C.val = {i, i'} := by
      ext j
      simp only [lvl, Finset.mem_filter, Finset.mem_univ, true_and, hmem, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨a, ha, h⟩ ↦ ha ▸ h, fun h ↦ ⟨(j, 0), rfl, h⟩⟩
    refine ⟨i, i', hii, hl, ?_⟩
    rw [hCV, hl]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  let Φ : {C : Face K // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 4} →
      {P : Finset (Fin 3) // P.card = 2} := fun C ↦
    ⟨lvl C.val, by
      obtain ⟨i, i', hii, hl, -⟩ := hlvl C
      rw [hl, Finset.card_pair hii]⟩
  have hinjΦ : Function.Injective Φ := by
    intro C C' h
    have hl : lvl C.val = lvl C'.val := congrArg Subtype.val h
    obtain ⟨-, -, -, -, hC⟩ := hlvl C
    obtain ⟨-, -, -, -, hC'⟩ := hlvl C'
    have hVe : extremePoints ℝ (C.val : Set E) = extremePoints ℝ (C'.val : Set E) := by
      rw [hC, hC', hl]
    exact Subtype.ext (SetLike.coe_injective (PolytopeSet.eq_of_extremePoints_eq
      (C.val.isFaceOf.polytopeSet hK) (C'.val.isFaceOf.polytopeSet hK) hVe))
  have hcard : Nat.card {P : Finset (Fin 3) // P.card = 2} = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hbij := hinjΦ.bijective_of_nat_card_le (by rw [hcnt, hcard])
  have hP2 : ∀ i j : Fin 3, ∃ P : Finset (Fin 3), P.card = 2 ∧ i ∈ P ∧ j ∈ P := by decide
  obtain ⟨a, rfl⟩ := hrange.symm.subset hx
  obtain ⟨b, rfl⟩ := hrange.symm.subset hy
  obtain ⟨P, hPc, ha, hb⟩ := hP2 a.1 b.1
  obtain ⟨S, hS⟩ := hbij.2 ⟨P, hPc⟩
  have hSP : lvl S.val = P := congrArg Subtype.val hS
  obtain ⟨-, -, -, -, hSV⟩ := hlvl S
  refine ⟨S.val, S.property.1, S.property.2, ?_, ?_⟩
  · rw [← hV, hSV, hSP]
    exact ⟨a, ha, rfl⟩
  · rw [← hV, hSV, hSP]
    exact ⟨b, hb, rfl⟩

/-- A triangular prism has no two distinct triangles `T₁ ≠ T₂` (faces of rank `3` with three
vertices) both containing an edge `e`: the edge also lies in a square, and an edge of a
three-polytope lies in exactly two facets. -/
private theorem false_of_prism_two_triangles {K : Set E} (hK : PolytopeSet K)
    (hP : CombEquiv K (simplexModel 2 ×ˢ simplexModel 1)) {T₁ T₂ e : Face K}
    (hT₁ : (extremePoints ℝ (T₁ : Set E)).ncard = 3) (hT₁r : T₁.rank = 3)
    (hT₂ : (extremePoints ℝ (T₂ : Set E)).ncard = 3) (hT₂r : T₂.rank = 3) (hne : T₁ ≠ T₂)
    (he : e.rank = 2) (he₁ : e ≤ T₁) (he₂ : e ≤ T₂) : False := by
  obtain ⟨hd, -⟩ := CombEquiv.prism_faces hK hP
  obtain ⟨v, hv, w, hw, hvw, hevw⟩ := (Face.rank_eq_two_iff hK e).1 he
  obtain ⟨S, hS, hS4, hvS, hwS⟩ := exists_square_of_mem hK hP hv hw
  have heS : e ≤ S := by
    rw [← SetLike.coe_subset_coe, hevw]
    exact (S.isFaceOf.convex.segment_subset hvS hwS)
  have hKne : K.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, vectorSpan_empty, finrank_bot] at hd
    omega
  set T : Face K := ⟨K, IsFaceOf.self hK.convex⟩ with hT
  have hTr : T.rank = 4 := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one T hKne]
    exact congrArg (· + 1) hd
  have hdiamond := Face.ncard_covers_eq_two_of_rank_add_two hK e (by rw [he]; exact hTr.symm ▸ rfl)
  have h₁ : e < T₁ := lt_of_le_of_ne he₁ fun h ↦ by rw [h] at he; omega
  have h₂ : e < T₂ := lt_of_le_of_ne he₂ fun h ↦ by rw [h] at he; omega
  have h₃ : e < S := lt_of_le_of_ne heS fun h ↦ by rw [h] at he; omega
  have hS₁ : T₁ ≠ S := fun h ↦ by rw [h, hS4] at hT₁; omega
  have hS₂ : T₂ ≠ S := fun h ↦ by rw [h, hS4] at hT₂; omega
  exact false_of_three_mem hdiamond (a := T₁) (b := T₂) (c := S) ⟨h₁, by omega⟩ ⟨h₂, by omega⟩
    ⟨h₃, by omega⟩ hne hS₁ hS₂

namespace PolytopeSet

/-- **Part (b), no prism**: under the hypotheses of
`ncard_extremePoints_eq_eight_of_shared_base`, a facet `R` of `X` is not combinatorially a
triangular prism `Δ₂ × Δ₁`. A prism has six vertices (`CombEquiv.prism_faces`), so (a) gives two
triangles `R ∩ Q₁ ≠ R ∩ Q₂` of `R` sharing an edge, which a prism does not have
(`false_of_prism_two_triangles`). -/
theorem not_combEquiv_prism_of_shared_base (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard ≤ 8)
    {Q₁ Q₂ C : Face X} (hQ₁ : Q₁.rank = 4) (hQ₂ : Q₂.rank = 4) (hne : Q₁ ≠ Q₂)
    (hS₁ : (extremePoints ℝ (Q₁ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₁ : Set E) // K.rank = 3} = 5)
    (hS₂ : (extremePoints ℝ (Q₂ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₂ : Set E) // K.rank = 3} = 5)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hC₁ : C ≤ Q₁)
    (hC₂ : C ≤ Q₂) (R : Face X) (hR : R.rank = 4) :
    ¬ CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1) := by
  intro hP
  have hK : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hR6 := (CombEquiv.prism_faces hK hP).2.1
  obtain ⟨-, h₁, h₂, h₃⟩ := ncard_extremePoints_eq_eight_of_shared_base hX h4 h8 hQ₁ hQ₂ hne hS₁
    hS₂ hC hC4 hC₁ hC₂ R hR hR6
  let T₁ : Face (R : Set E) := ⟨(R : Set E) ∩ Q₁,
    (R.isFaceOf.inter Q₁.isFaceOf).of_subset R.isFaceOf inter_subset_left⟩
  let T₂ : Face (R : Set E) := ⟨(R : Set E) ∩ Q₂,
    (R.isFaceOf.inter Q₂.isFaceOf).of_subset R.isFaceOf inter_subset_left⟩
  let e : Face (R : Set E) := ⟨(R : Set E) ∩ Q₁ ∩ Q₂,
    ((R.isFaceOf.inter Q₁.isFaceOf).inter Q₂.isFaceOf).of_subset R.isFaceOf fun x hx ↦ hx.1.1⟩
  have hT₁ : (extremePoints ℝ (T₁ : Set E)).ncard = 3 := h₁
  have hT₂ : (extremePoints ℝ (T₂ : Set E)).ncard = 3 := h₂
  have he : (extremePoints ℝ (e : Set E)).ncard = 2 := h₃
  have hTne : T₁ ≠ T₂ := fun h ↦ by
    have hs : (R : Set E) ∩ Q₁ = (R : Set E) ∩ Q₂ := congrArg (fun F : Face (R : Set E) ↦ (F :
      Set E)) h
    have : (R : Set E) ∩ Q₁ ∩ Q₂ = (R : Set E) ∩ Q₁ := by
      ext x
      exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, (hs ▸ hx : x ∈ (R : Set E) ∩ Q₂).2⟩⟩
    rw [this, h₁] at h₃
    omega
  exact false_of_prism_two_triangles hK hP hT₁ (rank_eq_of_ncard_eq_three hK hT₁) hT₂
    (rank_eq_of_ncard_eq_three hK hT₂) hTne (rank_eq_of_ncard_eq_two hK he)
    (fun x hx ↦ hx.1) fun x hx ↦ ⟨hx.1.1, hx.2⟩

/-- **Part (b), edges**: under the hypotheses of
`ncard_extremePoints_eq_eight_of_shared_base`, a facet `R` with six vertices has at least ten
edges. Minimum degree three gives `f₁(R) ≥ 9`; `f₁(R) = 9` would give five facets by Euler's
relation
and the type `Δ₂ × Δ₁` (`combEquiv_prism_of_counts`), excluded by
`not_combEquiv_prism_of_shared_base`. -/
theorem ten_le_natCard_edges_of_shared_base (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h8 : (extremePoints ℝ X).ncard ≤ 8)
    {Q₁ Q₂ C : Face X} (hQ₁ : Q₁.rank = 4) (hQ₂ : Q₂.rank = 4) (hne : Q₁ ≠ Q₂)
    (hS₁ : (extremePoints ℝ (Q₁ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₁ : Set E) // K.rank = 3} = 5)
    (hS₂ : (extremePoints ℝ (Q₂ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₂ : Set E) // K.rank = 3} = 5)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hC₁ : C ≤ Q₁)
    (hC₂ : C ≤ Q₂) (R : Face X) (hR : R.rank = 4)
    (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6) :
    10 ≤ Nat.card {K : Face (R : Set E) // K.rank = 2} := by
  have hK : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hd : finrank ℝ (vectorSpan ℝ (R : Set E)) = 3 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one R (k := 3) hR
  have h18 := hK.finrank_mul_ncard_le_two_mul_natCard
  rw [hd, hR6] at h18
  by_contra hlt
  have hf1 : Nat.card {K : Face (R : Set E) // K.rank = 2} = 9 := by omega
  have heul := hK.euler_three hd
  have hv : Nat.card {K : Face (R : Set E) // K.rank = 1} = 6 := by
    rw [hK.natCard_rank_eq_one, hR6]
  have hf2 : Nat.card {K : Face (R : Set E) // K.rank = 3} = 5 := by omega
  exact not_combEquiv_prism_of_shared_base hX h4 h8 hQ₁ hQ₂ hne hS₁ hS₂ hC hC4 hC₁ hC₂ R hR
    (hK.combEquiv_prism_of_counts hd hR6 hf2)

end PolytopeSet

end KalaiD5
