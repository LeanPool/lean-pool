/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.SparseMatching
public import LeanPool.KalaiD5.LocalGeometry.SparseMatchingCrossing
public import LeanPool.KalaiD5.LocalGeometry.UnitFacetPolar

/-!
# The matching bound at the twenty-edge floor: `r = 9`, the matching number, the graph form

Hypotheses (SP) are those of `SparseFacets.lean`: `X` is a polytope of dimension `4` with eight
vertices, at most twenty edges and every facet with at most five vertices; `r` is the number of
facets, `8 ≤ r ≤ 10`.
* `not_disjoint_of_natCard_facets_eq_nine` (b) at `r = 9`: two disjoint facets `A`, `B` are
  tetrahedra partitioning the vertices; the other facets are two tetrahedra `R`, `S` and one
  bipyramid `Z` with apices `c₁`, `c₂`. Step 1 (parity, `even_natCard_tetrahedra_add_apices`;
  `apex_mem_inter`): one apex `a` lies in `R ∩ S`, the other, `b`, in neither. Step 2: `a`, `b`
  lie in different ones of `A`, `B`. Steps 3-6 are `eight_lt_ncard_crossing` (at least nine
  crossing pairs) against Step 4, `two_mul_ncard_crossing_add_le` with `f₁ = 20` (at most eight),
  both in `SparseMatchingCrossing.lean`.
* `natCard_facets_eq_ten_of_disjoint` (b): with `r = 8` (`SparseMatching.lean`) and `8 ≤ r ≤ 10`.
* `card_le_of_isDisjointFacetMatching_of_sparse`, `disjointFacetMatchingNumber_le_of_sparse` (c):
  `ν ≤ max {0, r - 9}`, from (a) and (b).
* `disjointFacetPairs_le_two_of_sparse`, `disjointFacetPairs_eq_zero_of_sparse` (d): at most two
  ordered pairs of disjoint facets, none if `r ≤ 9`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `V S`: the vertices (extreme points) of `S`. -/
local notation "V" => extremePoints ℝ

namespace PolytopeSet

variable {X : Set E}

/-- A finite set of faces cut out by a predicate `P`, with the count of the members satisfying a
further predicate `Q` (restated from `SparseMatching.lean`). -/
private theorem exists_finset_faces (hX : PolytopeSet X) (P : Face X → Prop) :
    ∃ s : Finset (Face X), (∀ G, G ∈ s ↔ P G) ∧
      ∀ (Q : Face X → Prop) [DecidablePred Q] (R : Face X → Prop),
        (∀ G, R G ↔ P G ∧ Q G) → Nat.card {G : Face X // R G} = (s.filter Q).card := by
  classical
  have := hX.finite_face
  refine ⟨(Set.toFinite {G : Face X | P G}).toFinset, fun G ↦ by simp, fun Q _ R hR ↦ ?_⟩
  have h : {G : Face X | R G} = ↑((Set.toFinite {G : Face X | P G}).toFinset.filter Q) := by
    ext G
    simp [hR]
  rw [← Set.ncard_coe_finset, ← h, ← Nat.card_coe_set_eq]
  rfl

/-- The number of members of a finset of faces is the `Nat.card` of its predicate (restated from
`SparseMatching.lean`). -/
private theorem natCard_eq_finset_card (hX : PolytopeSet X) (P : Face X → Prop)
    {s : Finset (Face X)} (hs : ∀ G, G ∈ s ↔ P G) : Nat.card {G : Face X // P G} = s.card := by
  classical
  have := hX.finite_face
  have h : {G : Face X | P G} = ↑s := by
    ext G
    simp [hs]
  rw [← Set.ncard_coe_finset, ← h, ← Nat.card_coe_set_eq]
  rfl

/-- Two disjoint faces of rank `4` of a polytope with eight vertices: each vertex of `X` lies in
exactly one of them (restated from `SparseMatching.lean`). -/
private theorem mem_iff_notMem_of_disjoint (hX : PolytopeSet X)
    (hn8 : (V X).ncard = 8) {A B : Face X} (hA : A.rank = 4) (hB : B.rank = 4)
    (hAB : Disjoint (A : Set E) (B : Set E)) {w : E} (hw : w ∈ V X) :
    w ∈ (A : Set E) ↔ w ∉ (B : Set E) := by
  obtain ⟨-, -, hU⟩ := hX.ncard_extremePoints_eq_four_of_disjoint hn8 hA hB hAB
  have hw' : w ∈ V (A : Set E) ∪ V (B : Set E) := hU ▸ hw
  refine ⟨fun h hb ↦ Set.disjoint_left.1 hAB h hb, fun h ↦ ?_⟩
  rcases hw' with h' | h'
  · exact h'.1
  · exact absurd h'.1 h

/-- Any two distinct vertices of a tetrahedral face (rank `4`, four vertices) span an edge of `X`
(`isEdge_of_ncard_extremePoints_eq`, `isEdge_face_iff`). -/
private theorem isEdge_of_tetrahedron (hX : PolytopeSet X) {T : Face X} (hT : T.rank = 4)
    (h4 : (V (T : Set E)).ncard = 4) {x y : E} (hx : x ∈ V (T : Set E)) (hy : y ∈ V (T : Set E))
    (hxy : x ≠ y) : IsEdge X x y :=
  (isEdge_face_iff T (extremePoints_subset hx) (extremePoints_subset hy)).1
    (isEdge_of_ncard_extremePoints_eq (S := (T : Set E)) (T.isFaceOf.polytopeSet hX)
      (by rw [h4, Face.finrank_vectorSpan_of_rank_eq_add_one T hT]) hx hy hxy)

/-- Step 1 (parity), the count: let `VR`, `VS` be sets of four of the eight points of `VX`, such
that every point other than `c₁`, `c₂` lies in exactly one of them and each `cᵢ` lies in both or
in neither. Then one of `c₁`, `c₂` lies in both and the other in neither: `8 = |VR ∪ VS| +
|VR ∩ VS|`. -/
private theorem apex_mem_inter {α : Type*} {VX VR VS : Set α} {c₁ c₂ : α} (hfin : VX.Finite)
    (h8 : VX.ncard = 8) (hR : VR ⊆ VX) (hS : VS ⊆ VX) (hR4 : VR.ncard = 4) (hS4 : VS.ncard = 4)
    (hRS : ∀ w ∈ VX, w ≠ c₁ → w ≠ c₂ → (w ∈ VR ↔ w ∉ VS)) (h₁ : c₁ ∈ VR ↔ c₁ ∈ VS)
    (h₂ : c₂ ∈ VR ↔ c₂ ∈ VS) (hc₁ : c₁ ∈ VX) :
    (c₁ ∈ VR ∧ c₁ ∈ VS ∧ c₂ ∉ VR ∧ c₂ ∉ VS) ∨ (c₂ ∈ VR ∧ c₂ ∈ VS ∧ c₁ ∉ VR ∧ c₁ ∉ VS) := by
  have hu := Set.ncard_union_add_ncard_inter VR VS (hfin.subset hR) (hfin.subset hS)
  by_cases k₁ : c₁ ∈ VR <;> by_cases k₂ : c₂ ∈ VR
  · exfalso
    have hsub : VX ⊆ VR ∪ VS := fun w hw ↦ by
      by_cases e₁ : w = c₁
      · exact Or.inl (e₁ ▸ k₁)
      by_cases e₂ : w = c₂
      · exact Or.inl (e₂ ▸ k₂)
      by_cases hw' : w ∈ VR
      · exact Or.inl hw'
      · exact Or.inr (by have := hRS w hw e₁ e₂; tauto)
    have := Set.ncard_le_ncard hsub ((hfin.subset hR).union (hfin.subset hS))
    have hpos : 0 < (VR ∩ VS).ncard :=
      (Set.ncard_pos ((hfin.subset hR).inter_of_left _)).2 ⟨c₁, k₁, h₁.1 k₁⟩
    omega
  · exact Or.inl ⟨k₁, h₁.1 k₁, k₂, fun h ↦ k₂ (h₂.2 h)⟩
  · exact Or.inr ⟨k₂, h₂.1 k₂, k₁, fun h ↦ k₁ (h₁.2 h)⟩
  · exfalso
    have hI : VR ∩ VS = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun w ⟨hwR, hwS⟩ ↦ ?_
      by_cases e₁ : w = c₁
      · exact k₁ (e₁ ▸ hwR)
      by_cases e₂ : w = c₂
      · exact k₂ (e₂ ▸ hwR)
      exact (hRS w (hR hwR) e₁ e₂).1 hwR hwS
    rw [hI, Set.ncard_empty] at hu
    have heq := Set.eq_of_subset_of_ncard_le (Set.union_subset hR hS) (by omega) hfin
    rcases (heq ▸ hc₁ : c₁ ∈ VR ∪ VS) with h | h
    · exact k₁ h
    · exact k₁ (h₁.2 h)

variable (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
  (hn8 : (V X).ncard = 8) (h20 : Nat.card {K : Face X // K.rank = 2} ≤ 20)
  (hcap : ∀ G : Face X, G.rank = 4 → (V (G : Set E)).ncard ≤ 5)

include hX h4 hn8 h20 hcap

/-- **The case `r = 9`**: in a polytope `X` satisfying (SP) with exactly
nine facets, no two facets are disjoint. Two disjoint facets `A`, `B` would be tetrahedra with
`V(X) = V(A) ⊔ V(B)`; the other facets are two tetrahedra `R`, `S` and one bipyramid `Z`
(`natCard_facetKinds_of_sparse`) with apices `c₁`, `c₂` (`exists_apexPair_of_bipyramid`,
`apices_eq_pair_of_not_isEdge`). Step 1: by the vertex parity
`even_natCard_tetrahedra_add_apices`, every vertex other than `c₁`, `c₂` lies in exactly one of
`R`, `S`, so one apex `a` lies in both and the other, `b`, in neither (`apex_mem_inter`). Step 2:
`[a, b]` is not an edge while the vertices of a tetrahedron are pairwise adjacent, so `a`, `b` lie
in different ones of `A`, `B`. Steps 3-6: `eight_lt_ncard_crossing` gives at least nine crossing
pairs, against at most eight (`two_mul_ncard_crossing_add_le`, with `f₁ = 20` from
`signature_of_sparse`). -/
theorem not_disjoint_of_natCard_facets_eq_nine (h9 : Nat.card {G : Face X // G.rank = 4} = 9)
    {A B : Face X} (hA : A.rank = 4) (hB : B.rank = 4) : ¬ Disjoint (A : Set E) (B : Set E) := by
  classical
  intro hAB
  obtain ⟨hf1, -, -, -⟩ := signature_of_sparse hX h4 hn8 h20 hcap
  obtain ⟨-, hZ, hT⟩ := natCard_facetKinds_of_sparse hX h4 hn8 h20 hcap
  have he : facetSurplus X = (Nat.card {G : Face X // G.rank = 4} : ℤ) - 5 := rfl
  rw [he, h9] at hZ hT
  obtain ⟨hA4, hB4, hU⟩ := hX.ncard_extremePoints_eq_four_of_disjoint hn8 hA hB hAB
  have hAB' : A ≠ B := fun h ↦ by
    subst h
    obtain ⟨x, hx⟩ := Face.nonempty_of_rank_eq_add_one A (k := 3) hA
    exact Set.disjoint_left.1 hAB hx hx
  obtain ⟨Tf, hTf, hTc⟩ := exists_finset_faces hX
    (fun G : Face X ↦ G.rank = 4 ∧ (V (G : Set E)).ncard = 4)
  obtain ⟨Zf, hZf, hZc⟩ := exists_finset_faces hX
    (fun G : Face X ↦ G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9)
  rw [natCard_eq_finset_card hX _ hZf] at hZ
  rw [natCard_eq_finset_card hX _ hTf] at hT
  have hsub : ({A, B} : Finset (Face X)) ⊆ Tf := by
    intro G hG
    simp only [Finset.mem_insert, Finset.mem_singleton] at hG
    rw [hTf]
    rcases hG with rfl | rfl
    exacts [⟨hA, hA4⟩, ⟨hB, hB4⟩]
  -- the other tetrahedra `R`, `S` and the bipyramid `Z`
  have hTAB := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_pair hAB'] at hTAB
  obtain ⟨R, S, hRS, hRSeq⟩ := Finset.card_eq_two.1 (by omega : (Tf \ {A, B}).card = 2)
  have hRm : R ∈ Tf \ {A, B} := by rw [hRSeq]; simp
  have hSm : S ∈ Tf \ {A, B} := by rw [hRSeq]; simp
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hRm hSm
  obtain ⟨hRT, hRA, hRB⟩ := hRm
  obtain ⟨hST, hSA, hSB⟩ := hSm
  obtain ⟨hR, hR4⟩ := (hTf R).1 hRT
  obtain ⟨hS, hS4⟩ := (hTf S).1 hST
  obtain ⟨Z, hZeq⟩ := Finset.card_eq_one.1 (by omega : Zf.card = 1)
  obtain ⟨hZ4, hZ5, hZ9⟩ := (hZf Z).1 (by rw [hZeq]; exact Finset.mem_singleton_self Z)
  obtain ⟨c₁, hc₁, c₂, hc₂, hc12, hn, huniq⟩ := hX.exists_apexPair_of_bipyramid hZ5 hZ9
  have hap := hX.apices_eq_pair_of_not_isEdge hZ4 hZ5 hZ9 hc₁ hc₂ hc12 hn
  have hsubX : ∀ G : Face X, V (G : Set E) ⊆ V X := fun G w hw ↦
    ((Set.ext_iff.1 G.isFaceOf.extremePoints_eq w).1 hw).2
  have hmem : ∀ (G : Face X) {w : E}, w ∈ V X → (w ∈ V (G : Set E) ↔ w ∈ (G : Set E)) :=
    fun G w hw ↦ ⟨fun h ↦ ((Set.ext_iff.1 G.isFaceOf.extremePoints_eq w).1 h).1,
      fun h ↦ (Set.ext_iff.1 G.isFaceOf.extremePoints_eq w).2 ⟨h, hw⟩⟩
  -- Step 1 (parity): `T(w) = 1 + [w ∈ R] + [w ∈ S]` and `Z^(w) = [w ∈ {c₁, c₂}]`
  have hpar : ∀ w ∈ V X, Even ((if w ∈ (R : Set E) then 1 else 0) +
      (if w ∈ (S : Set E) then 1 else 0) + 1 + (if w = c₁ ∨ w = c₂ then 1 else 0) : ℕ) := by
    intro w hw
    have h := hX.even_natCard_tetrahedra_add_apices h4 hcap hw
    rw [hTc (fun G ↦ w ∈ (G : Set E)) _ (fun G ↦ by tauto), Finset.card_filter,
      ← Finset.sum_sdiff hsub, hRSeq, Finset.sum_pair hRS, Finset.sum_pair hAB',
      hZc (fun G ↦ w ∈ (G : Set E) ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3) _
        (fun G ↦ by tauto), hZeq, Finset.filter_singleton] at h
    have hZw : (w ∈ (Z : Set E) ∧
        Nat.card {K : Face (Z : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3) ↔
        (w = c₁ ∨ w = c₂) := by
      rw [← hmem Z hw]
      simpa only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] using
        Set.ext_iff.1 hap w
    have hone := mem_iff_notMem_of_disjoint hX hn8 hA hB hAB hw
    have hAB1 : ((if w ∈ (A : Set E) then 1 else 0) + if w ∈ (B : Set E) then 1 else 0) =
        (1 : ℕ) := by
      by_cases ha : w ∈ (A : Set E)
      · rw [ite_eq_left ha, ite_eq_right (hone.1 ha)]
      · rw [ite_eq_right ha, ite_eq_left (by tauto)]
    rw [hAB1] at h
    by_cases hz : w = c₁ ∨ w = c₂
    · rw [ite_eq_left (hZw.2 hz), Finset.card_singleton] at h
      rwa [ite_eq_left hz]
    · rw [ite_eq_right (fun h ↦ hz (hZw.1 h)), Finset.card_empty] at h
      rwa [ite_eq_right hz]
  have hpar' : ∀ w ∈ V X,
      ((w ∈ V (R : Set E) ↔ w ∈ V (S : Set E)) ↔ (w = c₁ ∨ w = c₂)) := by
    intro w hw
    have h := hpar w hw
    rw [hmem R hw, hmem S hw]
    by_cases hr : w ∈ (R : Set E) <;> by_cases hs : w ∈ (S : Set E) <;>
      by_cases hz : w = c₁ ∨ w = c₂ <;> simp only [hr, hs, hz] at h ⊢ <;> revert h <;> decide
  have hRSx : ∀ w ∈ V X, w ≠ c₁ → w ≠ c₂ → (w ∈ V (R : Set E) ↔ w ∉ V (S : Set E)) :=
    fun w hw h1 h2 ↦ by have := hpar' w hw; tauto
  have hcross := apex_mem_inter hX.extremePoints_finite hn8 (hsubX R) (hsubX S) hR4 hS4 hRSx
    ((hpar' c₁ (hsubX Z hc₁)).2 (Or.inl rfl)) ((hpar' c₂ (hsubX Z hc₂)).2 (Or.inr rfl))
    (hsubX Z hc₁)
  have hnot : ∀ {G K : Face X}, G.rank = 4 → K.rank = 4 → G ≠ K →
      ¬ V (G : Set E) ⊆ V (K : Set E) :=
    fun hG hK hGK h ↦ hGK (hX.eq_of_extremePoints_subset hG hK (h.trans extremePoints_subset))
  have hneZ : ∀ {G : Face X}, (V (G : Set E)).ncard = 4 → G ≠ Z := fun hG h ↦ by
    rw [h] at hG
    omega
  have hedge : ∀ {T : Face X}, T ∈ Tf →
      ∀ x ∈ V (T : Set E), ∀ y ∈ V (T : Set E), x ≠ y → IsEdge X x y :=
    fun hT _ hx _ hy hxy ↦ isEdge_of_tetrahedron hX ((hTf _).1 hT).1 ((hTf _).1 hT).2 hx hy hxy
  -- Steps 2-6, for the apex `a ∈ R ∩ S` and the apex `b ∉ R ∪ S`
  have finish : ∀ a b : E, (a = c₁ ∧ b = c₂ ∨ a = c₂ ∧ b = c₁) → a ∈ V (R : Set E) →
      a ∈ V (S : Set E) → b ∉ V (R : Set E) → b ∉ V (S : Set E) → False := by
    intro a b hab haR haS hbR hbS
    have hRS' : ∀ w ∈ V X, w ≠ a → w ≠ b → (w ∈ V (R : Set E) ↔ w ∉ V (S : Set E)) := by
      intro w hw hwa hwb
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hRSx w hw hwa hwb, hRSx w hw hwb hwa]
    have hZe : ∀ x ∈ V (Z : Set E), ∀ y ∈ V (Z : Set E), x ≠ y → x ≠ a → x ≠ b →
        IsEdge X x y := by
      intro x hx y hy hxy hxa hxb
      by_contra hne
      have hx' : x = c₁ ∨ x = c₂ := (huniq x hx y hy hxy hne).imp And.left And.left
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hx'.elim hxa hxb, hx'.elim hxb hxa]
    have haZ : a ∈ V (Z : Set E) := by
      rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [hc₁, hc₂]
    have hbZ : b ∈ V (Z : Set E) := by
      rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [hc₂, hc₁]
    have hab' : ¬ IsEdge X a b := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hn, fun h ↦ hn h.symm]
    have hne : a ≠ b := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hc12, hc12.symm]
    -- Steps 3-6, once `a`, `b` are known to lie in different blocks `A'`, `B'`
    have step : ∀ {A' B' : Face X}, A' ∈ Tf → B' ∈ Tf → A' ≠ R → A' ≠ S → B' ≠ Z →
        Disjoint (V (A' : Set E)) (V (B' : Set E)) → V (A' : Set E) ∪ V (B' : Set E) = V X →
        a ∈ V (A' : Set E) → b ∈ V (B' : Set E) → False := by
      intro A' B' hA' hB' hA'R hA'S hB'Z hd hU' haA hbB
      obtain ⟨hA'4, hA'n⟩ := (hTf A').1 hA'
      obtain ⟨hB'4, hB'n⟩ := (hTf B').1 hB'
      have hc := two_mul_ncard_crossing_add_le hX hd hA'n hB'n (hedge hA') (hedge hB')
      have hc' := eight_lt_ncard_crossing hX.extremePoints_finite hU' hd hA'n hB'n (hsubX R)
        (hsubX S) (hsubX Z) hR4 hS4 hZ5 haA hbB haR haS hbR hbS haZ hbZ hRS' (hedge hRT)
        (hedge hST) hZe (hnot hA'4 hR hA'R) (hnot hA'4 hS hA'S) (hnot hB'4 hZ4 hB'Z)
        (hnot hR hZ4 (hneZ hR4)) (hnot hS hZ4 (hneZ hS4))
      omega
    -- Step 2 (separation): `[a, b]` is not an edge, so `a`, `b` are not in one tetrahedron
    have hd : Disjoint (V (A : Set E)) (V (B : Set E)) :=
      hAB.mono extremePoints_subset extremePoints_subset
    have hAT : A ∈ Tf := hsub (by simp)
    have hBT : B ∈ Tf := hsub (by simp)
    have hbAB : b ∈ V (A : Set E) ∪ V (B : Set E) := hU ▸ hsubX Z hbZ
    rcases (hU ▸ hsubX R haR : a ∈ V (A : Set E) ∪ V (B : Set E)) with haA | haB
    · have hbB := hbAB.resolve_left fun hbA ↦ hab' (hedge hAT a haA b hbA hne)
      exact step hAT hBT (Ne.symm hRA) (Ne.symm hSA) (hneZ hB4) hd hU haA hbB
    · have hbA := hbAB.resolve_right fun hbB ↦ hab' (hedge hBT a haB b hbB hne)
      exact step hBT hAT (Ne.symm hRB) (Ne.symm hSB) (hneZ hA4) hd.symm
        ((union_comm _ _).trans hU) haB hbA
  rcases hcross with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact finish c₁ c₂ (Or.inl ⟨rfl, rfl⟩) h1 h2 h3 h4
  · exact finish c₂ c₁ (Or.inr ⟨rfl, rfl⟩) h1 h2 h3 h4

/-- A polytope `X` satisfying (SP) with two disjoint facets
has exactly ten facets: `8 ≤ r ≤ 10` (`eight_le_natCard_facets_of_sparse`,
`natCard_facets_le_ten_of_sparse`), and `r = 8`, `r = 9` are excluded by
`not_disjoint_of_natCard_facets_eq_eight` and `not_disjoint_of_natCard_facets_eq_nine`. -/
theorem natCard_facets_eq_ten_of_disjoint {A B : Face X} (hA : A.rank = 4) (hB : B.rank = 4)
    (hAB : Disjoint (A : Set E) (B : Set E)) : Nat.card {G : Face X // G.rank = 4} = 10 := by
  have hle := natCard_facets_le_ten_of_sparse hX h4 hn8 h20 hcap
  have hge := eight_le_natCard_facets_of_sparse hX h4 hn8 h20 hcap
  have h8 : Nat.card {G : Face X // G.rank = 4} ≠ 8 := fun h ↦
    not_disjoint_of_natCard_facets_eq_eight hX h4 hn8 h20 hcap h hA hB hAB
  have h9 : Nat.card {G : Face X // G.rank = 4} ≠ 9 := fun h ↦
    not_disjoint_of_natCard_facets_eq_nine hX h4 hn8 h20 hcap h hA hB hAB
  omega

/-- In a polytope `X` satisfying (SP), every disjoint-facet
matching `M` has `|M| ≤ max {0, r - 9}`. Two different pairs of `M` would be pairs of disjoint
facets with no common entry, against (a) (`eq_of_disjoint_facets_of_sparse`), so `|M| ≤ 1`; and
if `|M| = 1`, then `r = 10` by (b). -/
theorem card_le_of_isDisjointFacetMatching_of_sparse {M : Finset (Face X × Face X)}
    (hM : IsDisjointFacetMatching X M) :
    (M.card : ℤ) ≤ max 0 ((Nat.card {G : Face X // G.rank = 4} : ℤ) - 9) := by
  have h1 : M.card ≤ 1 := Finset.card_le_one.2 fun p hp q hq ↦ by
    by_contra hpq
    obtain ⟨hp1, hp2, hpd⟩ := hM.1 p hp
    obtain ⟨hq1, hq2, hqd⟩ := hM.1 q hq
    obtain ⟨h11, -, h21, -⟩ := hM.2 p hp q hq hpq
    rcases eq_of_disjoint_facets_of_sparse hX h4 hn8 h20 hcap hp1 hp2 hq1 hq2 hpd hqd with
      ⟨h, -⟩ | ⟨h, -⟩
    · exact h11 h.symm
    · exact h21 h.symm
  rcases M.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  · obtain ⟨hp1, hp2, hpd⟩ := hM.1 p hp
    have hr := natCard_facets_eq_ten_of_disjoint hX h4 hn8 h20 hcap hp1 hp2 hpd
    refine le_max_of_le_right ?_
    rw [hr]
    push_cast
    omega

/-- The matching number of a polytope `X` satisfying (SP) is
at most `max {0, r - 9}`: it is the size of a disjoint-facet matching
(`exists_isDisjointFacetMatching_card_eq`). -/
theorem disjointFacetMatchingNumber_le_of_sparse :
    (disjointFacetMatchingNumber X : ℤ) ≤
      max 0 ((Nat.card {G : Face X // G.rank = 4} : ℤ) - 9) := by
  obtain ⟨M, hM, hcard⟩ := hX.exists_isDisjointFacetMatching_card_eq
  rw [← hcard]
  exact card_le_of_isDisjointFacetMatching_of_sparse hX h4 hn8 h20 hcap hM

/-- Graph form: a polytope `X` satisfying (SP) has at most two
ordered pairs of disjoint facets (`disjointFacetPairs X = 2 d(X)`, so `d(X) ≤ 1`). If `(A, B)` is
one, every other is `(A, B)` or `(B, A)` by (a) (`eq_of_disjoint_facets_of_sparse`). -/
theorem disjointFacetPairs_le_two_of_sparse : disjointFacetPairs X ≤ 2 := by
  unfold disjointFacetPairs
  by_cases h : ∃ p : Face X × Face X,
      p.1.rank = 4 ∧ p.2.rank = 4 ∧ Disjoint (p.1 : Set E) (p.2 : Set E)
  · obtain ⟨⟨A, B⟩, hA, hB, hAB⟩ := h
    have hsub : {p : Face X × Face X |
        p.1.rank = 4 ∧ p.2.rank = 4 ∧ Disjoint (p.1 : Set E) (p.2 : Set E)} ⊆
          {(A, B), (B, A)} := by
      rintro ⟨C, D⟩ ⟨hC, hD, hCD⟩
      rcases eq_of_disjoint_facets_of_sparse hX h4 hn8 h20 hcap hA hB hC hD hAB hCD with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    have := hX.finite_face
    have h2 : ({(A, B), (B, A)} : Set (Face X × Face X)).ncard ≤ 2 :=
      (Set.ncard_insert_le _ _).trans (by simp)
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans h2
    rw [← Nat.card_coe_set_eq] at hle
    exact hle
  · have : IsEmpty {p : Face X × Face X //
        p.1.rank = 4 ∧ p.2.rank = 4 ∧ Disjoint (p.1 : Set E) (p.2 : Set E)} :=
      ⟨fun p ↦ h ⟨p.val, p.property⟩⟩
    simp

/-- Graph form: a polytope `X` satisfying (SP) with at most
nine facets has no ordered pair of disjoint facets, since two disjoint facets force `r = 10` (b,
`natCard_facets_eq_ten_of_disjoint`). -/
theorem disjointFacetPairs_eq_zero_of_sparse (hr : Nat.card {G : Face X // G.rank = 4} ≤ 9) :
    disjointFacetPairs X = 0 := by
  unfold disjointFacetPairs
  have : IsEmpty {p : Face X × Face X //
      p.1.rank = 4 ∧ p.2.rank = 4 ∧ Disjoint (p.1 : Set E) (p.2 : Set E)} :=
    ⟨fun p ↦ by
      have := natCard_facets_eq_ten_of_disjoint hX h4 hn8 h20 hcap p.property.1 p.property.2.1
          p.property.2.2
      omega⟩
  exact Nat.card_of_isEmpty

end PolytopeSet

end KalaiD5
