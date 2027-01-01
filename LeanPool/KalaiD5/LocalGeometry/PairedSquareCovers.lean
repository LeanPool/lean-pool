/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.CoverMomentCount
public import LeanPool.KalaiD5.LocalGeometry.CoverPairsStrict
public import LeanPool.KalaiD5.LocalGeometry.PairedSquareStructure
public import LeanPool.KalaiD5.LocalGeometry.SharedSquareEdgeFloors

/-!
# Two square pyramids on a common square base: at least twelve cover pairs

Setting (PS) of `exists_labelling_of_shared_base_of_ncard_eq_seven` (Steps 0-2): `X` is a
four-polytope with seven vertices and eighteen edges, `Q₁ ≠ Q₂` are facets with five vertices and
five facets each, and `C` is a square with `C ≤ Q₁`, `C ≤ Q₂`. Write `V(F) = extremePoints ℝ F`.
The labelling gives `V(X) = V(C) ⊔ {x, y, w}`; the facets are `Q₁`, `Q₂`, `ζ ∈ {0, 1}` facets `Z` of
kind Z (five vertices, nine edges) and tetrahedra.

* Step 3 (`natCard_rank_three_sub_four_facet`, `finsum_natCard_rank_three_ridges`):
  `∑_R (f₂(R) - 4) = L + #Z = 22 - 2 #F`, so `#F = 10 - ζ`.
* Step 4 (`natCard_facets_le_of_degree`): the number `k_v` of facets through `v` is
  `2 deg v - 4 - Q_v` (`natCard_facets_mem_eq_of_cap`); `deg v ≤ 6 - [v ∈ C] - ε_v`
  (`ncard_isEdge_le_six`) and `Q_v ≥ [v = x] + [v = y] + ζ [v ∈ Z ∖ {a, b}]`
  (`le_natCard_facets_degree_four`) give `k_v ≤ facetBound v`.
* Step 5 (`sum_facetBound_le`): the arithmetic `∑_v c_v (c_v - 1) ≤ 216 - 34 ζ`, over any finite
  labelling of the shape of the output of `exists_labelling_of_shared_base_of_ncard_eq_seven`; it
  is purely combinatorial.
* Step 6: `coverFacetPairs_eq` then gives `coverFacetPairs X ≥ 24`, and
  `coverFacetPairs_le_natCard_isStrictlyAntipodal_of_combEquiv_polar` gives the strict pairs.

The bound `f₀(X) ≤ 8` follows from `f₀(X) = 7` and is not a hypothesis.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-! ### Step 5: the arithmetic -/

section Arithmetic

variable {α : Type*} [DecidableEq α]

/-- The bound on the number of facets through `v` (Step 4 of the paired square covers lemma):
`2 (6 - [v ∈ C] - ε_v) - 4 - ([v = x] + [v = y] + ζ [v ∈ Z ∖ {a, b}])`, with `ε_v = [v ∈ {a, b}]`,
`VC` the vertex set of the base `C`, and `ZS` the vertex set of the kind-Z facet (when `ζ = 1`). -/
private def facetBound (VC ZS : Finset α) (x y a b : α) (ζ : ℤ) (v : α) : ℤ :=
  2 * (6 - (if v ∈ VC then 1 else 0) - (if v = a ∨ v = b then 1 else 0)) - 4 -
    ((if v = x then 1 else 0) + (if v = y then 1 else 0) +
      ζ * (if v ∈ ZS ∧ v ≠ a ∧ v ≠ b then 1 else 0))

/-- **Step 5**: `∑_v c_v (c_v - 1) ≤ 216 - 34 ζ` over `V = VC ⊔ {x, y, w}`, for the third nonedge
`{a, b}` of the shape of the labelling (clause (v)) and `ζ ∈ {0, 1}` (`Z ∋ x, y, w, a, b`, `|Z ∩
VC| = 2` if
`ζ = 1`). -/
private theorem sum_facetBound_le (VC ZS : Finset α) (x y w a b : α) (ζ : ℤ)
    (hVC : VC.card = 4) (hx : x ∉ VC) (hy : y ∉ VC) (hw : w ∉ VC) (hxy : x ≠ y) (hxw : x ≠ w)
    (hyw : y ≠ w) (hab : (a = x ∧ b = y) ∨ (a = w ∧ (b = x ∨ b = y ∨ b ∈ VC)))
    (hζ : (ζ = 0 ∧ ZS = ∅) ∨
      (ζ = 1 ∧ ({x, y, w, a, b} : Finset α) ⊆ ZS ∧ (ZS ∩ VC).card = 2)) :
    ∑ v ∈ insert x (insert y (insert w VC)),
        facetBound VC ZS x y a b ζ v * (facetBound VC ZS x y a b ζ v - 1) ≤ 216 - 34 * ζ := by
  have hyx := hxy.symm
  have hwx := hxw.symm
  have hwy := hyw.symm
  rw [Finset.sum_insert (by simp [hxy, hxw, hx]), Finset.sum_insert (by simp [hyw, hy])]
  rw [Finset.sum_insert hw]
  have hζ2 : ζ * ζ = ζ := by rcases hζ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  -- on `VC` away from `a, b`: `c_v (c_v - 1) = 30 - 10 ζ [v ∈ ZS]`
  have hpt : ∀ v ∈ VC, v ≠ a → v ≠ b →
      facetBound VC ZS x y a b ζ v * (facetBound VC ZS x y a b ζ v - 1) =
        30 - 10 * (ζ * (if v ∈ ZS then 1 else 0)) := fun v hv hva hvb ↦ by
    have hvx : v ≠ x := fun h ↦ hx (h ▸ hv)
    have hvy : v ≠ y := fun h ↦ hy (h ▸ hv)
    simp only [facetBound, hv, hva, hvb, hvx, hvy, ite_true, ite_false, or_self, ne_eq,
      not_false_eq_true, and_true]
    split_ifs <;> first | ring1 | linear_combination hζ2
  have hsumZ : ∀ s : Finset α,
      ∑ v ∈ s, ζ * (if v ∈ ZS then (1 : ℤ) else 0) = ζ * ((ZS ∩ s).card : ℤ) := fun s ↦ by
    rw [← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
  have hVCsum : ∑ v ∈ VC, facetBound VC ZS x y a b ζ v * (facetBound VC ZS x y a b ζ v - 1) =
      if b ∈ VC then 102 - 10 * ζ else 120 - 20 * ζ := by
    by_cases hbC : b ∈ VC
    · obtain ⟨rfl, -⟩ : a = w ∧ True := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨h, -⟩
        · exact absurd hbC hy
        · exact ⟨h, trivial⟩
      have haC : a ∉ VC := hw
      simp only [hbC, ite_true]
      rw [← Finset.add_sum_erase VC _ hbC,
        Finset.sum_congr rfl (fun v hv ↦ hpt v (Finset.mem_of_mem_erase hv)
          (fun h ↦ haC (h ▸ Finset.mem_of_mem_erase hv)) (Finset.ne_of_mem_erase hv)),
        Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, hsumZ,
        Finset.card_erase_of_mem hbC, hVC]
      have hfb : facetBound VC ZS x y a b ζ b = 4 := by
        have hbx : b ≠ x := fun h ↦ hx (h ▸ hbC)
        have hby : b ≠ y := fun h ↦ hy (h ▸ hbC)
        simp [facetBound, hbC, hbx, hby]
      rw [hfb]
      rcases hζ with ⟨rfl, -⟩ | ⟨rfl, hsub, hZC⟩
      · simp
      · have hbZ : b ∈ ZS := hsub (by simp)
        have : ZS ∩ VC.erase b = (ZS ∩ VC).erase b := Finset.inter_erase _ _ _
        rw [this, Finset.card_erase_of_mem (Finset.mem_inter.2 ⟨hbZ, hbC⟩), hZC]
        simp
    · have haC : a ∉ VC := by
        rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact hx
        · exact hw
      simp only [hbC, ite_false]
      rw [Finset.sum_congr rfl (fun v hv ↦ hpt v hv (fun h ↦ haC (h ▸ hv))
        (fun h ↦ hbC (h ▸ hv))), Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, hsumZ,
        hVC]
      rcases hζ with ⟨rfl, -⟩ | ⟨rfl, hsub, hZC⟩
      · simp
      · rw [hZC]
        simp
  rw [hVCsum]
  rcases hζ with ⟨rfl, rfl⟩ | ⟨rfl, hsub, hZC⟩
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | hb⟩
    · simp [facetBound, hx, hy, hw, hxy, hyx, hwx, hwy]
    · simp [facetBound, hx, hy, hw, hxy, hxw, hyw, hyx, hwx, hwy]
    · simp [facetBound, hx, hy, hw, hxy, hxw, hyw, hyx, hwx, hwy]
    · have hxb : x ≠ b := fun h ↦ hx (h ▸ hb)
      have hyb : y ≠ b := fun h ↦ hy (h ▸ hb)
      simp [facetBound, hx, hy, hw, hxy, hxw, hyw, hyx, hwx, hwy, hb, hxb, hyb]
  · have hxZ : x ∈ ZS := hsub (by simp)
    have hyZ : y ∈ ZS := hsub (by simp)
    have hwZ : w ∈ ZS := hsub (by simp)
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | hb⟩
    · simp [facetBound, hx, hy, hw, hxy, hyx, hwx, hwy, hxZ, hyZ, hwZ]
    · simp [facetBound, hx, hy, hw, hxy, hxw, hyw, hyx, hwx, hwy, hxZ, hyZ, hwZ]
    · simp [facetBound, hx, hy, hw, hxy, hxw, hyw, hyx, hwx, hwy, hxZ, hyZ, hwZ]
    · have hxb : x ≠ b := fun h ↦ hx (h ▸ hb)
      have hyb : y ≠ b := fun h ↦ hy (h ▸ hb)
      simp [facetBound, hx, hy, hw, hxy, hxw, hyw, hyx, hwx, hwy, hxZ, hyZ, hwZ, hb, hxb, hyb]

end Arithmetic

/-! ### Facet counts -/

namespace PolytopeSet

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- A facet of a four-polytope has at least four vertices. -/
private theorem four_le_ncard_extremePoints_facet (hX : PolytopeSet X) {R : Face X}
    (hR : R.rank = 4) : 4 ≤ (extremePoints ℝ (R : Set E)).ncard := by
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have h := hRp.finrank_vectorSpan_add_one_le_ncard
    (R.nonempty_of_rank_eq_add_one (k := 3) hR)
  rwa [R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR] at h

/-- Splitting a counted subtype by a predicate. -/
private theorem natCard_split {α : Type*} [Finite α] (p q : α → Prop) :
    Nat.card {a // p a} = Nat.card {a // p a ∧ q a} + Nat.card {a // p a ∧ ¬ q a} := by
  classical
  have := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.filter_filter]
  exact (Finset.card_filter_add_card_filter_not (s := Finset.univ.filter p) q).symm

/-- A sum of indicators over the facets of `X` counts the facets with the property. -/
private theorem finsum_ite_facets (hX : PolytopeSet X) (P : Face X → Prop) [DecidablePred P] :
    ∑ᶠ R : {R : Face X // R.rank = 4}, (if P R.val then (1 : ℤ) else 0) =
      Nat.card {G : Face X // G.rank = 4 ∧ P G} := by
  have := hX.finite_face
  have := Fintype.ofFinite {R : Face X // R.rank = 4}
  rw [finsum_eq_sum_of_fintype, Finset.sum_boole, ← Nat.card_congr
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun G : Face X ↦ G.rank = 4) P),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Step 3, one facet**: for a facet `G` with at most five vertices, `f₂(G) - 4` is
`[f₀(G) = 5] + [f₀(G) = 5 ∧ f₁(G) = 9]`: `0, 1, 2` for a tetrahedron, a square pyramid and a
kind-Z facet. -/
private theorem natCard_rank_three_sub_four_facet (hX : PolytopeSet X)
    (hcap : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5) {G : Face X}
    (hG : G.rank = 4) :
    (Nat.card {K : Face (G : Set E) // K.rank = 3} : ℤ) - 4 =
      (if (extremePoints ℝ (G : Set E)).ncard = 5 then 1 else 0) +
        (if (extremePoints ℝ (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 9 then 1 else 0) := by
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have h3 : finrank ℝ (vectorSpan ℝ (G : Set E)) = 3 :=
    G.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hG
  have h4 := four_le_ncard_extremePoints_facet hX hG
  have h5 := hcap G hG
  by_cases h : (extremePoints ℝ (G : Set E)).ncard = 5
  · rcases (five_vertex_counts hGp h3 h).1 with ⟨h8, h5'⟩ | ⟨h9, h6⟩
    · simp [h, h8, h5']
    · simp [h, h9, h6]
  · have h4' : (extremePoints ℝ (G : Set E)).ncard = 3 + 1 := by omega
    have := hGp.natCard_rank_eq_choose (by rw [h3]; exact h4') 3
    rw [h3] at this
    simp [h, this]

/-- If `deg v ≤ d` and `Q_v ≥ q` then the number of facets through `v` is at most `2 d - 4 - q`. -/
private theorem natCard_facets_le_of_degree (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hcap : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5) {v : E}
    (hv : v ∈ extremePoints ℝ X) {d q : ℤ} (hd : ({u | IsEdge X v u}.ncard : ℤ) ≤ d)
    (hq : q ≤ Nat.card {G : Face X // G.rank = 4 ∧ v ∈ (G : Set E) ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ v ∈ (K : Set E)} = 4}) :
    (Nat.card {G : Face X // G.rank = 4 ∧ v ∈ (G : Set E)} : ℤ) ≤ 2 * d - 4 - q := by
  have h := hX.natCard_facets_mem_eq_of_cap h4 hcap hv
  rw [hX.natCard_edges_mem_eq_ncard_isEdge hv] at h
  linarith

/-- The neighbours of `v`, a set `M` of non-neighbours and `v` itself are distinct vertices. -/
private theorem ncard_isEdge_add_le (hX : PolytopeSet X) (h7 : (extremePoints ℝ X).ncard = 7)
    {v : E} (hv : v ∈ extremePoints ℝ X) {M : Set E} (hM : M ⊆ extremePoints ℝ X) (hvM : v ∉ M)
    (hMe : ∀ m ∈ M, ¬ IsEdge X v m) : {u | IsEdge X v u}.ncard + M.ncard + 1 ≤ 7 := by
  have hN : {u | IsEdge X v u} ⊆ extremePoints ℝ X \ {v} := fun _ hu ↦
    ⟨IsEdge.mem_extremePoints_right hu,
      fun h ↦ (isEdge_iff_isFaceOf_segment.1 hu).1 (mem_singleton_iff.1 h).symm⟩
  have hfin := hX.extremePoints_finite
  have hMfin : M.Finite := hfin.subset hM
  have hNfin : {u | IsEdge X v u}.Finite := hfin.subset (hN.trans sdiff_subset)
  have hd1 : Disjoint {u | IsEdge X v u} M := disjoint_left.2 fun u hu hM' ↦ hMe u hM' hu
  have hd2 : Disjoint ({u | IsEdge X v u} ∪ M) {v} := by
    rw [disjoint_singleton_right]
    rintro (h | h)
    · exact (hN h).2 rfl
    · exact hvM h
  have hsub : {u | IsEdge X v u} ∪ M ∪ {v} ⊆ extremePoints ℝ X :=
    union_subset (union_subset (hN.trans sdiff_subset) hM) (singleton_subset_iff.2 hv)
  have := ncard_le_ncard hsub hfin
  rw [ncard_union_eq hd2 (hNfin.union hMfin), ncard_union_eq hd1 hNfin hMfin, ncard_singleton,
    h7] at this
  exact this

/-- In a square pyramid `Q` with base `C`, the apex `a` lies in four edges of `Q`. -/
private theorem natCard_edges_apex_eq_four (hX : PolytopeSet X) {Q C : Face X} (hQ4 : Q.rank = 4)
    (hCQ : C ≤ Q) {a : E} (haC : a ∉ (C : Set E))
    (hQ : extremePoints ℝ (Q : Set E) = insert a (extremePoints ℝ (C : Set E)))
    (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4)
    (hQ5 : (extremePoints ℝ (Q : Set E)).ncard = 5) :
    Nat.card {K : Face (Q : Set E) // K.rank = 2 ∧ a ∈ (K : Set E)} = 4 := by
  have hQp : PolytopeSet (Q : Set E) := Q.isFaceOf.polytopeSet hX
  have h3 : finrank ℝ (vectorSpan ℝ (Q : Set E)) = 3 :=
    Q.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hQ4
  have haV : a ∈ extremePoints ℝ (Q : Set E) := hQ ▸ mem_insert a _
  have haQ : a ∈ (Q : Set E) := extremePoints_subset haV
  have hle : extremePoints ℝ (C : Set E) ⊆ {u | IsEdge (Q : Set E) a u} := fun s hs ↦
    (isEdge_face_iff Q haQ (hCQ (extremePoints_subset hs))).2
      (isEdge_of_extremePoints_eq_insert hX hCQ haC hQ hs)
  have hfin : {u | IsEdge (Q : Set E) a u}.Finite :=
    hQp.extremePoints_finite.subset fun _ hu ↦ IsEdge.mem_extremePoints_right hu
  have h4 := ncard_le_ncard hle hfin
  rw [hC4] at h4
  have h := (five_vertex_counts hQp h3 hQ5).2.1 a haV
  rw [hQp.natCard_edges_mem_eq_ncard_isEdge haV] at h ⊢
  omega

/-- A square pyramid (five vertices, five two-faces) has eight edges, by Euler's relation. -/
private theorem natCard_edges_eq_eight (hX : PolytopeSet X) {Q : Face X} (hQ4 : Q.rank = 4)
    (hS : (extremePoints ℝ (Q : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q : Set E) // K.rank = 3} = 5) :
    Nat.card {K : Face (Q : Set E) // K.rank = 2} = 8 := by
  have hQp : PolytopeSet (Q : Set E) := Q.isFaceOf.polytopeSet hX
  have h := hQp.euler_three (Q.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hQ4)
  have hv : Nat.card {K : Face (Q : Set E) // K.rank = 1} = (extremePoints ℝ (Q : Set E)).ncard :=
    hQp.natCard_rank_eq_one
  rw [hS.2] at h
  omega

/-- **Step 4, degrees**: for the labelling of Setting (PS), every vertex `v` has
`deg v ≤ 6 - [v ∈ C] - [v ∈ {a, b}]`: it is not adjacent to a diagonal partner `s'` of `C` if
`v ∈ C`, and not to the other of `a, b` if `v ∈ {a, b}` (Step 1). -/
private theorem ncard_isEdge_le_six [DecidableEq E] (hX : PolytopeSet X)
    (h7 : (extremePoints ℝ X).ncard = 7)
    {C : Set E} {x y w a b : E} (VC : Finset E) (hVC : ∀ v, v ∈ VC ↔ v ∈ extremePoints ℝ C)
    (hCsub : extremePoints ℝ C ⊆ C) (hxC : x ∉ C) (hwC : w ∉ C) (hxy : x ≠ y) (hxw : x ≠ w)
    (hyw : y ≠ w)
    (hVX : extremePoints ℝ X = insert x (insert y (insert w (extremePoints ℝ C))))
    (hdiag : ∀ s ∈ extremePoints ℝ C, ∃ s' ∈ extremePoints ℝ C, s' ≠ s ∧ ¬ IsEdge X s s')
    (nab : ¬ IsEdge X a b)
    (hab : (a = x ∧ b = y) ∨ (a = w ∧ (b = x ∨ b = y ∨ b ∈ extremePoints ℝ C)))
    {v : E} (hv : v ∈ extremePoints ℝ X) :
    ({u | IsEdge X v u}.ncard : ℤ) ≤
      6 - (if v ∈ VC then 1 else 0) - (if v = a ∨ v = b then 1 else 0) := by
  have hxV : x ∈ extremePoints ℝ X := hVX ▸ mem_insert _ _
  have hyV : y ∈ extremePoints ℝ X := hVX ▸ mem_insert_of_mem _ (mem_insert _ _)
  have hwV : w ∈ extremePoints ℝ X :=
    hVX ▸ mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _))
  have hCV : extremePoints ℝ C ⊆ extremePoints ℝ X := fun s hs ↦
    hVX ▸ mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ hs))
  have haV : a ∈ extremePoints ℝ X := by
    rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have hbV : b ∈ extremePoints ℝ X := by
    rcases hab with ⟨-, rfl⟩ | ⟨-, rfl | rfl | hb⟩
    exacts [hyV, hxV, hyV, hCV hb]
  have haC : a ∉ C := by rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have hab' : a ≠ b := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | hb⟩
    exacts [hxy, hxw.symm, hyw.symm, fun h ↦ hwC (h ▸ hCsub hb)]
  have hba : ¬ IsEdge X b a := fun h ↦ nab h.symm
  by_cases hvC : v ∈ extremePoints ℝ C
  · obtain ⟨s', hs'C, hs'v, hns⟩ := hdiag v hvC
    have hvVC : v ∈ VC := (hVC v).2 hvC
    have hva : v ≠ a := fun h ↦ haC (h ▸ hCsub hvC)
    have hsa : s' ≠ a := fun h ↦ haC (h ▸ hCsub hs'C)
    by_cases hvb : v = b
    · subst hvb
      have h := ncard_isEdge_add_le hX h7 hv (M := {s', a})
        (insert_subset (hCV hs'C) (singleton_subset_iff.2 haV))
        (by simp [Ne.symm hs'v, hva]) (by
          rintro m (rfl | rfl)
          · exact hns
          · exact hba)
      rw [ncard_pair hsa] at h
      simp [hvVC, hva]
      omega
    · have h := ncard_isEdge_add_le hX h7 hv (M := {s'}) (singleton_subset_iff.2 (hCV hs'C))
        (by simpa using Ne.symm hs'v) (by rintro m rfl; exact hns)
      rw [ncard_singleton] at h
      simp only [hvVC, hva, hvb, ite_true, or_self, ite_false]
      omega
  · have hvVC : v ∉ VC := fun h ↦ hvC ((hVC v).1 h)
    by_cases hva : v = a
    · subst hva
      have h := ncard_isEdge_add_le hX h7 hv (M := {b}) (singleton_subset_iff.2 hbV)
        (by simpa using hab') (by rintro m rfl; exact nab)
      rw [ncard_singleton] at h
      simp only [hvVC, ite_false, true_or, ite_true]
      omega
    · by_cases hvb : v = b
      · subst hvb
        have h := ncard_isEdge_add_le hX h7 hv (M := {a}) (singleton_subset_iff.2 haV)
          (by simpa using hab'.symm) (by rintro m rfl; exact hba)
        rw [ncard_singleton] at h
        simp only [hvVC, ite_false, or_true, ite_true]
        omega
      · have h := ncard_isEdge_add_le hX h7 hv (M := ∅) (empty_subset _) (by simp)
          (by simp)
        rw [ncard_empty] at h
        simp only [hvVC, hva, hvb, ite_false, or_self]
        omega

/-- A single element of a predicate counts at least once. -/
private theorem one_le_natCard {α : Type*} [Finite α] {p : α → Prop} {a : α} (h : p a) :
    1 ≤ Nat.card {a // p a} :=
  Nat.card_pos_iff.2 ⟨⟨⟨a, h⟩⟩, inferInstance⟩

/-- Two distinct elements of a predicate count at least twice. -/
private theorem two_le_natCard {α : Type*} [Finite α] {p : α → Prop} {a b : α} (ha : p a)
    (hb : p b) (hne : a ≠ b) : 2 ≤ Nat.card {a // p a} := by
  have h := ncard_le_ncard (s := {a, b}) (t := {a | p a})
    (insert_subset ha (singleton_subset_iff.2 hb)) (toFinite _)
  rwa [ncard_pair hne, ← Nat.card_coe_set_eq] at h

/-- **Step 4, degree-four facets**: the facets in which `v` has degree `4` number at least
`[v = x] + [v = y] + ζ [v ∈ Z ∖ {a, b}]`, as `Q₁` is one at `x`, `Q₂` one at `y`, and the kind-Z
facet one at each of its vertices other than `a, b`. -/
private theorem le_natCard_facets_degree_four [DecidableEq E] (hX : PolytopeSet X)
    {Q₁ Q₂ : Face X} {x y a b : E} (hxy : x ≠ y) (ZS : Finset E) {ζ : ℤ}
    (hζ : ζ = 0 ∨ ζ = 1)
    (hPx : Q₁.rank = 4 ∧ x ∈ (Q₁ : Set E) ∧
      Nat.card {K : Face (Q₁ : Set E) // K.rank = 2 ∧ x ∈ (K : Set E)} = 4)
    (hPy : Q₂.rank = 4 ∧ y ∈ (Q₂ : Set E) ∧
      Nat.card {K : Face (Q₂ : Set E) // K.rank = 2 ∧ y ∈ (K : Set E)} = 4)
    (hZq : ∀ v ∈ ZS, v ≠ a → v ≠ b → ∃ R : Face X, R ≠ Q₁ ∧ R ≠ Q₂ ∧ R.rank = 4 ∧
      v ∈ (R : Set E) ∧ Nat.card {K : Face (R : Set E) // K.rank = 2 ∧ v ∈ (K : Set E)} = 4)
    (v : E) :
    (if v = x then 1 else 0) + (if v = y then 1 else 0) +
        ζ * (if v ∈ ZS ∧ v ≠ a ∧ v ≠ b then 1 else 0) ≤
      (Nat.card {G : Face X // G.rank = 4 ∧ v ∈ (G : Set E) ∧
        Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ v ∈ (K : Set E)} = 4} : ℤ) := by
  have := hX.finite_face
  set N := Nat.card {G : Face X // G.rank = 4 ∧ v ∈ (G : Set E) ∧
    Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ v ∈ (K : Set E)} = 4} with hN
  by_cases hz : v ∈ ZS ∧ v ≠ a ∧ v ≠ b
  · obtain ⟨R, hR1, hR2, hRP⟩ := hZq v hz.1 hz.2.1 hz.2.2
    by_cases hvx : v = x
    · subst hvx
      have h2 : 2 ≤ N := two_le_natCard hPx hRP hR1.symm
      simp only [hxy, hz, ite_true, ite_false]
      rcases hζ with rfl | rfl <;> omega
    · by_cases hvy : v = y
      · subst hvy
        have h2 : 2 ≤ N := two_le_natCard hPy hRP hR2.symm
        simp only [hvx, hz, ite_true, ite_false]
        rcases hζ with rfl | rfl <;> omega
      · have h1 : 1 ≤ N := one_le_natCard hRP
        simp only [hvx, hvy, hz, ite_false]
        rcases hζ with rfl | rfl <;> omega
  · simp only [hz, ite_false, mul_zero, add_zero]
    by_cases hvx : v = x
    · subst hvx
      have h1 : 1 ≤ N := one_le_natCard hPx
      simp only [hxy, ite_true, ite_false]
      omega
    · by_cases hvy : v = y
      · subst hvy
        have h1 : 1 ≤ N := one_le_natCard hPy
        simp only [hvx, ite_true, ite_false]
        omega
      · simp only [hvx, hvy, ite_false]
        positivity

/-- `k (k - 1)` is monotone on the nonnegative integers. -/
private theorem mul_pred_le {k c : ℤ} (h0 : 0 ≤ k) (h : k ≤ c) : k * (k - 1) ≤ c * (c - 1) := by
  rcases h0.eq_or_lt with rfl | hk
  · rcases (h0.trans h).eq_or_lt with rfl | hc <;> nlinarith
  · nlinarith

/-- Splitting a count into two predicates, up to equivalence of the predicates. -/
private theorem natCard_split' {α : Type*} [Finite α] {p q r s : α → Prop}
    (hr : ∀ a, r a ↔ p a ∧ q a) (hs : ∀ a, s a ↔ p a ∧ ¬ q a) :
    Nat.card {a // p a} = Nat.card {a // r a} + Nat.card {a // s a} := by
  rw [natCard_split p q, Nat.card_congr (Equiv.subtypeEquivRight hr),
    Nat.card_congr (Equiv.subtypeEquivRight hs)]

/-- **Part (a)**: let `X` be a polytope of dimension `4` with seven vertices
and eighteen edges, `Q₁ ≠ Q₂` facets with five vertices and five facets each (kind S), and `C` a
square (rank `3`, four vertices) with `C ≤ Q₁`, `C ≤ Q₂`. Then at least twelve unordered pairs of
facets cover `V(X)`: `coverFacetPairs X ≥ 24` ordered pairs. -/
theorem twenty_four_le_coverFacetPairs_of_shared_base (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h7 : (extremePoints ℝ X).ncard = 7)
    (h18 : Nat.card {K : Face X // K.rank = 2} = 18)
    {Q₁ Q₂ C : Face X} (hQ₁ : Q₁.rank = 4) (hQ₂ : Q₂.rank = 4) (hne : Q₁ ≠ Q₂)
    (hS₁ : (extremePoints ℝ (Q₁ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₁ : Set E) // K.rank = 3} = 5)
    (hS₂ : (extremePoints ℝ (Q₂ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₂ : Set E) // K.rank = 3} = 5)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hC₁ : C ≤ Q₁)
    (hC₂ : C ≤ Q₂) : 24 ≤ coverFacetPairs X := by
  classical
  have hfin := hX.finite_face
  have hcap : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5 := fun G hG ↦
    ncard_extremePoints_facet_le_five_of_shared_base hX h4 (by omega) hQ₁ hQ₂ hne hS₁ hS₂ hC hC4
      hC₁ hC₂ (by omega) G hG
  obtain ⟨x, y, w, a, b, ⟨hxC, hyC, hwC, hxy, hxw, hyw⟩, hVX, ⟨hVQ₁, hVQ₂⟩, hdiag, ⟨nab, hab⟩,
    hR, hle⟩ := exists_labelling_of_shared_base_of_ncard_eq_seven hX h4 h7 h18 hQ₁ hQ₂ hne hS₁
      hS₂ hC hC4 hC₁ hC₂
  have hVCfin := (C.isFaceOf.polytopeSet hX).extremePoints_finite
  obtain ⟨VC, hVC⟩ : ∃ VC : Finset E, ∀ v, v ∈ VC ↔ v ∈ extremePoints ℝ (C : Set E) :=
    ⟨hVCfin.toFinset, fun v ↦ hVCfin.mem_toFinset⟩
  have hVCcard : VC.card = 4 := by
    rw [← hC4, ← ncard_coe_finset]
    congr 1
    ext v
    simpa using hVC v
  have hxV : x ∈ extremePoints ℝ X := hVX ▸ mem_insert _ _
  have hyV : y ∈ extremePoints ℝ X := hVX ▸ mem_insert_of_mem _ (mem_insert _ _)
  have hwV : w ∈ extremePoints ℝ X :=
    hVX ▸ mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _))
  have haV : a ∈ extremePoints ℝ X := by rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have hbV : b ∈ extremePoints ℝ X := by
    rcases hab with ⟨-, rfl⟩ | ⟨-, rfl | rfl | hb⟩
    exacts [hyV, hxV, hyV, hVX ▸ mem_insert_of_mem _ (mem_insert_of_mem _
      (mem_insert_of_mem _ hb))]
  -- the facets by kind
  set ζ := Nat.card {R : Face X // R.rank = 4 ∧ R ≠ Q₁ ∧ R ≠ Q₂ ∧
    (extremePoints ℝ (R : Set E)).ncard = 5} with hζdef
  have hQe₁ := natCard_edges_eq_eight hX hQ₁ hS₁
  have hQe₂ := natCard_edges_eq_eight hX hQ₂ hS₂
  have hZc : Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} = ζ := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun G ↦ ⟨?_, ?_⟩)
    · rintro ⟨h4G, h5, h9⟩
      refine ⟨h4G, fun h ↦ ?_, fun h ↦ ?_, h5⟩
      · rw [h] at h9; omega
      · rw [h] at h9; omega
    · rintro ⟨h4G, h1, h2, h5⟩
      exact ⟨h4G, h5, (hR G h4G h1 h2 h5).2.2.2.2.2.2.1⟩
  have hSc : Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 8} = 2 := by
    have hset : {G : Face X | G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
        Nat.card {K : Face (G : Set E) // K.rank = 2} = 8} = {Q₁, Q₂} := by
      ext G
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨h4G, h5, h8⟩
        by_contra hcon
        push Not at hcon
        have := (hR G h4G hcon.1 hcon.2 h5).2.2.2.2.2.2.1
        omega
      · rintro (rfl | rfl)
        exacts [⟨hQ₁, hS₁.1, hQe₁⟩, ⟨hQ₂, hS₂.1, hQe₂⟩]
    refine (Nat.card_coe_set_eq {G : Face X | G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 8}).trans ?_
    rw [hset, ncard_pair hne]
  have hLc := natCard_split' (α := Face X) (p := fun G ↦ G.rank = 4 ∧
      (extremePoints ℝ (G : Set E)).ncard = 5) (q := fun G ↦
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 8)
    (r := fun G ↦ G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 8)
    (s := fun G ↦ G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9)
    (fun G ↦ and_assoc.symm)
    (fun G ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, by omega⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, by
      have := (five_vertex_counts (Y := (G : Set E)) (G.isFaceOf.polytopeSet hX)
        (G.finrank_vectorSpan_of_rank_eq_add_one (k := 3) h1) h2).1
      omega⟩⟩)
  have hFc := natCard_split' (α := Face X) (p := fun G ↦ G.rank = 4)
    (q := fun G ↦ (extremePoints ℝ (G : Set E)).ncard = 5)
    (r := fun G ↦ G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5)
    (s := fun G ↦ G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 4) (fun G ↦ Iff.rfl)
    (fun G ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by
      have := four_le_ncard_extremePoints_facet hX h1
      have := hcap G h1
      omega⟩⟩)
  -- Step 3: `t + 2 ζ = 8`
  have hE3 := hX.finsum_natCard_rank_three_ridges h4
  rw [finsum_congr fun R ↦ natCard_rank_three_sub_four_facet hX hcap R.property,
    finsum_add_distrib (toFinite _) (toFinite _),
    finsum_ite_facets hX (fun G ↦ (extremePoints ℝ (G : Set E)).ncard = 5),
    finsum_ite_facets hX (fun G ↦ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9)] at hE3
  simp only [vertexSurplus, facetSurplus, charge, h7, h18] at hE3
  have hζ1 : ζ ≤ 1 := hle
  have hF : (Nat.card {G : Face X // G.rank = 4} : ℤ) = 10 - ζ := by
    omega
  -- the kind-Z facet, when `ζ = 1`
  obtain ⟨ZS, hZS, hZq⟩ : ∃ ZS : Finset E, ((ζ : ℤ) = 0 ∧ ZS = ∅ ∨ (ζ : ℤ) = 1 ∧
      ({x, y, w, a, b} : Finset E) ⊆ ZS ∧ (ZS ∩ VC).card = 2) ∧
      ∀ v ∈ ZS, v ≠ a → v ≠ b → ∃ R : Face X, R ≠ Q₁ ∧ R ≠ Q₂ ∧ R.rank = 4 ∧
        v ∈ (R : Set E) ∧
        Nat.card {K : Face (R : Set E) // K.rank = 2 ∧ v ∈ (K : Set E)} = 4 := by
    rcases Nat.lt_or_ge ζ 1 with h0 | h1
    · exact ⟨∅, Or.inl ⟨by omega, rfl⟩, by simp⟩
    · obtain ⟨⟨R, hR4, hR1, hR2, hR5⟩, -⟩ := Nat.card_pos_iff.1 (show 0 < ζ by omega)
      obtain ⟨hxR, hyR, hwR, haR, hbR, hinter, -, hdeg⟩ := hR R hR4 hR1 hR2 hR5
      have hRfin : (extremePoints ℝ (R : Set E)).Finite :=
        (R.isFaceOf.polytopeSet hX).extremePoints_finite
      have hVR : extremePoints ℝ (R : Set E) = (R : Set E) ∩ extremePoints ℝ X :=
        R.isFaceOf.extremePoints_eq
      refine ⟨hRfin.toFinset, Or.inr ⟨by omega, fun v hv ↦ ?_, ?_⟩, fun v hv hva hvb ↦
        ⟨R, hR1, hR2, hR4, extremePoints_subset (hRfin.mem_toFinset.1 hv),
          hdeg v (hRfin.mem_toFinset.1 hv) hva hvb⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [hRfin.mem_toFinset, hVR]
        rcases hv with rfl | rfl | rfl | rfl | rfl <;> constructor <;> assumption
      · have : (↑(hRfin.toFinset ∩ VC) : Set E) =
            extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (C : Set E) := by
          ext v
          simp [hVC]
        rw [← ncard_coe_finset, this, hinter]
  -- Step 4: the number of facets through each vertex
  have hk : ∀ v ∈ extremePoints ℝ X,
      (Nat.card {G : Face X // G.rank = 4 ∧ v ∈ (G : Set E)} : ℤ) ≤
        facetBound VC ZS x y a b ζ v := fun v hv ↦ by
    have hD := ncard_isEdge_le_six hX h7 VC hVC extremePoints_subset hxC hwC hxy hxw hyw hVX hdiag
      nab hab hv
    have hPx : Q₁.rank = 4 ∧ x ∈ (Q₁ : Set E) ∧
        Nat.card {K : Face (Q₁ : Set E) // K.rank = 2 ∧ x ∈ (K : Set E)} = 4 :=
      ⟨hQ₁, extremePoints_subset (hVQ₁ ▸ mem_insert _ _),
        natCard_edges_apex_eq_four hX hQ₁ hC₁ hxC hVQ₁ hC4 hS₁.1⟩
    have hPy : Q₂.rank = 4 ∧ y ∈ (Q₂ : Set E) ∧
        Nat.card {K : Face (Q₂ : Set E) // K.rank = 2 ∧ y ∈ (K : Set E)} = 4 :=
      ⟨hQ₂, extremePoints_subset (hVQ₂ ▸ mem_insert _ _),
        natCard_edges_apex_eq_four hX hQ₂ hC₂ hyC hVQ₂ hC4 hS₂.1⟩
    have hQ := le_natCard_facets_degree_four hX hxy ZS (ζ := ζ) (by omega) hPx hPy hZq v
    have := natCard_facets_le_of_degree hX h4 hcap hv hD hQ
    unfold facetBound
    linarith
  -- Step 5: the second moment
  have hVfin : hX.extremePoints_finite.toFinset = insert x (insert y (insert w VC)) := by
    ext v
    simp [hVX, hVC]
  have hsum : ∑ v ∈ hX.extremePoints_finite.toFinset,
      (facetExcess X v + 4) * (facetExcess X v + 3) ≤ 216 - 34 * (ζ : ℤ) := by
    calc _ ≤ ∑ v ∈ hX.extremePoints_finite.toFinset,
          facetBound VC ZS x y a b ζ v * (facetBound VC ZS x y a b ζ v - 1) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have e : facetExcess X v + 4 =
              (Nat.card {G : Face X // G.rank = 4 ∧ v ∈ (G : Set E)} : ℤ) := by
            unfold facetExcess; ring
          rw [show facetExcess X v + 3 = (facetExcess X v + 4) - 1 by ring, e]
          exact mul_pred_le (Int.natCast_nonneg _)
            (hk v (hX.extremePoints_finite.mem_toFinset.1 hv))
      _ ≤ 216 - 34 * (ζ : ℤ) := by
          rw [hVfin]
          exact sum_facetBound_le VC ZS x y w a b ζ hVCcard
            (fun h ↦ hxC (extremePoints_subset ((hVC x).1 h)))
            (fun h ↦ hyC (extremePoints_subset ((hVC y).1 h)))
            (fun h ↦ hwC (extremePoints_subset ((hVC w).1 h))) hxy hxw hyw
            (hab.imp id fun h ↦ ⟨h.1, h.2.imp id (Or.imp id (hVC b).2)⟩) hZS
  -- Step 6: the count
  have hcov := coverFacetPairs_eq hX h4 h7 hcap
  have hTv : (Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 4} : ℤ) =
      8 - 2 * ζ := by omega
  have hLv : (Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5} : ℤ) =
      2 + ζ := by omega
  rw [hF, hTv, hLv, hSc, hZc] at hcov
  have : (24 : ℤ) ≤ coverFacetPairs X := by
    rcases (by omega : (ζ : ℤ) = 0 ∨ (ζ : ℤ) = 1) with h | h <;>
      simp only [h] at hcov hsum <;> norm_num at hcov hsum <;> linarith
  exact_mod_cast this

end PolytopeSet

/-- **Part (b)**: if `H` is a polytope with core point `0` in a space `W` of
dimension `4`, with seven vertices, eighteen edges and two square-pyramid facets `Q₁ ≠ Q₂` with a
common square `C`, then every polytope `X'` combinatorially equivalent to `H°` has at least `24`
ordered strictly antipodal vertex pairs (twelve unordered pairs). -/
theorem twenty_four_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_shared_base
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {H : Set W}
    (hH : PolytopeSet H) (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ H) (hW : finrank ℝ W = 4)
    (h7 : (extremePoints ℝ H).ncard = 7) (h18 : Nat.card {K : Face H // K.rank = 2} = 18)
    {Q₁ Q₂ C : Face H} (hQ₁ : Q₁.rank = 4) (hQ₂ : Q₂.rank = 4) (hne : Q₁ ≠ Q₂)
    (hS₁ : (extremePoints ℝ (Q₁ : Set W)).ncard = 5 ∧
      Nat.card {K : Face (Q₁ : Set W) // K.rank = 3} = 5)
    (hS₂ : (extremePoints ℝ (Q₂ : Set W)).ncard = 5 ∧
      Nat.card {K : Face (Q₂ : Set W) // K.rank = 3} = 5)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set W)).ncard = 4) (hC₁ : C ≤ Q₁)
    (hC₂ : C ≤ Q₂)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {X' : Set E}
    (hX' : PolytopeSet X') (hX'H : CombEquiv X' (polar H)) :
    24 ≤ Nat.card {p : E × E // IsStrictlyAntipodal X' p.1 p.2} := by
  have h4 : finrank ℝ (vectorSpan ℝ H) = 4 := by
    rw [vectorSpan_eq_top_of_core h0, finrank_top, hW]
  exact (hH.twenty_four_le_coverFacetPairs_of_shared_base h4 h7 h18 hQ₁ hQ₂ hne hS₁ hS₂ hC hC4
    hC₁ hC₂).trans
    (coverFacetPairs_le_natCard_isStrictlyAntipodal_of_combEquiv_polar hH h0 hW hX' hX'H)

end KalaiD5
