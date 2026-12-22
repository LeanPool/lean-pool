/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Pyramid
public import LeanPool.KalaiD5.LocalGeometry.ChargeFourCap
public import LeanPool.KalaiD5.LocalGeometry.ComplementaryTetrahedra
public import LeanPool.KalaiD5.LocalGeometry.SmallFacets
public import LeanPool.KalaiD5.LocalGeometry.SparseFacets
public import LeanPool.KalaiD5.LocalGeometry.SquareRemainder
public import LeanPool.KalaiD5.LocalGeometry.TetrahedralIncidence

/-!
# No facet of charge four and square cost zero

* `CentralAt.squareCost_ne_zero_of_charge_eq_four`: in a centrally symmetric five-polytope with at
  most sixteen facets, a nonpyramidal facet with eight vertices and charge `4` has nonzero square
  cost `κ`.

If `κ = 0` then `ρ = 0`
(`squareCost_eq_of_finrank_eq_four`), so the facet `F` is a sparse four-polytope (the charge-four
cap, `signature_of_sparse`): it has `e + 5` facets, `e ∈ {3, 4, 5}`, with `2 e - 4` tetrahedra and
`5 - e` bipyramids. The `e - 2` pairs of complementary tetrahedra of
`CentralAt.exists_complementary_tetrahedra` use every tetrahedron, so `T(w) = e - 2` at every
vertex `w`; the tetrahedral parity (`even_natCard_tetrahedra_add_apices`) gives
`Z^(w) ≡ e (mod 2)`, while the two apices of each bipyramid (`PolytopeSet.ncard_apices`) give
`∑_w Z^(w) = 2 (5 - e)`. Both are incompatible, by cases on `e`.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

namespace PolytopeSet

/-- `V S`: the vertices (extreme points) of `S`. -/
local notation "V" => extremePoints ℝ

omit [FiniteDimensional ℝ E] in
private theorem natCard_subtype_eq_ncard {α : Type*} (p : α → Prop) :
    Nat.card {a // p a} = {a | p a}.ncard := Nat.card_coe_set_eq {a | p a}

omit [FiniteDimensional ℝ E] in
/-- A vertex of `X` lies in a face `K` of `X` iff it is a vertex of `K`. -/
private theorem mem_iff_mem_extremePoints {X : Set E} {w : E} (hw : w ∈ V X) (K : Face X) :
    w ∈ (K : Set E) ↔ w ∈ V (K : Set E) := by
  have h : V (K : Set E) = (K : Set E) ∩ V X := K.isFaceOf.extremePoints_eq
  rw [h]
  exact ⟨fun h ↦ ⟨h, hw⟩, fun h ↦ h.1⟩

omit [FiniteDimensional ℝ E] in
/-- In a sparse four-polytope `X`, at least `e - 2` pairs of complementary tetrahedra, no
tetrahedron used twice, put exactly `e - 2` tetrahedra through every vertex `w`: each pair has one
member through `w` and one avoiding `w`, and there are `2 e - 4` tetrahedra. -/
private theorem natCard_tetrahedra_mem_eq {X : Set E} {w : E} (hw : w ∈ V X)
    (hT : (Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4} : ℤ) =
      2 * facetSurplus X - 4)
    {M : Finset (Face X × Face X)} (hMc : facetSurplus X - 2 ≤ M.card)
    (hM : ∀ p ∈ M, p.1.rank = 4 ∧ p.2.rank = 4 ∧ (V (p.1 : Set E)).ncard = 4 ∧
      (V (p.2 : Set E)).ncard = 4 ∧ Disjoint (V (p.1 : Set E)) (V (p.2 : Set E)) ∧
      V (p.1 : Set E) ∪ V (p.2 : Set E) = V X)
    (hdist : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    (hfin : Finite (Face X)) :
    (Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4 ∧ w ∈ (G : Set E)} : ℤ) =
      facetSurplus X - 2 := by
  classical
  let Tset : Set (Face X) := {G | G.rank = 4 ∧ (V (G : Set E)).ncard = 4}
  let Tw : Set (Face X) := {G | G.rank = 4 ∧ (V (G : Set E)).ncard = 4 ∧ w ∈ (G : Set E)}
  have hTw : Tw ⊆ Tset := fun G hG ↦ ⟨hG.1, hG.2.1⟩
  have hone : ∀ p ∈ M, (w ∈ (p.1 : Set E) → w ∉ (p.2 : Set E)) ∧
      (w ∉ (p.1 : Set E) → w ∈ (p.2 : Set E)) := fun p hp ↦ by
    obtain ⟨-, -, -, -, hd, hu⟩ := hM p hp
    have hw' : w ∈ V (p.1 : Set E) ∪ V (p.2 : Set E) := hu ▸ hw
    refine ⟨fun h1 h2 ↦ ?_, fun h1 ↦ ?_⟩
    · exact Set.disjoint_left.1 hd ((mem_iff_mem_extremePoints hw _).1 h1)
        ((mem_iff_mem_extremePoints hw _).1 h2)
    · rcases hw' with h | h
      · exact absurd ((mem_iff_mem_extremePoints hw _).2 h) h1
      · exact (mem_iff_mem_extremePoints hw _).2 h
  let g : Face X × Face X → Face X := fun p ↦ if w ∈ (p.1 : Set E) then p.1 else p.2
  let g' : Face X × Face X → Face X := fun p ↦ if w ∈ (p.1 : Set E) then p.2 else p.1
  have hg_inj : Set.InjOn g (M : Set (Face X × Face X)) := fun p hp q hq h ↦ by
    by_contra hpq
    obtain ⟨a, b, c, d⟩ := hdist p hp q hq hpq
    simp only [g] at h
    split_ifs at h <;> first | exact a h | exact b h | exact c h | exact d h
  have hg'_inj : Set.InjOn g' (M : Set (Face X × Face X)) := fun p hp q hq h ↦ by
    by_contra hpq
    obtain ⟨a, b, c, d⟩ := hdist p hp q hq hpq
    simp only [g'] at h
    split_ifs at h <;> first | exact a h | exact b h | exact c h | exact d h
  have h1 : (M : Set (Face X × Face X)).ncard ≤ Tw.ncard := by
    refine Set.ncard_le_ncard_of_injOn g (fun p hp ↦ ?_) hg_inj (Set.toFinite _)
    obtain ⟨hr1, hr2, hc1, hc2, -⟩ := hM p hp
    by_cases h : w ∈ (p.1 : Set E)
    · simp only [g, h, ↓reduceIte]
      exact ⟨hr1, hc1, h⟩
    · simp only [g, h, ↓reduceIte]
      exact ⟨hr2, hc2, (hone p hp).2 h⟩
  have h2 : (M : Set (Face X × Face X)).ncard ≤ (Tset \ Tw).ncard := by
    refine Set.ncard_le_ncard_of_injOn g' (fun p hp ↦ ?_) hg'_inj (Set.toFinite _)
    obtain ⟨hr1, hr2, hc1, hc2, -⟩ := hM p hp
    by_cases h : w ∈ (p.1 : Set E)
    · simp only [g', h, ↓reduceIte]
      exact ⟨⟨hr2, hc2⟩, fun h' ↦ (hone p hp).1 h h'.2.2⟩
    · simp only [g', h, ↓reduceIte]
      exact ⟨⟨hr1, hc1⟩, fun h' ↦ h h'.2.2⟩
  have h3 := Set.ncard_sdiff_add_ncard_of_subset hTw (Set.toFinite Tset)
  have hTc : Tset.ncard = Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4} :=
    (natCard_subtype_eq_ncard _).symm
  have hTwc : Tw.ncard = Nat.card {G : Face X //
      G.rank = 4 ∧ (V (G : Set E)).ncard = 4 ∧ w ∈ (G : Set E)} :=
    (natCard_subtype_eq_ncard _).symm
  rw [Set.ncard_coe_finset] at h1 h2
  rw [← hTwc]
  omega

omit [FiniteDimensional ℝ E] in
/-- Counting the pairs of a vertex and a bipyramidal facet with that apex: every bipyramid has
two apices (`PolytopeSet.ncard_apices`), so `∑_w Z^(w) = 2 #Z`. -/
private theorem sum_natCard_apices_eq {X : Set E} (hX : PolytopeSet X)
    (hfinV : (V X).Finite) (hfin : Finite (Face X)) :
    ∑ w ∈ hfinV.toFinset, (Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 9 ∧ w ∈ (G : Set E) ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3} : ℤ) =
      2 * (Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
        Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} : ℤ) := by
  classical
  have := Fintype.ofFinite (Face X)
  let Zf : Finset (Face X) := Finset.univ.filter fun G ↦ G.rank = 4 ∧
    (V (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank = 2} = 9
  let r : E → Face X → Prop := fun w G ↦ w ∈ (G : Set E) ∧
    Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3
  have hA : ∀ w : E, Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9 ∧ w ∈ (G : Set E) ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3} =
      (Zf.filter (r w)).card := fun w ↦ by
    rw [natCard_subtype_eq_ncard, ← Set.ncard_coe_finset]
    congr 1
    ext G
    simp [Zf, r, and_assoc]
  have hB : ∀ G ∈ Zf, (hfinV.toFinset.filter (fun w ↦ r w G)).card = 2 := fun G hG ↦ by
    simp only [Zf, Finset.mem_filter, Finset.mem_univ, true_and] at hG
    obtain ⟨h4', h5, h9⟩ := hG
    have hne : (G : Set E).Nonempty := Face.nonempty_of_rank_eq_add_one G (k := 3) h4'
    have h3 : finrank ℝ (vectorSpan ℝ (G : Set E)) = 3 := by
      have := Face.rank_eq_finrank_vectorSpan_add_one G hne
      omega
    have := (G.isFaceOf.polytopeSet hX).ncard_apices h3 h5 h9
    refine Eq.trans (Set.ncard_coe_finset _).symm (Eq.trans (congrArg Set.ncard ?_) this)
    ext w
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, r, Set.mem_ofPred_eq]
    have hV : V (G : Set E) = (G : Set E) ∩ V X := G.isFaceOf.extremePoints_eq
    constructor
    · rintro ⟨hw, hwG, hd⟩
      exact ⟨(mem_iff_mem_extremePoints hw G).1 hwG, hd⟩
    · rintro ⟨hw, hd⟩
      have hw' : w ∈ (G : Set E) ∩ V X := hV ▸ hw
      exact ⟨hw'.2, hw'.1, hd⟩
  have hbip := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := hfinV.toFinset)
    (t := Zf) r
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hbip
  have hZc : Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} = Zf.card := by
    rw [natCard_subtype_eq_ncard, ← Set.ncard_coe_finset]
    congr 1
    ext G
    simp [Zf]
  simp only [hA]
  rw [hZc]
  rw [← Nat.cast_sum, hbip, Finset.sum_congr rfl hB]
  simp [mul_comm]

end PolytopeSet

omit [FiniteDimensional ℝ E] in
/-- **The no zero four lemma**: let `X` be a centrally symmetric five-polytope with centre `0` and
at
most sixteen facets. A facet `F` of `X` with eight vertices that is not a pyramid and has charge
`u(F) = 4` has square cost `κ(F) ≠ 0`. -/
theorem CentralAt.squareCost_ne_zero_of_charge_eq_four {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) (hm : fv X 5 ≤ 16)
    {F : Face X} (hF : F.rank = 5) (h8 : (extremePoints ℝ (F : Set E)).ncard = 8)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    (hu : charge (F : Set E) = 4) : squareCost (F : Set E) ≠ 0 := by
  classical
  intro hκ
  have hY : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have hne : (F : Set E).Nonempty := Face.nonempty_of_rank_eq_add_one F (k := 4) hF
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one F hne
    omega
  have hv : vertexSurplus (F : Set E) = 3 := by simp [vertexSurplus, h8]
  have hρ : squareRemainder (F : Set E) = 0 := by
    have := hY.squareCost_eq_of_finrank_eq_four h4
    rw [hκ, hu, hv] at this
    linarith
  have hcap := hY.ncard_extremePoints_facet_le_five_of_squareRemainder_eq_zero h4 hv hu hnp hρ
  have h20 : Nat.card {K : Face (F : Set E) // K.rank = 2} ≤ 20 := by
    have : charge (F : Set E) = (Nat.card {K : Face (F : Set E) // K.rank = 2} : ℤ) -
      2 * ((extremePoints ℝ (F : Set E)).ncard : ℤ) := rfl
    omega
  have hlow := hY.eight_le_natCard_facets_of_sparse h4 h8 h20 hcap
  have hhigh := hY.natCard_facets_le_ten_of_sparse h4 h8 h20 hcap
  obtain ⟨-, hZ, hT⟩ := hY.natCard_facetKinds_of_sparse h4 h8 h20 hcap
  obtain ⟨M, hMc, hM, hdist⟩ :=
    CentralAt.exists_complementary_tetrahedra hX hfull hc h5 hF h8
  have hMc' : facetSurplus (F : Set E) - 2 ≤ M.card := by
    unfold facetSurplus
    omega
  have hM' : ∀ p ∈ M, p.1.rank = 4 ∧ p.2.rank = 4 ∧ (extremePoints ℝ (p.1 : Set E)).ncard = 4 ∧
      (extremePoints ℝ (p.2 : Set E)).ncard = 4 ∧
      Disjoint (extremePoints ℝ (p.1 : Set E)) (extremePoints ℝ (p.2 : Set E)) ∧
      extremePoints ℝ (p.1 : Set E) ∪ extremePoints ℝ (p.2 : Set E) =
        extremePoints ℝ (F : Set E) := fun p hp ↦ by
    obtain ⟨a, b, -, c, d, e, f⟩ := hM p hp
    exact ⟨a, b, c, d, e, f⟩
  have hfinF : Finite (Face (F : Set E)) := hY.finite_face
  have hfinV := hY.extremePoints_finite
  have hsum := hY.sum_natCard_apices_eq hfinV hfinF
  have hcard : hfinV.toFinset.card = 8 := by
    rw [← h8, Set.ncard_eq_toFinset_card _ hfinV]
  have he3 : 3 ≤ facetSurplus (F : Set E) := by unfold facetSurplus; omega
  have he5 : facetSurplus (F : Set E) ≤ 5 := by unfold facetSurplus; omega
  -- `Zw w`: the number of bipyramidal facets of `F` with apex `w`
  let Zw : E → ℕ := fun w ↦ Nat.card {G : Face (F : Set E) // G.rank = 4 ∧
    (extremePoints ℝ (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank = 2} = 9 ∧
    w ∈ (G : Set E) ∧ Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3}
  have hsum' : ∑ w ∈ hfinV.toFinset, (Zw w : ℤ) = 2 * (5 - facetSurplus (F : Set E)) := by
    rw [← hZ]
    exact hsum
  have hper : ∀ w ∈ hfinV.toFinset,
      (Zw w : ℤ) % 2 = facetSurplus (F : Set E) % 2 ∧ (Zw w : ℤ) ≤ 5 - facetSurplus (F : Set E) :=
    fun w hw ↦ by
    rw [Set.Finite.mem_toFinset] at hw
    have hpar : Even (Nat.card {G : Face (F : Set E) // G.rank = 4 ∧
        (extremePoints ℝ (G : Set E)).ncard = 4 ∧ w ∈ (G : Set E)} + Zw w) :=
      hY.even_natCard_tetrahedra_add_apices h4 hcap hw
    have hTw := PolytopeSet.natCard_tetrahedra_mem_eq hw hT hMc' hM' hdist hfinF
    refine ⟨?_, ?_⟩
    · obtain ⟨k, hk⟩ := hpar
      omega
    · rw [← hZ]
      have : Nat.card {G : Face (F : Set E) // G.rank = 4 ∧
          (extremePoints ℝ (G : Set E)).ncard = 5 ∧ Nat.card {K : Face (G : Set E) // K.rank
            = 2} = 9 ∧
          w ∈ (G : Set E) ∧ Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3} ≤
          Nat.card {G : Face (F : Set E) // G.rank = 4 ∧
          (extremePoints ℝ (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} := by
        rw [PolytopeSet.natCard_subtype_eq_ncard, PolytopeSet.natCard_subtype_eq_ncard]
        exact Set.ncard_le_ncard (fun G hG ↦ ⟨hG.1, hG.2.1, hG.2.2.1⟩) (Set.toFinite _)
      exact_mod_cast this
  -- `e = 4`: every `Zw w` is even and at most `1`, so the sum vanishes, but it is `2`
  -- `e = 3, 5`: every `Zw w` is odd, so the sum is at least `8`, but it is `2 (5 - e) ≤ 4`
  have hcases : facetSurplus (F : Set E) = 3 ∨ facetSurplus (F : Set E) = 4 ∨
      facetSurplus (F : Set E) = 5 := by omega
  rcases hcases with he | he | he
  · have hge : ∀ w ∈ hfinV.toFinset, (1 : ℤ) ≤ Zw w := fun w hw ↦ by
      have := hper w hw
      omega
    have := Finset.card_nsmul_le_sum hfinV.toFinset (fun w ↦ (Zw w : ℤ)) 1 hge
    rw [hcard, hsum'] at this
    simp only [nsmul_eq_mul] at this
    omega
  · have h0 : ∀ w ∈ hfinV.toFinset, (Zw w : ℤ) = 0 := fun w hw ↦ by
      have := hper w hw
      omega
    rw [Finset.sum_eq_zero h0] at hsum'
    omega
  · have hge : ∀ w ∈ hfinV.toFinset, (1 : ℤ) ≤ Zw w := fun w hw ↦ by
      have := hper w hw
      omega
    have := Finset.card_nsmul_le_sum hfinV.toFinset (fun w ↦ (Zw w : ℤ)) 1 hge
    rw [hcard, hsum'] at this
    simp only [nsmul_eq_mul] at this
    omega

end KalaiD5
