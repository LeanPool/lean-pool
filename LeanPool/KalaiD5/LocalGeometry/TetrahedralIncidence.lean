/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.SmallFacets

/-!
# Tetrahedral incidence: three tetrahedra on six pairwise adjacent vertices

`V(S)` is `extremePoints ℝ S`. Let `X` be a `4`-polytope all of whose facets have at most five
vertices (`hcap`), and write `#T` for the number of facets with four vertices (tetrahedra) and `#Z`
for the
number of facets with five vertices and nine edges (bipyramids). If `1 ≤ #T + 2 #Z ≤ 3` (`h13`):
* `natCard_tetrahedra_eq_three_of_le_three`: `#T = 3` and `#Z = 0`. Parity
  (`even_natCard_tetrahedra_add_apices`) excludes a bipyramid, since a bipyramid has exactly two
  apices (`five_vertex_counts`) while a tetrahedron has four vertices, and makes two tetrahedra
  with the same vertex parity equal (`PolytopeSet.eq_of_extremePoints_eq`).
* `ncard_setOf_mem_tetrahedron_eq_six_of_le_three`: the vertices of the three tetrahedra are `6`
  in number, each lying in exactly two of them (incidence count).
* `isEdge_of_mem_tetrahedra_of_le_three`: any two of them span an edge of `X`
  (`isEdge_of_ncard_extremePoints_eq`, lifted from the tetrahedron to `X`).
* `nineteen_le_natCard_edges_of_le_three` and `twenty_two_le_natCard_edges_of_le_three`: with
  seven, resp. eight, vertices, `f₁ ≥ 19`, resp. `f₁ ≥ 22`. They count the ordered neighbour
  pairs through `∑ v, deg v = 2 f₁` and `deg v ≥ 4` (`finrank_le_natCard_edges_mem`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `V S`: the vertices (extreme points) of `S`. -/
local notation "V" => extremePoints ℝ

namespace PolytopeSet

variable {X : Set E}

/-! ### Facets of a four-polytope -/

private theorem mem_extremePoints_face_iff {K : Face X} {w : E} :
    w ∈ V (K : Set E) ↔ w ∈ (K : Set E) ∧ w ∈ V X := by
  have := K.isFaceOf.extremePoints_eq
  change w ∈ extremePoints ℝ K.carrier ↔ _
  rw [this]
  rfl

private theorem finrank_vectorSpan_facet {G : Face X} (hG : G.rank = 4)
    (hne : (G : Set E).Nonempty) : finrank ℝ (vectorSpan ℝ (G : Set E)) = 3 := by
  have := Face.rank_eq_finrank_vectorSpan_add_one G hne
  omega

/-- Two distinct vertices of a tetrahedral facet span an edge of `X`. -/
private theorem isEdge_of_tetrahedron (hX : PolytopeSet X) {G : Face X} (hG : G.rank = 4)
    (hG4 : (V (G : Set E)).ncard = 4) {x y : E} (hx : x ∈ V (G : Set E))
    (hy : y ∈ V (G : Set E)) (hxy : x ≠ y) : IsEdge X x y := by
  have hne : (G : Set E).Nonempty := ⟨x, extremePoints_subset hx⟩
  have hn : (V (G : Set E)).ncard = finrank ℝ (vectorSpan ℝ (G : Set E)) + 1 := by
    rw [hG4, finrank_vectorSpan_facet hG hne]
  have h := (G.isFaceOf.polytopeSet hX).isEdge_of_ncard_extremePoints_eq hn hx hy hxy
  obtain ⟨hxy', hface⟩ := isEdge_iff_isFaceOf_segment.1 h
  exact isEdge_iff_isFaceOf_segment.2 ⟨hxy', hface.trans G.isFaceOf⟩

/-- The two apices of a bipyramidal facet: a three-polytope with five vertices and nine edges
has exactly two vertices of degree `3`. Used to rule out the case of no vertex of degree `4`. -/
theorem ncard_apices {G : Set E} (hG : PolytopeSet G)
    (h3 : finrank ℝ (vectorSpan ℝ G) = 3) (h5 : (V G).ncard = 5)
    (h9 : Nat.card {K : Face G // K.rank = 2} = 9) :
    {w ∈ V G | Nat.card {K : Face G // K.rank = 2 ∧ w ∈ (K : Set E)} = 3}.ncard = 2 := by
  obtain ⟨-, hdegs, hcount⟩ := five_vertex_counts hG h3 h5
  rw [h9] at hcount
  have hsub : {w ∈ V G | Nat.card {K : Face G // K.rank = 2 ∧ w ∈ (K : Set E)} = 4} ⊆ V G :=
    fun w hw ↦ hw.1
  have hfin := hG.extremePoints_finite
  have hdiff : {w ∈ V G | Nat.card {K : Face G // K.rank = 2 ∧ w ∈ (K : Set E)} = 3} =
      V G \ {w ∈ V G | Nat.card {K : Face G // K.rank = 2 ∧ w ∈ (K : Set E)} = 4} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro ⟨hw, h⟩
      exact ⟨hw, fun h' ↦ by omega⟩
    · rintro ⟨hw, h⟩
      rcases hdegs w hw with h' | h'
      · exact ⟨hw, h'⟩
      · exact absurd ⟨hw, h'⟩ h
  rw [hdiff, Set.ncard_sdiff hsub (hfin.subset hsub), h5]
  omega

/-! ### The edge floor from six pairwise adjacent vertices -/

/-- Six pairwise adjacent vertices `Uf` of a four-polytope `X` with `6 + m` vertices force
`30 + m (9 - m) ≤ 2 f₁`: each vertex of `Uf` has `5` neighbours in `Uf`, the other `m` vertices
`w` have `deg w ≥ 4` and at most `m - 1` neighbours outside `Uf`, and the neighbour pairs
between `Uf` and the rest are counted from both sides. -/
private theorem thirty_add_le_two_mul_natCard_edges (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {Uf : Finset E} (hUV : ∀ u ∈ Uf, u ∈ V X)
    (hU6 : Uf.card = 6) (hadj : ∀ x ∈ Uf, ∀ y ∈ Uf, x ≠ y → IsEdge X x y) {m : ℕ}
    (hm : (V X).ncard = 6 + m) :
    (30 : ℤ) + m * (9 - m) ≤ 2 * Nat.card {K : Face X // K.rank = 2} := by
  classical
  set Vf := hX.extremePoints_finite.toFinset with hVf
  have hmemV : ∀ v, v ∈ Vf ↔ v ∈ V X := fun v ↦ Set.Finite.mem_toFinset _
  have hUsub : Uf ⊆ Vf := fun u hu ↦ (hmemV u).2 (hUV u hu)
  set Wf := Vf \ Uf with hWf
  have hWc : Wf.card = m := by
    rw [hWf, Finset.card_sdiff_of_subset hUsub, hU6,
      ← Set.ncard_eq_toFinset_card _ hX.extremePoints_finite, hm]
    omega
  have hne : ∀ {u v : E}, IsEdge X u v → u ≠ v := fun h ↦ (isEdge_iff_isFaceOf_segment.1 h).1
  -- the neighbours of a vertex
  have hdeg : ∀ v ∈ Vf, Nat.card {K : Face X // K.rank = 2 ∧ v ∈ (K : Set E)} =
      (Vf.filter fun y ↦ IsEdge X v y).card := fun v hv ↦ by
    rw [hX.natCard_edges_mem_eq_ncard_isEdge ((hmemV v).1 hv), ← Set.ncard_coe_finset]
    congr 1
    ext y
    simp only [Finset.coe_filter, hVf, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.mem_extremePoints_right, h⟩, fun h ↦ h.2⟩
  have hsplit : ∀ v, (Vf.filter fun y ↦ IsEdge X v y).card =
      (Uf.filter fun y ↦ IsEdge X v y).card + (Wf.filter fun y ↦ IsEdge X v y).card := fun v ↦ by
    have h := Finset.card_filter_add_card_filter_not (s := Vf.filter fun y ↦ IsEdge X v y)
      (fun y ↦ y ∈ Uf)
    rw [← h]
    congr 2
    · ext y
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hUsub h.1, h.2⟩, h.1⟩⟩
    · ext y
      simp only [Finset.mem_filter, hWf, Finset.mem_sdiff]
      tauto
  have hUa : ∀ u ∈ Uf, (Uf.filter fun y ↦ IsEdge X u y).card = 5 := fun u hu ↦ by
    have : (Uf.filter fun y ↦ IsEdge X u y) = Uf.erase u := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h ↦ ⟨(hne h.2).symm, h.1⟩, fun h ↦ ⟨h.2, hadj u hu y h.2 (Ne.symm h.1)⟩⟩
    rw [this, Finset.card_erase_of_mem hu, hU6]
  have hWc' : ∀ w ∈ Wf, (Wf.filter fun y ↦ IsEdge X w y).card + 1 ≤ m := fun w hw ↦ by
    have hsub : (Wf.filter fun y ↦ IsEdge X w y) ⊆ Wf.erase w := fun y hy ↦
      Finset.mem_erase.2 ⟨(hne (Finset.mem_filter.1 hy).2).symm, (Finset.mem_filter.1 hy).1⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hw, hWc] at this
    have : 0 < Wf.card := Finset.card_pos.2 ⟨w, hw⟩
    omega
  have hw4 : ∀ w ∈ Wf, 4 ≤ (Uf.filter fun y ↦ IsEdge X w y).card +
      (Wf.filter fun y ↦ IsEdge X w y).card := fun w hw ↦ by
    have hwV : w ∈ Vf := (Finset.mem_sdiff.1 hw).1
    have := hX.finrank_le_natCard_edges_mem ((hmemV w).1 hwV)
    rw [h4, hdeg w hwV, hsplit w] at this
    exact this
  have hcomm : ∑ u ∈ Uf, (Wf.filter fun y ↦ IsEdge X u y).card =
      ∑ w ∈ Wf, (Uf.filter fun y ↦ IsEdge X w y).card := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Uf) (t := Wf)
      (fun (u w : E) ↦ IsEdge X u w)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
    rw [h]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    congr 1
    exact Finset.filter_congr fun y _ ↦ ⟨IsEdge.symm, IsEdge.symm⟩
  have htotal : 2 * Nat.card {K : Face X // K.rank = 2} =
      ∑ v ∈ Vf, (Vf.filter fun y ↦ IsEdge X v y).card := by
    rw [← hX.sum_natCard_edges_mem]
    exact Finset.sum_congr rfl hdeg
  have hnat : 2 * Nat.card {K : Face X // K.rank = 2} =
      30 + ∑ w ∈ Wf, ((Uf.filter fun y ↦ IsEdge X w y).card +
        (Wf.filter fun y ↦ IsEdge X w y).card + (Uf.filter fun y ↦ IsEdge X w y).card) := by
    rw [htotal, ← Finset.sum_sdiff hUsub, Finset.sum_congr rfl fun v _ ↦ hsplit v,
      Finset.sum_congr (s₁ := Uf) rfl fun v _ ↦ hsplit v]
    rw [← hWf, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_congr rfl hUa, hcomm]
    simp only [Finset.sum_const, hU6, smul_eq_mul, Finset.sum_add_distrib]
    ring
  have hge : ∑ w ∈ Wf, (9 - (m : ℤ)) ≤ ∑ w ∈ Wf, (((Uf.filter fun y ↦ IsEdge X w y).card +
        (Wf.filter fun y ↦ IsEdge X w y).card + (Uf.filter fun y ↦ IsEdge X w y).card : ℕ) : ℤ) :=
    Finset.sum_le_sum fun w hw ↦ by
      have h1 := hw4 w hw
      have h2 := hWc' w hw
      push_cast
      omega
  rw [Finset.sum_const, hWc] at hge
  have := congrArg (fun n : ℕ ↦ (n : ℤ)) hnat
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_sum] at this
  simp only [nsmul_eq_mul] at hge
  push_cast at hge
  linarith

/-! ### Parity facts -/

section Parity

variable (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
  (hcap : ∀ G : Face X, G.rank = 4 → (V (G : Set E)).ncard ≤ 5)

variable (h13 : 1 ≤ Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4} +
        2 * Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} ∧
      Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4} +
        2 * Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} ≤ 3)

include hX h4 hcap h13

/-- No bipyramid: `#Z = 0`. -/
private theorem natCard_bipyramids_eq_zero :
    Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} = 0 := by
  classical
  have := hX.finite_face
  by_contra hZ
  have hZ1 : Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} = 1 := by omega
  have hT1 : Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4} ≤ 1 := by omega
  obtain ⟨⟨G0, hG0, hG05, hG09⟩, huniq⟩ := Nat.card_eq_one_iff_exists.1 hZ1
  have hne0 : (G0 : Set E).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega : (V (G0 : Set E)).ncard ≠ 0) |>.mono
      extremePoints_subset
  have hP0 := G0.isFaceOf.polytopeSet hX
  have h30 := finrank_vectorSpan_facet hG0 hne0
  set A := {w ∈ V (G0 : Set E) |
    Nat.card {K : Face (G0 : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3} with hAdef
  have hA : A.ncard = 2 := ncard_apices hP0 h30 hG05 hG09
  have hAV : ∀ w ∈ A, w ∈ V X := fun w hw ↦ (mem_extremePoints_face_iff.1 hw.1).2
  -- the apex count at a vertex is `1` on `A` and `0` elsewhere
  have hZeq : ∀ G : Face X, G.rank = 4 → (V (G : Set E)).ncard = 5 →
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9 → G = G0 := fun G hG hG5 hG9 ↦
    congrArg Subtype.val (huniq ⟨G, hG, hG5, hG9⟩)
  have hZmem : ∀ w ∈ V X, Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9 ∧ w ∈ (G : Set E) ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3} ≠ 0 → w ∈ A := by
    intro w hwX hw
    obtain ⟨⟨G, hG, hG5, hG9, hwG, hdeg⟩⟩ := (Nat.card_ne_zero.1 hw).1
    obtain rfl := hZeq G hG hG5 hG9
    exact ⟨mem_extremePoints_face_iff.2 ⟨hwG, hwX⟩, hdeg⟩
  have hZone : ∀ w ∈ A, Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9 ∧ w ∈ (G : Set E) ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3} = 1 := by
    intro w hw
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩, ⟨⟨G0, hG0, hG05, hG09, extremePoints_subset hw.1, hw.2⟩⟩⟩
    exact (hZeq a.val a.property.1 a.property.2.1 a.property.2.2.1).trans
        (hZeq b.val b.property.1 b.property.2.1 b.property.2.2.1).symm
  have hTle : ∀ w, Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4 ∧
      w ∈ (G : Set E)} ≤ Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4} :=
    fun w ↦ Nat.card_le_card_of_injective (fun G ↦ ⟨G.val, G.property.1, G.property.2.1⟩)
      fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
  have hAfin : A.Finite := hP0.extremePoints_finite.subset fun w hw ↦ hw.1
  rcases Nat.lt_or_ge (Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4}) 1 with
    hT0 | hT1'
  · -- no tetrahedron: an apex has odd incidence
    obtain ⟨a, ha⟩ := (Set.ncard_pos hAfin).1 (by omega)
    have := hX.even_natCard_tetrahedra_add_apices h4 hcap (hAV a ha)
    have h0 := hTle a
    rw [hZone a ha, Nat.even_iff] at this
    omega
  · -- one tetrahedron: its vertices are apices, but it has four of them
    have hT1e : Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4} = 1 := by omega
    obtain ⟨⟨T0, hT0r, hT04⟩, hTu⟩ := Nat.card_eq_one_iff_exists.1 hT1e
    have huniq' : ∀ G : Face X, G.rank = 4 → (V (G : Set E)).ncard = 4 → G = T0 :=
      fun G h1 h2 ↦ congrArg Subtype.val (hTu ⟨G, h1, h2⟩)
    have hsub : V (T0 : Set E) ⊆ A := by
      intro w hw
      obtain ⟨hwT, hwX⟩ := mem_extremePoints_face_iff.1 hw
      have hone : Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4 ∧
          w ∈ (G : Set E)} = 1 := by
        rw [Nat.card_eq_one_iff_unique]
        refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩, ⟨⟨T0, hT0r, hT04, hwT⟩⟩⟩
        exact (huniq' a.val a.property.1 a.property.2.1).trans
            (huniq' b.val b.property.1 b.property.2.1).symm
      have := hX.even_natCard_tetrahedra_add_apices h4 hcap hwX
      rw [hone, Nat.even_iff] at this
      exact hZmem w hwX (by omega)
    have := Set.ncard_le_ncard hsub hAfin
    omega

open scoped Classical in
/-- The tetrahedral facets as a finset, with every vertex lying in an even number of them. -/
private theorem exists_tetrahedra_finset :
    ∃ 𝒯 : Finset (Face X), (∀ G, G ∈ 𝒯 ↔ G.rank = 4 ∧ (V (G : Set E)).ncard = 4) ∧
      𝒯.card = Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4} ∧
      ∀ w, Even (𝒯.filter fun G : Face X ↦ w ∈ V (G : Set E)).card := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  have hZ0 := natCard_bipyramids_eq_zero hX h4 hcap h13
  refine ⟨Finset.univ.filter fun G : Face X ↦ G.rank = 4 ∧ (V (G : Set E)).ncard = 4,
    fun G ↦ by simp, ?_, fun w ↦ ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · by_cases hw : w ∈ V X
    · have hev := hX.even_natCard_tetrahedra_add_apices h4 hcap hw
      have hZle : Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 9 ∧ w ∈ (G : Set E) ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} = 3} = 0 := by
        refine Nat.eq_zero_of_le_zero (hZ0 ▸ ?_)
        exact Nat.card_le_card_of_injective (fun G ↦ ⟨G.val, G.property.1, G.property.2.1,
            G.property.2.2.1⟩)
          fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
      rw [hZle, add_zero] at hev
      convert hev using 1
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine congrArg Finset.card (Finset.ext fun G ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_extremePoints_face_iff]
      tauto
    · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun G _ hG ↦
        hw (mem_extremePoints_face_iff.1 hG).2)]
      exact ⟨0, rfl⟩

open scoped Classical in
/-- **Three tetrahedra**: the tetrahedral facets form a
finset `𝒯` of three facets, and every vertex lies in an even number of them. One tetrahedron has
a vertex of odd incidence, and with two tetrahedra evenness forces equal vertex sets. -/
private theorem exists_three_tetrahedra :
    ∃ 𝒯 : Finset (Face X), (∀ G, G ∈ 𝒯 ↔ G.rank = 4 ∧ (V (G : Set E)).ncard = 4) ∧
      𝒯.card = 3 ∧ ∀ w, Even (𝒯.filter fun G : Face X ↦ w ∈ V (G : Set E)).card := by
  obtain ⟨𝒯, hmem, hcard, hev⟩ := exists_tetrahedra_finset hX h4 hcap h13
  have hZ0 := natCard_bipyramids_eq_zero hX h4 hcap h13
  have h1 : 1 ≤ 𝒯.card := by omega
  have h3 : 𝒯.card ≤ 3 := by omega
  have hne : ∀ G ∈ 𝒯, ∃ w, w ∈ V (G : Set E) := fun G hG ↦
    (Set.nonempty_of_ncard_ne_zero (by rw [((hmem G).1 hG).2]; omega))
  refine ⟨𝒯, hmem, ?_, hev⟩
  by_contra hne3
  have hle : ∀ w, (𝒯.filter fun G : Face X ↦ w ∈ V (G : Set E)).card ≤ 𝒯.card :=
    fun w ↦ Finset.card_filter_le _ _
  rcases (by omega : 𝒯.card = 1 ∨ 𝒯.card = 2) with h | h
  · obtain ⟨T0, rfl⟩ := Finset.card_eq_one.1 h
    obtain ⟨w, hw⟩ := hne T0 (Finset.mem_singleton_self _)
    have hpos : 0 < (Finset.filter (fun G : Face X ↦ w ∈ V (G : Set E)) {T0}).card :=
      Finset.card_pos.2 ⟨T0, Finset.mem_filter.2 ⟨Finset.mem_singleton_self _, hw⟩⟩
    have := hle w
    have := Nat.even_iff.1 (hev w)
    omega
  · obtain ⟨T1, T2, hT12, rfl⟩ := Finset.card_eq_two.1 h
    have key : ∀ w, w ∈ V (T1 : Set E) → w ∈ V (T2 : Set E) := fun w hw ↦ by
      have hpos : 0 < (Finset.filter (fun G : Face X ↦ w ∈ V (G : Set E)) {T1, T2}).card :=
        Finset.card_pos.2 ⟨T1, Finset.mem_filter.2 ⟨by simp, hw⟩⟩
      have := hle w
      have := Nat.even_iff.1 (hev w)
      have heq : Finset.filter (fun G : Face X ↦ w ∈ V (G : Set E)) {T1, T2} = {T1, T2} :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hT2 : T2 ∈ Finset.filter (fun G : Face X ↦ w ∈ V (G : Set E)) {T1, T2} := by
        rw [heq]; simp
      exact (Finset.mem_filter.1 hT2).2
    have key' : ∀ w, w ∈ V (T2 : Set E) → w ∈ V (T1 : Set E) := fun w hw ↦ by
      have hpos : 0 < (Finset.filter (fun G : Face X ↦ w ∈ V (G : Set E)) {T1, T2}).card :=
        Finset.card_pos.2 ⟨T2, Finset.mem_filter.2 ⟨by simp, hw⟩⟩
      have := hle w
      have := Nat.even_iff.1 (hev w)
      have heq : Finset.filter (fun G : Face X ↦ w ∈ V (G : Set E)) {T1, T2} = {T1, T2} :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hT1 : T1 ∈ Finset.filter (fun G : Face X ↦ w ∈ V (G : Set E)) {T1, T2} := by
        rw [heq]; simp
      exact (Finset.mem_filter.1 hT1).2
    exact hT12 (SetLike.coe_injective ((T1.isFaceOf.polytopeSet hX).eq_of_extremePoints_eq
      (T2.isFaceOf.polytopeSet hX) (Set.Subset.antisymm key key')))

/-- **(b), first clause**: if `1 ≤ #T + 2 #Z ≤ 3`, then `#T = 3` and
`#Z = 0`. -/
theorem natCard_tetrahedra_eq_three_of_le_three :
    Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 4} = 3 ∧
      Nat.card {G : Face X // G.rank = 4 ∧ (V (G : Set E)).ncard = 5 ∧
        Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} = 0 := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  obtain ⟨𝒯, hmem, hcard, -⟩ := exists_three_tetrahedra hX h4 hcap h13
  refine ⟨?_, natCard_bipyramids_eq_zero hX h4 hcap h13⟩
  rw [← hcard]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine congrArg Finset.card (Finset.ext fun G ↦ ?_)
  simp [hmem]

omit hX h4 hcap h13 in
open scoped Classical in
/-- Every vertex of a tetrahedron lies in exactly two of the three tetrahedra. -/
private theorem card_incidence_eq_two {𝒯 : Finset (Face X)} (h3 : 𝒯.card = 3)
    (hev : ∀ w, Even (𝒯.filter fun G : Face X ↦ w ∈ V (G : Set E)).card) {w : E}
    (hw : (𝒯.filter fun G : Face X ↦ w ∈ V (G : Set E)).Nonempty) :
    (𝒯.filter fun G : Face X ↦ w ∈ V (G : Set E)).card = 2 := by
  have h1 := Finset.card_pos.2 hw
  have h2 : (𝒯.filter fun G : Face X ↦ w ∈ V (G : Set E)).card ≤ 3 :=
    h3 ▸ Finset.card_filter_le _ _
  have := Nat.even_iff.1 (hev w)
  omega

/-- **(b), second clause**: the three tetrahedra have exactly `6`
vertices altogether (each is in two of them: `12 = 2 · 6`). -/
theorem ncard_setOf_mem_tetrahedron_eq_six_of_le_three :
    {x | ∃ G : Face X, G.rank = 4 ∧ (V (G : Set E)).ncard = 4 ∧ x ∈ V (G : Set E)}.ncard = 6 := by
  classical
  obtain ⟨𝒯, hmem, h3, hev⟩ := exists_three_tetrahedra hX h4 hcap h13
  set Vf := hX.extremePoints_finite.toFinset with hVf
  set Uf := Vf.filter fun x ↦ (𝒯.filter fun G : Face X ↦ x ∈ V (G : Set E)).Nonempty with hUf
  have hU : {x | ∃ G : Face X, G.rank = 4 ∧ (V (G : Set E)).ncard = 4 ∧ x ∈ V (G : Set E)} =
      (Uf : Set E) := by
    ext x
    simp only [Set.mem_ofPred_eq, hUf, hVf, Finset.coe_filter, Set.Finite.mem_toFinset,
      Finset.filter_nonempty_iff]
    constructor
    · rintro ⟨G, hG, hG4, hx⟩
      exact ⟨(mem_extremePoints_face_iff.1 hx).2, G, (hmem G).2 ⟨hG, hG4⟩, hx⟩
    · rintro ⟨-, G, hG, hx⟩
      exact ⟨G, ((hmem G).1 hG).1, ((hmem G).1 hG).2, hx⟩
  have hsum : ∑ x ∈ Vf, (𝒯.filter fun G : Face X ↦ x ∈ V (G : Set E)).card = 12 := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Vf) (t := 𝒯)
      (fun (x : E) (G : Face X) ↦ x ∈ V (G : Set E))
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
    rw [h]
    have hG : ∀ G ∈ 𝒯, (Vf.filter fun x ↦ x ∈ V (G : Set E)).card = 4 := fun G hG ↦ by
      rw [← ((hmem G).1 hG).2, ← Set.ncard_coe_finset]
      congr 1
      ext x
      simp only [hVf, Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(mem_extremePoints_face_iff.1 h).2, h⟩⟩
    rw [Finset.sum_congr rfl hG, Finset.sum_const, h3, smul_eq_mul]
  have hsum' : ∑ x ∈ Uf, (𝒯.filter fun G : Face X ↦ x ∈ V (G : Set E)).card = 12 := by
    rw [← hsum]
    exact Finset.sum_filter_of_ne fun x _ hx ↦ Finset.card_pos.1 (Nat.pos_of_ne_zero hx)
  have h2 : ∀ x ∈ Uf, (𝒯.filter fun G : Face X ↦ x ∈ V (G : Set E)).card = 2 := fun x hx ↦
    card_incidence_eq_two h3 hev (Finset.mem_filter.1 hx).2
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul] at hsum'
  rw [hU, Set.ncard_coe_finset]
  omega

/-- **(b), third clause**: any two distinct vertices of the three
tetrahedra span an edge of `X`. The hypotheses `hx` and `hy` say that `x` and `y` lie in the set
of `ncard_setOf_mem_tetrahedron_eq_six_of_le_three`. -/
theorem isEdge_of_mem_tetrahedra_of_le_three {x y : E}
    (hx : ∃ G : Face X, G.rank = 4 ∧ (V (G : Set E)).ncard = 4 ∧ x ∈ V (G : Set E))
    (hy : ∃ G : Face X, G.rank = 4 ∧ (V (G : Set E)).ncard = 4 ∧ y ∈ V (G : Set E))
    (hxy : x ≠ y) : IsEdge X x y := by
  classical
  obtain ⟨𝒯, hmem, h3, hev⟩ := exists_three_tetrahedra hX h4 hcap h13
  obtain ⟨Gx, hGx, hGx4, hxG⟩ := hx
  obtain ⟨Gy, hGy, hGy4, hyG⟩ := hy
  have hIx := card_incidence_eq_two h3 hev
    (w := x) ⟨Gx, Finset.mem_filter.2 ⟨(hmem Gx).2 ⟨hGx, hGx4⟩, hxG⟩⟩
  have hIy := card_incidence_eq_two h3 hev
    (w := y) ⟨Gy, Finset.mem_filter.2 ⟨(hmem Gy).2 ⟨hGy, hGy4⟩, hyG⟩⟩
  have hunion := Finset.card_union_add_card_inter (𝒯.filter fun G : Face X ↦ x ∈ V (G : Set E))
    (𝒯.filter fun G : Face X ↦ y ∈ V (G : Set E))
  have hle : ((𝒯.filter fun G : Face X ↦ x ∈ V (G : Set E)) ∪
      (𝒯.filter fun G : Face X ↦ y ∈ V (G : Set E))).card ≤ 3 :=
    h3 ▸ Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  obtain ⟨G, hG⟩ := Finset.card_pos.1 (by omega :
    0 < ((𝒯.filter fun G : Face X ↦ x ∈ V (G : Set E)) ∩
      (𝒯.filter fun G : Face X ↦ y ∈ V (G : Set E))).card)
  obtain ⟨hGx', hGy'⟩ := Finset.mem_inter.1 hG
  obtain ⟨hG𝒯, hxG'⟩ := Finset.mem_filter.1 hGx'
  obtain ⟨-, hyG'⟩ := Finset.mem_filter.1 hGy'
  obtain ⟨hr, h4'⟩ := (hmem G).1 hG𝒯
  exact isEdge_of_tetrahedron hX hr h4' hxG' hyG' hxy

/-- The edge floor in terms of the number `6 + m` of vertices. -/
private theorem edge_floor {m : ℕ} (hm : (V X).ncard = 6 + m) :
    (30 : ℤ) + m * (9 - m) ≤ 2 * Nat.card {K : Face X // K.rank = 2} := by
  have h6 := ncard_setOf_mem_tetrahedron_eq_six_of_le_three hX h4 hcap h13
  have hfin := Set.finite_of_ncard_ne_zero (by omega : {x | ∃ G : Face X, G.rank = 4 ∧
    (V (G : Set E)).ncard = 4 ∧ x ∈ V (G : Set E)}.ncard ≠ 0)
  refine thirty_add_le_two_mul_natCard_edges hX h4 (Uf := hfin.toFinset) ?_ ?_ ?_ hm
  · intro u hu
    obtain ⟨G, -, -, hx⟩ := (Set.Finite.mem_toFinset hfin).1 hu
    exact (mem_extremePoints_face_iff.1 hx).2
  · rw [← Set.ncard_eq_toFinset_card _ hfin, h6]
  · intro x hx y hy hxy
    exact isEdge_of_mem_tetrahedra_of_le_three hX h4 hcap h13
      ((Set.Finite.mem_toFinset hfin).1 hx) ((Set.Finite.mem_toFinset hfin).1 hy) hxy

/-- **(c), seven vertices**: if `1 ≤ #T + 2 #Z ≤ 3` and `f₀ = 7`, then
`f₁ ≥ 19`. The `15` edges inside the six vertices of the tetrahedra, plus the `≥ 4` edges at the
seventh vertex. -/
theorem nineteen_le_natCard_edges_of_le_three (h7 : (V X).ncard = 7) :
    19 ≤ Nat.card {K : Face X // K.rank = 2} := by
  have := edge_floor hX h4 hcap h13 (m := 1) (by omega)
  push_cast at this
  omega

/-- **(c), eight vertices**: if `1 ≤ #T + 2 #Z ≤ 3` and `f₀ = 8`, then
`f₁ ≥ 22`. The `15` edges inside the six vertices of the tetrahedra, plus at least `4 + 4 - 1`
further edges at the two other vertices. -/
theorem twenty_two_le_natCard_edges_of_le_three (h8 : (V X).ncard = 8) :
    22 ≤ Nat.card {K : Face X // K.rank = 2} := by
  have := edge_floor hX h4 hcap h13 (m := 2) (by omega)
  push_cast at this
  omega

end Parity

end PolytopeSet

end KalaiD5
