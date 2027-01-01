/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.IncidenceLabels
public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.Counting.LocalSignature
public import LeanPool.KalaiD5.Geometry.Pyramid

/-!
# Vertex capacity of a four-polytope

For a four-polytope `X` and a vertex `w`, with `β_w = facetExcess X w`, `u = charge X`,
`e = facetSurplus X`, `v = vertexSurplus X`, `z = flagDefect X` and `g = toricG2 X`:
* (a) `PolytopeSet.facetExcess_le_charge`: `β_w ≤ u`. By the corner identity
  `2 β_w - α_w = ∑_{K ∋ w} δ_K`, with `δ_K ≤ α_{w'}` at the other endpoint `w'` of `K`; distinct
  edges at `w` have distinct other endpoints, and `∑_x α_x = 2 u`.
* (b) `PolytopeSet.facetExcess_le_facetSurplus` and `PolytopeSet.facetExcess_eq_facetSurplus_iff`:
  `β_w ≤ e`, with equality iff `X` is a pyramid with apex `w`.
* (c) `IsPyramid.charge_eq_facetSurplus`, `IsPyramid.flagDefect_eq`, `IsPyramid.toricG2_eq_zero`:
  the pyramid signature `u = e`, `z = 2 e - v`, `g = 0`, counted through the face lattice of the
  pyramid (`IsPyramid.exists_orderIso`), Euler's relation for the base and the double count of
  the edges of a three-polytope in its `2`-faces.
* (d) `PolytopeSet.facetExcess_le_facetSurplus_sub_one`: if `g > 0` then `β_w ≤ e - 1`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

variable {w : E}

/-! ### (a) The charge bound -/

/-- The segment face of the edge `[w, w']` of `X`, as a face of rank `2` through `w`. -/
private noncomputable def edgeFace (X : Set E) (w : E) (w' : {w' // IsEdge X w w'}) :
    {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} :=
  ⟨⟨segment ℝ w w'.val, (isEdge_iff_isFaceOf_segment.1 w'.property).2⟩,
    (Face.rank_eq_two_iff_of_coe_eq_segment _ rfl).2 (isEdge_iff_isFaceOf_segment.1 w'.property).1,
    left_mem_segment ℝ w w'.val⟩

private theorem edgeFace_injective (X : Set E) (w : E) : Function.Injective (edgeFace X w) := by
  intro w1 w2 h
  have hseg : segment ℝ w w1.val = segment ℝ w w2.val :=
    congrArg (fun K : {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} ↦ (K.val : Set E)) h
  have hmem : w1.val ∈ extremePoints ℝ (segment ℝ w w2.val) := by
    rw [← hseg, extremePoints_segment]
    exact mem_insert_of_mem _ rfl
  rw [extremePoints_segment, mem_insert_iff, mem_singleton_iff] at hmem
  exact Subtype.ext (hmem.resolve_left (isEdge_iff_isFaceOf_segment.1 w1.property).1.symm)

/-- The edges of `X` through a vertex `w` are in bijection with the neighbours of `w`. -/
private theorem edgeFace_bijective (hX : PolytopeSet X) (hw : w ∈ extremePoints ℝ X) :
    Function.Bijective (edgeFace X w) := by
  have := hX.finite_face
  refine (edgeFace_injective X w).bijective_of_nat_card_le ?_
  rw [hX.natCard_edges_mem_eq_ncard_isEdge hw, ← Nat.card_coe_set_eq]
  rfl

/-- **(a)**: `β_w ≤ u`. -/
theorem facetExcess_le_charge (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hw : w ∈ extremePoints ℝ X) : facetExcess X w ≤ charge X := by
  classical
  set N : Set E := {w' | IsEdge X w w'} with hN
  have hNV : N ⊆ extremePoints ℝ X \ {w} := fun x hx ↦
    ⟨hx.mem_extremePoints_right, fun h ↦ (isEdge_iff_isFaceOf_segment.1 hx).1 h.symm⟩
  have hNfin : N.Finite := hX.extremePoints_finite.subset (hNV.trans sdiff_subset)
  -- the corner identity, summed over the neighbours of `w`
  have hcorner := hX.two_mul_facetExcess_sub_degreeExcess h4 hw
  have hstep : ∑ᶠ K : {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)}, edgeDefect X (K.val : Set E) ≤
      ∑ᶠ x ∈ N, degreeExcess X x := by
    have : Finite {w' // IsEdge X w w'} := hNfin.to_subtype
    rw [← finsum_comp_equiv (Equiv.ofBijective _ (edgeFace_bijective hX hw)),
      ← finsum_set_coe_eq_finsum_mem]
    refine finsum_le_finsum (Set.toFinite _) (Set.toFinite _) fun x ↦ ?_
    have hx : IsEdge X x.val w := x.property.symm
    have := hX.edgeDefect_le_degreeExcess h4 x.property.mem_extremePoints_right hx
    rw [segment_symm] at this
    exact this
  have hsub : ∑ᶠ x ∈ N, degreeExcess X x ≤ 2 * charge X - degreeExcess X w := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hNfin, ← hX.sum_degreeExcess h4,
      ← Finset.sum_erase_add _ _ ((hX.extremePoints_finite.mem_toFinset).2 hw)]
    have hsub : hNfin.toFinset ⊆ hX.extremePoints_finite.toFinset.erase w := fun x hx ↦ by
      have := hNV (hNfin.mem_toFinset.1 hx)
      exact Finset.mem_erase.2 ⟨this.2, hX.extremePoints_finite.mem_toFinset.2 this.1⟩
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := degreeExcess X) hsub fun x hx _ ↦
      hX.degreeExcess_nonneg h4 (hX.extremePoints_finite.mem_toFinset.1
        (Finset.mem_of_mem_erase hx))
    linarith
  linarith

/-! ### (b) The facet bound -/

/-- **(b)**: `β_w ≤ e`. -/
theorem facetExcess_le_facetSurplus (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hw : w ∈ extremePoints ℝ X) : facetExcess X w ≤ facetSurplus X := by
  have := hX.natCard_facets_mem_add_one_le hw
  rw [h4] at this
  rw [facetExcess, facetSurplus]
  omega

/-- **(b)**: `β_w = e` iff `X` is a pyramid with apex `w`. -/
theorem facetExcess_eq_facetSurplus_iff (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hw : w ∈ extremePoints ℝ X) :
    facetExcess X w = facetSurplus X ↔ ∃ R : Set E, IsPyramid X R w := by
  rw [← hX.natCard_facets_mem_add_one_eq_iff hw, h4, facetExcess, facetSurplus]
  omega

end PolytopeSet

/-! ### (c) The signature of a pyramid -/

namespace IsPyramid

variable {R : Set E} {a : E}

/-- A cardinality as an indicator sum. -/
private theorem natCard_eq_sum_ite {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Nat.card {x // p x} : ℤ) = ∑ x, if p x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  rfl

/-- A finite sum over a subtype as a sum with an indicator. -/
private theorem finsum_subtype_eq_sum_ite {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (f : α → ℤ) :
    ∑ᶠ a : Subtype p, f a = ∑ a, if p a then f a else 0 := by
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter,
    Finset.subtype_univ]

/-- Sums over the faces of a pyramid as sums over the faces of the base: the face `G` of `X`
corresponds to `(K, b)` with `K = G ∩ R` and `b = [a ∈ G]`, of rank `rk K + b` and with `f_0(K) + b`
extreme points (`IsPyramid.exists_orderIso`, `IsPyramid.extremePoints_eq`). -/
private theorem sum_face_eq (h : IsPyramid X R a) [Fintype (Face X)] [Fintype (Face R)]
    (φ : ℕ → ℕ → ℤ) :
    ∑ G : Face X, φ G.rank (extremePoints ℝ (G : Set E)).ncard =
      ∑ K : Face R, (φ K.rank (extremePoints ℝ (K : Set E)).ncard +
        φ (K.rank + 1) ((extremePoints ℝ (K : Set E)).ncard + 1)) := by
  classical
  obtain ⟨e, he⟩ := h.exists_orderIso
  have haR : a ∉ R := fun haR ↦ h.notMem_affineSpan (subset_affineSpan ℝ R haR)
  -- the number of extreme points of a face, through the isomorphism
  have hext : ∀ G : Face X, (extremePoints ℝ (G : Set E)).ncard =
      (extremePoints ℝ ((e G).1 : Set E)).ncard + (if (e G).2 then 1 else 0) := by
    intro G
    obtain ⟨h1, h2, -⟩ := he G
    have hGX : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
      G.isFaceOf.extremePoints_eq
    have hKR : extremePoints ℝ ((e G).1 : Set E) = ((e G).1 : Set E) ∩ extremePoints ℝ R :=
      (e G).1.isFaceOf.extremePoints_eq
    have hS : extremePoints ℝ ((e G).1 : Set E) = (G : Set E) ∩ extremePoints ℝ R := by
      rw [hKR, h1]
      ext x
      simp only [mem_inter_iff]
      exact ⟨fun hx ↦ ⟨hx.1.1, hx.2⟩, fun hx ↦ ⟨⟨hx.1, extremePoints_subset hx.2⟩, hx.2⟩⟩
    have hfin : ((G : Set E) ∩ extremePoints ℝ R).Finite :=
      h.polytopeSet.extremePoints_finite.subset inter_subset_right
    rw [hS, hGX, h.extremePoints_eq]
    by_cases ha : a ∈ (G : Set E)
    · have hb : (e G).2 = true := h2.2 ha
      rw [hb, inter_insert_of_mem ha, Set.ncard_insert_of_notMem _ hfin]
      · simp
      · exact fun hx ↦ haR (extremePoints_subset hx.2)
    · have hb : (e G).2 = false := by
        by_contra hb
        exact ha (h2.1 (by simpa using hb))
      rw [hb, inter_insert_of_notMem ha]
      simp
  have hrk : ∀ G : Face X, G.rank = (e G).1.rank + (if (e G).2 then 1 else 0) :=
    fun G ↦ (he G).2.2
  set F : Face R × Bool → ℤ := fun p ↦ φ (p.1.rank + (if p.2 then 1 else 0))
        ((extremePoints ℝ (p.1 : Set E)).ncard + (if p.2 then 1 else 0)) with hF
  calc ∑ G : Face X, φ G.rank (extremePoints ℝ (G : Set E)).ncard
      = ∑ G : Face X, F (e G) := Finset.sum_congr rfl fun G _ ↦ by
        simp only [hF]; rw [← hrk, ← hext]
    _ = ∑ p, F p := Equiv.sum_comp e.toEquiv F
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [Fintype.sum_bool]
      simp [hF, add_comm]

/-- The base of a pyramid of dimension `4` is a nonempty set of dimension `3`. -/
private theorem nonempty_finrank_base (h : IsPyramid X R a)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) : R.Nonempty ∧ finrank ℝ (vectorSpan ℝ R) = 3 := by
  have hne : R.Nonempty := by
    rcases R.eq_empty_or_nonempty with rfl | hne
    · rw [h.eq_convexHull] at h4
      rw [insert_empty_eq, convexHull_singleton, vectorSpan_singleton, finrank_bot] at h4
      omega
    · exact hne
  exact ⟨hne, by have := h.finrank_vectorSpan hne; omega⟩

/-- The faces of rank `k + 1` of a pyramid: those of the base, and the cones over those of rank
`k`. -/
private theorem natCard_rank_add_one (h : IsPyramid X R a) (k : ℕ) :
    (Nat.card {G : Face X // G.rank = k + 1} : ℤ) =
      Nat.card {K : Face R // K.rank = k + 1} + Nat.card {K : Face R // K.rank = k} := by
  classical
  have := h.polytopeSet.finite_face
  have := Fintype.ofFinite (Face R)
  have := h.polytopeSet_self.finite_face
  have := Fintype.ofFinite (Face X)
  rw [natCard_eq_sum_ite, natCard_eq_sum_ite, natCard_eq_sum_ite, ← Finset.sum_add_distrib]
  have hsum := h.sum_face_eq (fun r _ ↦ if r = k + 1 then (1 : ℤ) else 0)
  rw [hsum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  simp

/-- The face numbers of a four-dimensional pyramid, in terms of the numbers `n_i` of faces of rank
`i + 1` of its base `R`, a three-polytope with `n_0 - n_1 + n_2 = 2`: `f_0 = n_0 + 1`,
`f_1 = n_1 + n_0`, `f_3 = n_2 + 1` and `f_{03} = n_0 + 2 n_1 + n_2`. -/
private theorem exists_counts (h : IsPyramid X R a) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ∃ n₀ n₁ n₂ : ℤ, n₀ - n₁ + n₂ = 2 ∧ ((extremePoints ℝ X).ncard : ℤ) = n₀ + 1 ∧
      (Nat.card {G : Face X // G.rank = 2} : ℤ) = n₁ + n₀ ∧
      (Nat.card {G : Face X // G.rank = 4} : ℤ) = n₂ + 1 ∧
      (Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} : ℤ) =
        n₀ + 2 * n₁ + n₂ := by
  classical
  obtain ⟨hne, h3⟩ := h.nonempty_finrank_base h4
  have hR := h.polytopeSet
  have hXp := h.polytopeSet_self
  have haR : a ∉ R := fun haR ↦ h.notMem_affineSpan (subset_affineSpan ℝ R haR)
  have hfR := hR.finite_face
  have hfX := hXp.finite_face
  have := Fintype.ofFinite (Face R)
  have := Fintype.ofFinite (Face X)
  have hR4 : Nat.card {K : Face R // K.rank = 3 + 1} = 1 := hR.natCard_rank_eq_finrank_add_one
    hne h3
  have hcard4 : (Nat.card {K : Face R // K.rank = 4} : ℤ) = 1 := by exact_mod_cast hR4
  refine ⟨Nat.card {K : Face R // K.rank = 1}, Nat.card {K : Face R // K.rank = 2},
    Nat.card {K : Face R // K.rank = 3}, hR.euler_three h3, ?_, ?_, ?_, ?_⟩
  · rw [h.extremePoints_eq, Set.ncard_insert_of_notMem
      (fun hx ↦ haR (extremePoints_subset hx)) hR.extremePoints_finite,
      ← hR.natCard_rank_eq_one]
    push_cast
    ring
  · exact h.natCard_rank_add_one 1
  · have := h.natCard_rank_add_one 3
    rw [show (3 : ℕ) + 1 = 4 from rfl] at this
    rw [this, hcard4]
    ring
  · -- the flags `(vertex, facet)`, grouped by the facet
    have hfl := hXp.natCard_flag_pair_eq_finsum 0 3
    have hfl' : (Nat.card {p : Face X × Face X //
        p.1.rank = 1 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} : ℤ) =
        ∑ᶠ G : {G : Face X // G.rank = 4}, ((extremePoints ℝ (G.val : Set E)).ncard : ℤ) := by
      have := congrArg (Nat.cast : ℕ → ℤ) hfl
      rw [Nat.cast_finsum] at this
      refine this.trans (finsum_congr fun G ↦ ?_)
      exact_mod_cast (G.val.isFaceOf.polytopeSet hXp).natCard_rank_eq_one
    rw [hfl', finsum_subtype_eq_sum_ite (fun G : Face X ↦ G.rank = 4)
      (fun G ↦ ((extremePoints ℝ (G : Set E)).ncard : ℤ))]
    have hsum := h.sum_face_eq
      (fun r n ↦ if r = 4 then (n : ℤ) else 0)
    rw [hsum, Finset.sum_add_distrib]
    -- the faces of rank `4` of `R`: only `R`
    set top : Face R := ⟨R, IsFaceOf.self hR.convex⟩ with htop
    have htoprk : top.rank = 4 := by
      rw [Face.rank_eq_finrank_vectorSpan_add_one top hne]
      have : finrank ℝ (vectorSpan ℝ (top : Set E)) = 3 := h3
      omega
    have hu : ∀ K : Face R, K.rank = 4 → K = top := fun K hK ↦
      congrArg Subtype.val ((Nat.card_eq_one_iff_unique.1 hR4).1.elim ⟨K, hK⟩ ⟨top, htoprk⟩)
    have hA : (∑ K : Face R, if K.rank = 4 then ((extremePoints ℝ (K : Set E)).ncard : ℤ)
        else 0) = Nat.card {K : Face R // K.rank = 1} := by
      rw [Finset.sum_eq_single top]
      · simp only [htoprk, ↓reduceIte]
        exact_mod_cast hR.natCard_rank_eq_one.symm
      · intro K _ hK
        rw [ite_eq_right_iff]
        exact fun h4' ↦ absurd (hu K h4') hK
      · exact fun hn ↦ absurd (Finset.mem_univ _) hn
    -- the faces of rank `3` of `R`: the polygons
    have hpoly := hR.finsum_ncard_extremePoints_twoFaces h3
    have hB : (∑ K : Face R, if K.rank + 1 = 4 then (((extremePoints ℝ (K : Set E)).ncard + 1 :
        ℕ) : ℤ) else 0) = 2 * Nat.card {K : Face R // K.rank = 2} +
          Nat.card {K : Face R // K.rank = 3} := by
      have hc : ∀ K : Face R, (K.rank + 1 = 4) ↔ K.rank = 3 := fun K ↦ by omega
      simp only [hc]
      rw [← finsum_subtype_eq_sum_ite (fun K : Face R ↦ K.rank = 3)
        (fun K ↦ (((extremePoints ℝ (K : Set E)).ncard + 1 : ℕ) : ℤ))]
      have := Fintype.ofFinite {K : Face R // K.rank = 3}
      have hp : (∑ᶠ C : {C : Face R // C.rank = 3}, ((extremePoints ℝ (C : Set E)).ncard : ℤ)) =
          2 * Nat.card {K : Face R // K.rank = 2} := by
        exact_mod_cast hpoly
      simp only [Nat.cast_add, Nat.cast_one]
      rw [finsum_eq_sum_of_fintype] at hp ⊢
      rw [Finset.sum_add_distrib, hp, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card]
      simp
    rw [hA, hB]
    ring

/-- **(c)**: a four-dimensional pyramid has `u = e`. -/
theorem charge_eq_facetSurplus (h : IsPyramid X R a) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    charge X = facetSurplus X := by
  obtain ⟨n₀, n₁, n₂, heul, hv, h2, h3, -⟩ := h.exists_counts h4
  rw [charge, facetSurplus, hv, h2, h3]
  linarith

/-- **(c)**: a four-dimensional pyramid has `z = 2 e - v`. -/
theorem flagDefect_eq (h : IsPyramid X R a) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    flagDefect X = 2 * facetSurplus X - vertexSurplus X := by
  obtain ⟨n₀, n₁, n₂, heul, hv, h2, h3, h03⟩ := h.exists_counts h4
  rw [flagDefect, facetSurplus, vertexSurplus, hv, h2, h3, h03]
  linarith

/-- **(c)**: a four-dimensional pyramid has `g = 0`, by
`g = v - 3 e + z + u`. -/
theorem toricG2_eq_zero (h : IsPyramid X R a) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    toricG2 X = 0 := by
  rw [h.polytopeSet_self.toricG2_eq_of_finrank_eq_four h4, h.flagDefect_eq h4,
    h.charge_eq_facetSurplus h4]
  ring

end IsPyramid

/-! ### (d) Consequence at a vertex -/

namespace PolytopeSet

variable {w : E}

/-- **(d)**: if `g > 0` then `β_w ≤ e - 1` at every vertex `w`: `X` is not a
pyramid, since a pyramid has `g = 0`. -/
theorem facetExcess_le_facetSurplus_sub_one (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hw : w ∈ extremePoints ℝ X)
    (hg : 0 < toricG2 X) : facetExcess X w ≤ facetSurplus X - 1 := by
  have hle := hX.facetExcess_le_facetSurplus h4 hw
  have hne : facetExcess X w ≠ facetSurplus X := fun heq ↦ by
    obtain ⟨R, hR⟩ := (hX.facetExcess_eq_facetSurplus_iff h4 hw).1 heq
    have := hR.toricG2_eq_zero h4
    omega
  omega

end PolytopeSet

end KalaiD5
