/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.PackingEquality
public import LeanPool.KalaiD5.LocalGeometry.VertexCharge

/-!
# Nonpyramidal four-polytopes with at most seven facets

Let `X` be a four-dimensional polytope with `e = facetSurplus X ≤ 2` that is not a pyramid over any
base with any apex. Then `β_w ≤ e - 1 ≤ 1` at every vertex `w` (`facetExcess_eq_facetSurplus_iff`),
so the corner identities leave only the labels `(0, 0)`, `(1, 1)`, `(2, 1)`.
* (a) `label_mem_of_facetSurplus_le_two`, and, for a vertex figure `Y` as in
  `label_mem_iff_combEquiv_charge`, `combEquiv_figure_of_facetSurplus_le_two`: `Y` is a tetrahedron,
  a square pyramid or a triangular prism.
* (b) `packing_charge_eq_of_facetSurplus_le_two`: equality in the charge form of the packing bound.
* (c) `ncard_label_of_facetSurplus_le_two`: the numbers of vertices with labels `(1, 1)`, `(2, 1)`,
  `(0, 0)`. Item (d) of the corollary is (c) at `charge X = 2`, `flagDefect X = 1`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- **Part (a), labels**: in a nonpyramidal four-polytope with at most seven facets,
every vertex has label `(α_w, β_w)` equal to `(0, 0)`, `(1, 1)` or `(2, 1)`. -/
theorem label_mem_of_facetSurplus_le_two (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (he : facetSurplus X ≤ 2)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) {w : E} (hw : w ∈ extremePoints ℝ X) :
    (degreeExcess X w, facetExcess X w) ∈ ({(0, 0), (1, 1), (2, 1)} : Set (ℤ × ℤ)) := by
  have h1 := hX.facetExcess_le_facetSurplus h4 hw
  have h2 : facetExcess X w ≠ facetSurplus X := fun h ↦ by
    obtain ⟨R, hR⟩ := (hX.facetExcess_eq_facetSurplus_iff h4 hw).1 h
    exact hnp R w hR
  have h3 := hX.facetExcess_nonneg h4 hw
  have h5 := hX.degreeExcess_nonneg h4 hw
  have h6 := hX.degreeExcess_le_two_mul_facetExcess h4 hw
  have h7 := hX.facetExcess_eq_zero_of_degreeExcess_eq_zero h4 hw
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  omega

/-- **Part (a), types**: in a nonpyramidal four-polytope with at most seven facets,
every vertex figure `Y` (a polytope with a rank-lowering order isomorphism `[{w}, X] ≃o Face Y`, as
in `label_mem_iff_combEquiv_charge`) is combinatorially a tetrahedron, a square pyramid or a
triangular prism. -/
theorem combEquiv_figure_of_facetSurplus_le_two {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {Y : Set E'} {w : E} {W T : Face X} (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (he : facetSurplus X ≤ 2)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) (hw : w ∈ extremePoints ℝ X)
    (hW : (W : Set E) = {w}) (hT : (T : Set E) = X) (hY : PolytopeSet Y)
    (Ψ : Set.Icc W T ≃o Face Y)
    (hΨ : ∀ H : Set.Icc W T, (Ψ H).rank + W.rank = (H : Face X).rank) :
    CombEquiv Y (simplexModel 3) ∨
      CombEquiv Y (pyrModel 1 (simplexModel 1 ×ˢ simplexModel 1)) ∨
        CombEquiv Y (simplexModel 2 ×ˢ simplexModel 1) :=
  (hX.label_mem_iff_combEquiv_charge h4 hw hW hT hY Ψ hΨ).1
    (hX.label_mem_of_facetSurplus_le_two h4 he hnp hw)

/-- **Part (b)**: a nonpyramidal four-polytope with at most seven facets attains the
charge equality in the packing bound. -/
theorem packing_charge_eq_of_facetSurplus_le_two (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (he : facetSurplus X ≤ 2)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) :
    (disjointFacetPairs X : ℤ) + 2 * toricG2 X + 2 * charge X =
      facetSurplus X * (facetSurplus X + 1) :=
  (hX.packing_charge_eq_iff h4).2 fun _ hw ↦ hX.label_mem_of_facetSurplus_le_two h4 he hnp hw

/-- **Part (c)**: in a nonpyramidal four-polytope with at most seven facets, exactly
`2 z` vertices have label `(1, 1)`, exactly `u - z` have label `(2, 1)`, and the remaining
`f_0 - u - z` have label `(0, 0)`. Item (d) of the corollary is this at `charge X = 2`,
`flagDefect X = 1`. -/
theorem ncard_label_of_facetSurplus_le_two (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (he : facetSurplus X ≤ 2)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) :
    ({w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (1, 1)}.ncard : ℤ) =
        2 * flagDefect X ∧
      ({w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (2, 1)}.ncard : ℤ) =
        charge X - flagDefect X ∧
      ({w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (0, 0)}.ncard : ℤ) =
        (extremePoints ℝ X).ncard - charge X - flagDefect X := by
  obtain ⟨h11, h21⟩ := hX.ncard_label_of_packing_charge_eq h4
    (hX.packing_charge_eq_of_facetSurplus_le_two h4 he hnp)
  refine ⟨h11, h21, ?_⟩
  have hfin := hX.extremePoints_finite
  have hsplit : extremePoints ℝ X =
      {w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (0, 0)} ∪
        ({w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (1, 1)} ∪
          {w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (2, 1)}) := by
    ext w
    simp only [mem_union, Set.mem_ofPred_eq]
    refine ⟨fun hw ↦ ?_, fun h ↦ by tauto⟩
    have := hX.label_mem_of_facetSurplus_le_two h4 he hnp hw
    simp only [mem_insert_iff, mem_singleton_iff] at this
    tauto
  have hd1 : Disjoint {w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (1, 1)}
      {w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (2, 1)} :=
    Set.disjoint_left.2 fun w h h' ↦ by
      have := h.2.symm.trans h'.2
      simp [Prod.ext_iff] at this
  have hd0 : Disjoint {w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (0, 0)}
      ({w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (1, 1)} ∪
        {w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (2, 1)}) :=
    Set.disjoint_left.2 fun w h h' ↦ by
      rcases h' with h' | h' <;> (have := h.2.symm.trans h'.2; simp [Prod.ext_iff] at this)
  have hsub : ∀ p : ℤ × ℤ,
      {w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = p}.Finite := fun p ↦
    hfin.subset fun w hw ↦ hw.1
  have hcard := congrArg Set.ncard hsplit
  rw [Set.ncard_union_eq hd0 (hsub _) ((hsub _).union (hsub _)),
    Set.ncard_union_eq hd1 (hsub _) (hsub _)] at hcard
  have hcard' : ((extremePoints ℝ X).ncard : ℤ) =
      ({w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (0, 0)}.ncard : ℤ) +
        (({w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (1, 1)}.ncard : ℤ) +
          ({w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (2, 1)}.ncard : ℤ)) := by
    exact_mod_cast hcard
  rw [h11, h21] at hcard'
  linarith

end PolytopeSet

end KalaiD5
