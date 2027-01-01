/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.LocalGeometry.IncidenceLabels
public import LeanPool.KalaiD5.LocalGeometry.SevenFacetFigures
public import LeanPool.KalaiD5.LocalGeometry.SevenFacetPolarCensus

/-!
# The polar census at `P₀` and the unique positive-defect edge

* `polar_census_of_P0` (b): if `X` is a nonpyramidal four-polytope with signature `P₀`
  (`v = 3`, `u = 2`, `z = 1`, `e = 2`) and `Y` is a polytope with core point `0` such that `X` is
  combinatorially equivalent to `Y°`, then `Y` is four-dimensional with seven vertices and
  seventeen `2`-faces, two facets of kind S, one of kind Z and five tetrahedra, and the two facets
  of kind S share a square base. It is `polar_census_of_facetSurplus_le_two` with the counts of
  `X` read off the signature by Euler's relation.
* `exists_unique_edge_edgeDefect_pos_of_flagDefect_eq_one` (c): for `e ≤ 2` and `z = 1`, exactly
  one edge `[p, p']` of `X` has positive defect, it has defect `1`, and `p`, `p'` are the two
  vertices of label `(1, 1)`. Only `e ≤ 2`, `z = 1` and nonpyramidality are used.
-/

@[expose] public section

open Set Module

namespace KalaiD5.PolytopeSet

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- **The P0 polar census corollary (b).** Let `X` be a nonpyramidal four-polytope with signature
`P₀`
(`vertexSurplus X = 3`, `charge X = 2`, `flagDefect X = 1`, `facetSurplus X = 2`) and `Y` a polytope
with core point `0` whose polar is combinatorially equivalent to `X`. Then `Y` has dimension `4`,
`7` vertices and `17` two-faces; its facets are two of kind S (five vertices, eight edges), one of
kind Z (five vertices, nine edges) and five tetrahedra; and two distinct facets `Q₁ ≠ Q₂` with five
vertices and five ridges share a square ridge `C` with four vertices. -/
theorem polar_census_of_P0 (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hv : vertexSurplus X = 3) (hu : charge X = 2) (hz : flagDefect X = 1)
    (he : facetSurplus X = 2) (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {Y : Set V}
    (hY : PolytopeSet Y) (h0 : ∀ ℓ : V, ∃ t : ℝ, 0 < t ∧ t • ℓ ∈ Y)
    (hXY : CombEquiv X (polar Y)) :
    finrank ℝ (vectorSpan ℝ Y) = 4 ∧ (extremePoints ℝ Y).ncard = 7 ∧
      Nat.card {K : Face Y // K.rank = 2} = 17 ∧
      Nat.card {G : Face Y // G.rank = 4 ∧ (extremePoints ℝ (G : Set V)).ncard = 5 ∧
        Nat.card {K : Face (G : Set V) // K.rank = 2} = 8} = 2 ∧
      Nat.card {G : Face Y // G.rank = 4 ∧ (extremePoints ℝ (G : Set V)).ncard = 5 ∧
        Nat.card {K : Face (G : Set V) // K.rank = 2} = 9} = 1 ∧
      Nat.card {G : Face Y // G.rank = 4 ∧ (extremePoints ℝ (G : Set V)).ncard = 4} = 5 ∧
      ∃ Q₁ Q₂ C : Face Y, Q₁.rank = 4 ∧ Q₂.rank = 4 ∧ Q₁ ≠ Q₂ ∧
        ((extremePoints ℝ (Q₁ : Set V)).ncard = 5 ∧
          Nat.card {K : Face (Q₁ : Set V) // K.rank = 3} = 5) ∧
        ((extremePoints ℝ (Q₂ : Set V)).ncard = 5 ∧
          Nat.card {K : Face (Q₂ : Set V) // K.rank = 3} = 5) ∧
        C.rank = 3 ∧ (extremePoints ℝ (C : Set V)).ncard = 4 ∧ C ≤ Q₁ ∧ C ≤ Q₂ := by
  obtain ⟨hd, hY0, hY1, -, hT, hS, hZ, hSB, -⟩ :=
    hX.polar_census_of_facetSurplus_le_two h4 (by omega) hnp hY h0 hXY
  have hX7 : Nat.card {K : Face X // K.rank = 4} = 7 := by simp only [facetSurplus] at he; omega
  have hX8 : (extremePoints ℝ X).ncard = 8 := by simp only [vertexSurplus] at hv; omega
  have hX18 : Nat.card {K : Face X // K.rank = 2} = 18 := by simp only [charge] at hu; omega
  have hE := hX.euler_four h4
  rw [hX.natCard_rank_eq_one] at hE
  refine ⟨hd, by rw [hY0, hX7], by rw [hY1]; omega, by omega, by omega, by omega, hSB hz⟩

/-- **The positive-defect edge** (part (c) of the `P₀` polar census), for `e ≤ 2` and
`z = 1`. A nonpyramidal four-polytope `X` has exactly one edge `[p, p']` of positive defect; its
defect is `1`, every other edge has defect `0`, and `p`, `p'` are the only two vertices of label
`(degreeExcess, facetExcess) = (1, 1)`. -/
theorem exists_unique_edge_edgeDefect_pos_of_flagDefect_eq_one (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (he : facetSurplus X ≤ 2) (hz : flagDefect X = 1)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) :
    ∃ p ∈ extremePoints ℝ X, ∃ p' ∈ extremePoints ℝ X, p ≠ p' ∧ IsEdge X p p' ∧
      edgeDefect X (segment ℝ p p') = 1 ∧
      (degreeExcess X p, facetExcess X p) = (1, 1) ∧ (degreeExcess X p', facetExcess X p') =
        (1, 1) ∧
      (∀ K : Face X, K.rank = 2 → (K : Set E) ≠ segment ℝ p p' → edgeDefect X (K : Set E) = 0) ∧
      ∀ q ∈ extremePoints ℝ X, (degreeExcess X q, facetExcess X q) = (1, 1) → q = p ∨ q = p' := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {K : Face X // K.rank = 2}
  -- every edge has nonnegative defect
  have hnn : ∀ K : {K : Face X // K.rank = 2}, 0 ≤ edgeDefect X (K.val : Set E) := by
    intro K
    obtain ⟨v, hv', w, -, -, hK⟩ := (Face.rank_eq_two_iff hX K.val).1 K.property
    rw [hK]
    exact hX.edgeDefect_nonneg h4 hv' ⟨K.val, K.property, hK⟩
  have hsum := hX.finsum_edgeDefect h4
  rw [finsum_eq_sum_of_fintype, hz] at hsum
  -- the positive-defect edge
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : {K : Face X // K.rank = 2}, 0 < edgeDefect X (K₀.val : Set E) := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have : ∑ K : {K : Face X // K.rank = 2}, edgeDefect X (K.val : Set E) ≤ 0 :=
      Finset.sum_nonpos fun K _ ↦ h K
    omega
  have hother : ∀ K : {K : Face X // K.rank = 2}, K ≠ K₀ → edgeDefect X (K.val : Set E) = 0 := by
    intro K hK
    have := Finset.add_le_sum (f := fun K : {K : Face X // K.rank = 2} ↦ edgeDefect X
        (K.val : Set E))
      (fun i _ ↦ hnn i) (Finset.mem_univ K) (Finset.mem_univ K₀) hK
    have := hnn K
    omega
  have hK₀1 : edgeDefect X (K₀.val : Set E) = 1 := by
    have := Finset.single_le_sum
      (f := fun K : {K : Face X // K.rank = 2} ↦ edgeDefect X (K.val : Set E))
      (fun i _ ↦ hnn i) (Finset.mem_univ K₀)
    omega
  obtain ⟨p, hp, p', hp', hpp', hK₀s⟩ := (Face.rank_eq_two_iff hX K₀.val).1 K₀.property
  -- the endpoints have label `(1, 1)`, by the corner identity
  have hend : ∀ x ∈ extremePoints ℝ X, x ∈ (K₀.val : Set E) →
      (degreeExcess X x, facetExcess X x) = (1, 1) := by
    intro x hx hxK
    have hc := hX.two_mul_facetExcess_sub_degreeExcess h4 hx
    have := Fintype.ofFinite {K : Face X // K.rank = 2 ∧ x ∈ (K : Set E)}
    rw [finsum_eq_sum_of_fintype] at hc
    have hge : 1 ≤ ∑ K : {K : Face X // K.rank = 2 ∧ x ∈ (K : Set E)},
        edgeDefect X (K.val : Set E) := by
      have := Finset.single_le_sum
        (f := fun K : {K : Face X // K.rank = 2 ∧ x ∈ (K : Set E)} ↦ edgeDefect X (K.val : Set E))
        (fun i _ ↦ hnn ⟨i.val, i.property.1⟩) (Finset.mem_univ ⟨K₀.val, K₀.property, hxK⟩)
      simp only at this
      omega
    have hl := hX.label_mem_of_facetSurplus_le_two h4 he hnp hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hl ⊢
    omega
  have hpK : p ∈ (K₀.val : Set E) := hK₀s ▸ left_mem_segment ℝ p p'
  have hp'K : p' ∈ (K₀.val : Set E) := hK₀s ▸ right_mem_segment ℝ p p'
  obtain ⟨c11, -, -⟩ := hX.ncard_label_of_facetSurplus_le_two h4 he hnp
  rw [hz] at c11
  refine ⟨p, hp, p', hp', hpp', ⟨K₀.val, K₀.property, hK₀s⟩, by rw [← hK₀s]; exact hK₀1,
      hend p hp hpK,
    hend p' hp' hp'K, ?_, ?_⟩
  · intro K hK hKs
    refine hother ⟨K, hK⟩ fun h ↦ hKs ?_
    rw [← hK₀s, ← h]
  · intro q hq hql
    set S := {w ∈ extremePoints ℝ X | (degreeExcess X w, facetExcess X w) = (1, 1)} with hS
    have hfin : S.Finite := hX.extremePoints_finite.subset fun _ h ↦ h.1
    have h2 : S.ncard = 2 := by omega
    have hsub : ({p, p'} : Set E) ⊆ S := by
      rintro x (rfl | rfl)
      · exact ⟨hp, hend _ hp hpK⟩
      · exact ⟨hp', hend _ hp' hp'K⟩
    have heq : ({p, p'} : Set E) = S :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [h2, Set.ncard_pair hpp']) hfin
    have : q ∈ ({p, p'} : Set E) := heq ▸ ⟨hq, hql⟩
    simpa using this

end KalaiD5.PolytopeSet
