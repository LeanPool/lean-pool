/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.FullDifference
public import LeanPool.KalaiD5.LocalGeometry.IntrinsicPolar
public import LeanPool.KalaiD5.LocalGeometry.P0PolarCensus
public import LeanPool.KalaiD5.LocalGeometry.PairedSquareSeventeen

/-!
# The `P₀` edge floor: strict antipodal pairs and `f₁(Q) ≥ 64`

* `PolytopeSet.twenty_eight_le_natCard_isStrictlyAntipodal_of_P0` (a): a nonpyramidal four-polytope
  with signature `P₀` (`v = 3`, `u = 2`, `z = 1`, `e = 2`) has at least `28` ordered strictly
  antipodal pairs. Take a polar preimage `Y` of `X` (`exists_polar_combEquiv_signature`), read off
  the data (PQ) for `Y` (`polar_census_of_P0`) and apply
  `twenty_eight_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_paired_square`.
* `CentralAt.sixty_four_le_natCard_edges_of_isFullFacet_P0` (b): if such a polytope is a full facet
  of a centrally symmetric five-polytope `Q`, then `f₁(Q) ≥ 64`, from the full-facet edge identity
  `f₁(Q) = 2 f₁(F) + #{ordered strictly antipodal pairs of F}` with `f₁(F) = 18`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-- **The P0 antipodes lemma (a).** A nonpyramidal polytope `X` of dimension `4` with signature
`P₀` (`vertexSurplus X = 3`, `charge X = 2`, `flagDefect X = 1`, `facetSurplus X = 2`) has at least
`28` ordered strictly antipodal pairs, that is, at least fourteen unordered ones. -/
theorem PolytopeSet.twenty_eight_le_natCard_isStrictlyAntipodal_of_P0
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hv : vertexSurplus X = 3)
    (hu : charge X = 2) (hz : flagDefect X = 1) (he : facetSurplus X = 2)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid X R a) :
    28 ≤ Nat.card {p : E × E // IsStrictlyAntipodal X p.1 p.2} := by
  obtain ⟨Y, hY, h0, hXY, -⟩ := hX.exists_polar_combEquiv_signature h4
  obtain ⟨hd, hY7, hY17, hS, hZ, hT, Q₁, Q₂, C, hQ₁, hQ₂, hne, hS₁, hS₂, hC, hC4, hC₁, hC₂⟩ :=
    hX.polar_census_of_P0 h4 hv hu hz he hnp hY h0 hXY
  have hW : finrank ℝ (Module.Dual ℝ (vectorSpan ℝ X)) = 4 := by
    rw [← finrank_top ℝ, ← vectorSpan_eq_top_of_core h0, hd]
  exact twenty_eight_le_natCard_isStrictlyAntipodal_of_combEquiv_polar_paired_square hY h0 hW hY7
    hY17 hQ₁ hQ₂ hne hS₁ hS₂ hC hC4 hC₁ hC₂ hS hZ hT hX hXY

/-- **The P0 antipodes lemma (b).** If a nonpyramidal four-polytope `F` with signature `P₀` is a
full facet of a centrally symmetric five-polytope `Q` centred at `0`, then `Q` has at least `64`
edges: `f₁(Q) = 2 · 18 + a(F) ≥ 36 + 28`. -/
theorem CentralAt.sixty_four_le_natCard_edges_of_isFullFacet_P0 {E : Type*} [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] {Q : Set E} (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) (h5 : finrank ℝ E = 5) {F : Face Q} (hF : IsFullFacet F)
    (hv : vertexSurplus (F : Set E) = 3) (hu : charge (F : Set E) = 2)
    (hz : flagDefect (F : Set E) = 1) (he : facetSurplus (F : Set E) = 2)
    (hnp : ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a) :
    64 ≤ Nat.card {K : Face Q // K.rank = 2} := by
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hQ
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one F (hF.1.trans h5)
  have hedges := hc.natCard_edges_of_isFullFacet hQ hfull hF (by omega)
  have hpairs := hFpoly.twenty_eight_le_natCard_isStrictlyAntipodal_of_P0 h4 hv hu hz he hnp
  have h18 : Nat.card {K : Face (F : Set E) // K.rank = 2} = 18 := by
    simp only [charge, vertexSurplus] at hu hv; omega
  omega

end KalaiD5
