/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.RowSixteenSixteen
public import LeanPool.KalaiD5.LocalGeometry.EightVertexSignatures
public import LeanPool.KalaiD5.LocalGeometry.H0Antipodes
public import LeanPool.KalaiD5.LocalGeometry.P0Antipodes
public import LeanPool.KalaiD5.LocalGeometry.P1Antipodes

/-!
# Prices of full facets at sixteen vertices

`CentralAt.three_le_charge_and_facetSurplus_of_isFullFacet`: a full facet `F` of a centred
five-polytope `X` with sixteen vertices and fewer than `64` edges has charge `u(F) ≥ 3` and facet
surplus `e(F) ≥ 3`, when no full facet is of type `Δ₃ × Δ₁` or a pyramid. The facet `F` has eight
vertices, so `v = 3`, and `u ≥ 2` (`two_le_charge_of_isFullFacet`). At `u = 2` the signatures are
`P₀` or `P₁`, whose edge floors `f₁(X) ≥ 64` contradict `fv X 2 < 64`. At `u ≥ 3` and `e ≤ 2` the
signature is `H₀`, with floor `f₁(X) ≥ 70`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- **Full facet prices (a).** A full facet `F` of a centrally symmetric five-polytope `X`
centred at `0`, with sixteen vertices and `f₁(X) < 64`, such that no full facet is of type
`Δ₃ × Δ₁` or a pyramid, has charge `u(F) ≥ 3` and facet surplus `e(F) ≥ 3`. -/
theorem CentralAt.three_le_charge_and_facetSurplus_of_isFullFacet {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (h64 : fv X 2 < 64)
    (hA : ∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    {F : Face X} (hF : IsFullFacet F) :
    3 ≤ charge (F : Set E) ∧ 3 ≤ facetSurplus (F : Set E) := by
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one F (hF.1.trans h5)
  have h8 := CentralAt.ncard_extremePoints_eq_two_mul_of_isFullFacet hX hfull hc hF
  rw [h16] at h8
  have hv : vertexSurplus (F : Set E) = 3 := by simp only [vertexSurplus]; omega
  have hu2 := hc.two_le_charge_of_isFullFacet hX hfull h5 h16 hF (hA F hF)
  have h2 : fv X 2 = Nat.card {K : Face X // K.rank = 2} := rfl
  have hu3 : 3 ≤ charge (F : Set E) := by
    by_contra hlt
    have hu : charge (F : Set E) = 2 := by omega
    obtain ⟨he, hz, hg | hg⟩ := hFp.signature_of_charge_eq_two_of_eight h4 hv hu
    · have := hc.sixty_four_le_natCard_edges_of_isFullFacet_P0 hX hfull h5 hF hv hu
        (by omega) he (hpyr F hF)
      omega
    · have := hc.sixty_four_le_natCard_edges_of_isFullFacet_P1 hX hfull h5 hF hv hu
        (by omega) he
      omega
  refine ⟨hu3, ?_⟩
  by_contra hlt
  obtain ⟨hu, hz, he, -⟩ :=
    hFp.signature_of_three_le_charge_of_facetSurplus_le_two h4 hv hu3 (by omega)
  have := hc.seventy_le_natCard_edges_of_isFullFacet_H0 hX hfull h5 hF hv hu hz he
  omega

end KalaiD5
