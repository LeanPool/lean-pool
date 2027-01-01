/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.RowSixteenSixteen
public import LeanPool.KalaiD5.LocalGeometry.P0Antipodes
public import LeanPool.KalaiD5.LocalGeometry.SparseAmbient
public import LeanPool.KalaiD5.LocalGeometry.ZeroSquareAntipodes

/-!
# The full-facet square cost at `f₄ ≤ 18`

`CentralAt.three_le_squareCost_of_isFullFacet_of_fv_five_le_eighteen`: in a centrally symmetric
five-polytope `X` with centre `0`, sixteen vertices, at most `18` facets and fewer than `64` edges,
a full facet `F`, not of type `Δ₃ × Δ₁` and not a pyramid, has square cost `κ(F) ≥ 3`. The proof is
that of `CentralAt.three_le_squareCost_of_isFullFacet` (`f₄ ≤ 16`), except that
the charge-four case, where the square cost is nonzero, is closed by `f₁(X) ≥ 66`
(`CentralAt.sixty_six_le_natCard_edges_of_isFullFacet_zeroSquare`), with the facet count of
`F` from `CentralAt.natCard_facets_eq_eight_of_sparse`, in place of
`squareCost_ne_zero_of_charge_eq_four` (which needs `f₄ ≤ 16`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- **Full facet prices (b)**: at `f₄ ≤ 18`, every full facet `F` of a centred centrally
symmetric five-polytope with sixteen vertices and fewer than `64` edges, which is not of type
`Δ₃ × Δ₁` and not a pyramid (hypotheses `hA`, `hpyr` over all full facets), has square cost
`κ(F) ≥ 3`. -/
theorem CentralAt.three_le_squareCost_of_isFullFacet_of_fv_five_le_eighteen {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h16 : (extremePoints ℝ X).ncard = 16) (h18 : fv X 5 ≤ 18) (h64 : fv X 2 < 64)
    (hA : ∀ F : Face X, IsFullFacet F →
      ¬ CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hpyr : ∀ F : Face X, IsFullFacet F → ∀ (R : Set E) (a : E), ¬ IsPyramid (F : Set E) R a)
    {F : Face X} (hF : IsFullFacet F) :
    3 ≤ squareCost (F : Set E) := by
  have hFp : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one F (hF.1.trans h5)
  have h8 := CentralAt.ncard_extremePoints_eq_two_mul_of_isFullFacet hX hfull hc hF
  rw [h16] at h8
  have hv : vertexSurplus (F : Set E) = 3 := by simp only [vertexSurplus]; omega
  have hu2 := hc.two_le_charge_of_isFullFacet hX hfull h5 h16 hF (hA F hF)
  have hκ := hFp.squareCost_eq_of_finrank_eq_four h4
  have hρ := hFp.squareRemainder_nonneg
  have hρ' := hFp.squareRemainder_ne
  have h2 : fv X 2 = Nat.card {K : Face X // K.rank = 2} := rfl
  have hne : squareCost (F : Set E) ≠ 0 := by
    intro h0
    obtain ⟨-, -, h | ⟨hu, -, hcap⟩⟩ :=
      hFp.signature_of_squareCost_eq_zero h4 hv.le hu2 (fun _ ↦ hpyr F hF) h0
    · have := hc.sixty_four_le_natCard_edges_of_isFullFacet_P0 hX hfull h5 hF hv h.1 h.2.1
        h.2.2 (hpyr F hF)
      omega
    · have hn8 : (extremePoints ℝ (F : Set E)).ncard = 8 := by omega
      have h20 : Nat.card {K : Face (F : Set E) // K.rank = 2} = 20 := by
        simp only [charge] at hu; omega
      have hf8 := hc.natCard_facets_eq_eight_of_sparse hX hfull h5 (hF.1.trans h5) hn8 h20.le
        hcap (by exact_mod_cast h18)
      have := hc.sixty_six_le_natCard_edges_of_isFullFacet_zeroSquare hX hfull h5 hF hn8 h20
        hf8 hcap
      omega
  rcases (by omega : charge (F : Set E) ≤ 3 ∨ charge (F : Set E) = 4 ∨
      5 ≤ charge (F : Set E)) with hu | hu | hu
  · have := hFp.squareCost_eq_of_vertexSurplus_eq_three h4 hv hu2 hu (hpyr F hF)
    have hg := hFp.toricG2_nonneg (by omega)
    omega
  · omega
  · omega

end KalaiD5
