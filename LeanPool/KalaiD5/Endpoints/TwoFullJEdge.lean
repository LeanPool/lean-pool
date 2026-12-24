/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.LocalGeometry.FullFacetVertices
public import LeanPool.KalaiD5.LocalGeometry.SignedIntersections
public import LeanPool.KalaiD5.LocalGeometry.StrictPairEdges
public import LeanPool.KalaiD5.LocalGeometry.TwoFullFacets
public import LeanPool.KalaiD5.LocalGeometry.TwoFullIota
public import LeanPool.KalaiD5.Rigidity.FacetStress

/-!
# The edge price across a six-vertex, eleven-edge ridge of two full facets

Let `Q` be a full-dimensional centrally symmetric polytope in a five-dimensional space, with
sixteen vertices, and let `F, G` be full facets whose intersection `R = F ∩ G` is a ridge with six
vertices and eleven edges. Then `46 + 2 (u_F + u_G) ≤ f₁(Q)`, where `u = charge` is the charge
`f₁ - 2 f₀`.

* `CentralAt.forty_six_add_two_mul_le_fv_two_of_isFullFacet_of_isFullFacet`: the statement. The
  proof has five steps. `G ≠ F` and `G ≠ -F` come from the rank of `R`
  (`CentralAt.inter_neg_eq_empty`); the vertex partition of `F`
  (`CentralAt.extremePoints_eq_union_of_isFullFacet`, `CentralAt.disjoint_inter_inter_neg`) and
  `f₀(F) = 8` (`CentralAt.ncard_extremePoints_eq_two_mul_of_isFullFacet`) give two vertices of
  `T = F ∩ -G`, hence one edge; `three_le_ncard_image_pair_neg_of_odd_natCard_edges` gives
  `ι ≥ 3`; the edge formula `CentralAt.natCard_edges_of_isFullFacet_of_isFullFacet` finishes by
  linear arithmetic over `ℤ`.
-/

@[expose] public section

open Set Module
open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two full J edge: if two full facets `F, G` of a centrally symmetric five-dimensional
polytope `Q` with sixteen vertices meet in a ridge `R` with six vertices and eleven edges, then
`46 + 2 (u_F + u_G) ≤ f₁(Q)`, where `u` is the charge `f₁ - 2 f₀`. -/
theorem CentralAt.forty_six_add_two_mul_le_fv_two_of_isFullFacet_of_isFullFacet
    [FiniteDimensional ℝ E] {Q : Set E} (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) {F G : Face Q} (hF : IsFullFacet F) (hG : IsFullFacet G)
    (h5 : finrank ℝ E = 5) (h16 : (extremePoints ℝ Q).ncard = 16) {R : Face Q}
    (hR : (F : Set E) ∩ G = R) (hR4 : R.rank = 4)
    (hR6 : (extremePoints ℝ (R : Set E)).ncard = 6)
    (hR11 : Nat.card {K : Face (R : Set E) // K.rank = 2} = 11) :
    46 + 2 * (charge (F : Set E) + charge (G : Set E)) ≤ fv Q 2 := by
  have h2 : 2 ≤ finrank ℝ E := by omega
  have hdQ : finrank ℝ (vectorSpan ℝ Q) = finrank ℝ E := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top]
  have hFQ : (F : Set E) ≠ Q :=
    F.coe_ne_of_rank_eq_finrank (hF.1.trans hdQ.symm) (by omega)
  have hGQ : (G : Set E) ≠ Q :=
    G.coe_ne_of_rank_eq_finrank (hG.1.trans hdQ.symm) (by omega)
  -- step (1): `G ≠ F` and `G ≠ -F` follow from the rank of `R`
  have hGF : G ≠ F := by
    rintro rfl
    have hRG : R = G := SetLike.coe_injective (by rw [← hR, inter_self])
    have := hG.1
    rw [← hRG, hR4] at this
    omega
  have hGF' : (G : Set E) ≠ -(F : Set E) := by
    intro h
    have hR0 : (R : Set E) = ∅ := by
      rw [← hR, h]
      exact hc.inter_neg_eq_empty F.isFaceOf hFQ
    rw [← Face.rank_eq_zero_iff, hR4] at hR0
    omega
  set T : Set E := (F : Set E) ∩ -(G : Set E) with hT
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hQ
  have hTp : PolytopeSet T := (hc.isFaceOf_inter_neg F G).polytopeSet hQ
  have hA := hc.natCard_edges_of_isFullFacet_of_isFullFacet hQ hfull hF hG hGF hGF' h2 hR hT.symm
  -- steps (2), (3): `f₀(F) = f₀(G) = 8`, `f₀(T) = 2`, `f₁(T) = 1`
  have hV := hc.extremePoints_eq_union_of_isFullFacet F hG
  rw [hR] at hV
  have hdisj : Disjoint (extremePoints ℝ (R : Set E)) (extremePoints ℝ T) := by
    have := hc.disjoint_inter_inter_neg F hGQ
    rw [hR] at this
    exact this.mono extremePoints_subset extremePoints_subset
  have hF8 := CentralAt.ncard_extremePoints_eq_two_mul_of_isFullFacet hQ hfull hc hF
  have hG8 := CentralAt.ncard_extremePoints_eq_two_mul_of_isFullFacet hQ hfull hc hG
  have hVcard : (extremePoints ℝ (F : Set E)).ncard =
      (extremePoints ℝ (R : Set E)).ncard + (extremePoints ℝ T).ncard := by
    rw [hV, ncard_union_eq hdisj hRp.extremePoints_finite hTp.extremePoints_finite]
  have hT2 : (extremePoints ℝ T).ncard = 2 := by omega
  have hT1 := hTp.natCard_edges_eq_one_of_ncard_extremePoints_eq_two hT2
  -- step (4): `ι ≥ 3`
  have hR3 : finrank ℝ (vectorSpan ℝ (R : Set E)) = 3 :=
    Face.finrank_vectorSpan_of_rank_eq_add_one R hR4
  have hι := three_le_ncard_image_pair_neg_of_odd_natCard_edges hRp hTp hR3 hT2
    (by rw [hR11]; decide)
  -- step (5)
  simp only [charge, fv]
  omega

end KalaiD5
