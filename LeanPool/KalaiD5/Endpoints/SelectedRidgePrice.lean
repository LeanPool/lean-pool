/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.PairSums
public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.LocalGeometry.RelativeRidgeSlack
public import LeanPool.KalaiD5.LocalGeometry.SignedIntersections

/-!
# Ridge receivers and the ridge-moment capacities

`X` is a full-dimensional five-polytope centred at `0`, `F` a facet of `X` with `f₀(F) ≤ 9` (C's
vertex cap) and `mk = Quotient.mk (antipodalSetoid X 5)`. For a ridge `T` (a face of rank `4`) write
`a_T = f₀(T) - 4`, `b_T = f₂(T) - 4` and `ε_T = 2 b_T - a_T`, inline and in `ℤ`. For a facet or
node `J`, `M_J = u_J + z_J / 3` and `C_J = max M_J (v_J - 1)`.
* `ridgeReceivers F`, C's `𝒞`: the nodes `{G, -G}` of the facets `G ≠ F` through a nontetrahedral
  ridge `T` of `F` (one with `f₀(T) ≥ 5`).
* (a) `CentralAt.mk_not_mem_ridgeReceivers`: `{F, -F} ∉ 𝒞`, since `G ≠ -F`
  (`CentralAt.ridge_neighbour_ne_neg`). `CentralAt.eq_of_mk_ridge_neighbour_eq`: two nontetrahedral
  ridges of `F` received by the same node are equal. They share a vertex, as
  `f₀(T) + f₀(T') ≥ 10 > 9 ≥ f₀(F)`, so `CentralAt.ridge_neighbour_ne` applies.
* (c) `CentralAt.three_mul_charge_sub_flagDefect_le_finsum_ridgeReceivers`:
  `3 u_F - z_F ≤ ∑_{J ∈ 𝒞} min M_F M_J`.
* (d) `CentralAt.finsum_max_ridgeMoment_le`: `∑_T max ε_T b_T ≤ ∑_{J ∈ 𝒞} min C_F C_J`, the upper
  bound of the joint ridge moments.
* (e), (f), (g), with
  `R = chargeSum X` and `S = chargeSum (polar X)`:
  `CentralAt.six_mul_charge_sub_flagDefect_le` (`6 u_F - z_F ≤ R + S`, through
  the pair ledger `∑_J z_J = 2 S - R`), `CentralAt.four_mul_charge_sub_flagDefect_le_chargeSum`
  (`4 u_F - z_F ≤ R` when the facets `G ≠ F` through nonsimple ridges of `F` have `z_G ≤ 2`),
  `CentralAt.finsum_max_ridgeMoment_le_finsum_pairCharge` and its consumer form
  `CentralAt.joint_ridge_moments_le_finsum_pairCharge`
  (`max (3 u_F - z_F) (2 (u_F + v_F - e_F)) ≤ ∑_{J ∈ 𝒞} u_J` when `z_J ≤ 2`, `v_J ≤ u_J + 1` on
  `𝒞`).

Route. A tetrahedral ridge has `ε_T = b_T = 0`
(`ridgeMoment_nonneg_of_finrank_eq_three`, `twoFaceExcess_eq_of_finrank_eq_three`,
`twoFaceExcess_nonneg`). The map sending a nontetrahedral ridge `T` of `F` to the node of its
neighbour `ν_F(T)` (`CentralAt.existsUnique_ridge_neighbour`) is a bijection onto `𝒞` by (a), and
the per-ridge bounds are `PolytopeSet.three_mul_ridgeMoment_le` and
`PolytopeSet.max_ridgeMoment_le_min_capacity` in `F` and in `ν_F(T)`. The sums are reindexed by
`finsum_mem_eq_of_bijOn`; the left sides are `PolytopeSet.finsum_ridgeMoment_ridges` in `F` and the
sum over the ridges of `F` itself.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- C's `𝒞` (selected ridge price): the nodes receiving a nontetrahedral ridge of `F`, that
is, the antipodal pairs `{G, -G}` of the facets `G ≠ F` containing a ridge `T ≤ F` with at least
five vertices. -/
def ridgeReceivers (F : Face X) : Set (AntipodalPairs X 5) :=
  {π | ∃ (T : Face X) (G : {G : Face X // G.rank = 5}), T.rank = 4 ∧ T ≤ F ∧
    5 ≤ (extremePoints ℝ (T : Set E)).ncard ∧ T ≤ G.val ∧ G.val ≠ F ∧
    π = Quotient.mk (antipodalSetoid X 5) G}

/-! ### Private helpers -/

/-- A three-polytope with fewer than five vertices (a tetrahedron) has `f₂ = f₀ = 4`: from
`ε ≥ 0` and `Δ₂ = 2 a - b ≥ 0` (ridge moments, Part 1), `a ≥ 0`, so `a = b = 0`. -/
private theorem natCard_rank_three_eq_of_ncard_lt_five {Y : Set E} (hY : PolytopeSet Y)
    (h3 : finrank ℝ (vectorSpan ℝ Y) = 3) (h5 : (extremePoints ℝ Y).ncard < 5) :
    (Nat.card {K : Face Y // K.rank = 3} : ℤ) = 4 ∧ ((extremePoints ℝ Y).ncard : ℤ) = 4 := by
  have h1 := hY.ridgeMoment_nonneg_of_finrank_eq_three h3
  have h2 := hY.twoFaceExcess_eq_of_finrank_eq_three h3
  have h0 := hY.twoFaceExcess_nonneg
  have h4 : ((extremePoints ℝ Y).ncard : ℤ) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.1 h5
  constructor <;> linarith

/-- The relative ridge bound `3 ε_T ≤ 3 u_F + z_F` (relative ridge bound (f)) for a ridge
`T ≤ F` of a facet `F` of `X`, both faces of `X`: `T` is a face of rank `4` of the four-polytope
`F`, with the same set. -/
private theorem three_mul_ridgeMoment_le_of_le (hX : PolytopeSet X) {F T : Face X}
    (hF : F.rank = 5) (hT : T.rank = 4) (hTF : T ≤ F) :
    3 * (2 * ((Nat.card {K : Face (T : Set E) // K.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ (T : Set E)).ncard : ℤ) - 4)) ≤
      3 * charge (F : Set E) + flagDefect (F : Set E) := by
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have h4 : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 :=
    F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF
  set T' : Face (F : Set E) := ⟨T, T.isFaceOf.of_subset F.isFaceOf hTF⟩
  have hT' : T'.rank = 4 := (Face.rank_eq_of_coe_eq rfl).trans hT
  have h1 := hFP.three_mul_ridgeMoment_le h4 hT'
  exact h1

/-- A face `T` of rank `4` of `X` with fewer than five vertices (a tetrahedral ridge) has
`f₂(T) = f₀(T) = 4`. -/
private theorem tetra_counts (hX : PolytopeSet X) {T : Face X} (hT : T.rank = 4)
    (h5 : (extremePoints ℝ (T : Set E)).ncard < 5) :
    (Nat.card {K : Face (T : Set E) // K.rank = 3} : ℤ) = 4 ∧
      ((extremePoints ℝ (T : Set E)).ncard : ℤ) = 4 :=
  natCard_rank_three_eq_of_ncard_lt_five (T.isFaceOf.polytopeSet hX)
    (T.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hT) h5

namespace CentralAt

/-! ### (a): the receiving nodes -/

/-- **Selected ridge price (a)**, first part: the node `{F, -F}` of a facet `F` does not
receive a ridge of `F`. A facet `G ≠ F` through a ridge of `F` is not `-F`
(`CentralAt.ridge_neighbour_ne_neg`, through `F ∩ -F = ∅`). -/
theorem mk_not_mem_ridgeReceivers (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (F : {F : Face X // F.rank = 5}) :
    Quotient.mk (antipodalSetoid X 5) F ∉ ridgeReceivers F.val := by
  rintro ⟨T, G, hT, hTF, -, hTG, hGF, h⟩
  rcases Quotient.exact h with h' | h'
  · exact hGF (SetLike.coe_set_eq.1 h')
  · exact hc.ridge_neighbour_ne_neg hfull (by omega) (F.property.trans h5.symm) (by rw [hT, h5])
      hTF hTG h'

/-- **Selected ridge price (a)**, injectivity: if two nontetrahedral ridges `T`, `T'` of a
facet `F` with `f₀(F) ≤ 9` lie in facets `G`, `G' ≠ F` with the same node `{G, -G} = {G', -G'}`,
then `T = T'`. Otherwise `V(T) ∪ V(T') ⊆ V(F)` and `f₀(T) + f₀(T') ≥ 10 > 9` give a common vertex,
and `CentralAt.ridge_neighbour_ne` gives `G ≠ G'` and `G ≠ -G'`. -/
theorem eq_of_mk_ridge_neighbour_eq (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) {F T T' : Face X}
    {G G' : {G : Face X // G.rank = 5}} (hF : F.rank = 5)
    (h9 : (extremePoints ℝ (F : Set E)).ncard ≤ 9) (hT : T.rank = 4) (hT' : T'.rank = 4)
    (hTF : T ≤ F) (hT'F : T' ≤ F) (hT5 : 5 ≤ (extremePoints ℝ (T : Set E)).ncard)
    (hT'5 : 5 ≤ (extremePoints ℝ (T' : Set E)).ncard) (hTG : T ≤ G.val) (hT'G' : T' ≤ G'.val)
    (hGF : G.val ≠ F) (hG'F : G'.val ≠ F)
    (h : Quotient.mk (antipodalSetoid X 5) G = Quotient.mk (antipodalSetoid X 5) G') :
    T = T' := by
  by_contra hTT'
  have hsub : ∀ {K : Face X}, K ≤ F →
      extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ (F : Set E) := fun {K} hK ↦
    (K.isFaceOf.of_subset F.isFaceOf hK).isExtreme.extremePoints_subset_extremePoints
  have hfin : ∀ K : Face X, (extremePoints ℝ (K : Set E)).Finite := fun K ↦
    (K.isFaceOf.polytopeSet hX).extremePoints_finite
  have hU := ncard_union_add_ncard_inter (extremePoints ℝ (T : Set E))
    (extremePoints ℝ (T' : Set E)) (hfin T) (hfin T')
  have hle := ncard_le_ncard (union_subset (hsub hTF) (hsub hT'F)) (hfin F)
  obtain ⟨x, hx, hx'⟩ : (extremePoints ℝ (T : Set E) ∩ extremePoints ℝ (T' : Set E)).Nonempty :=
    nonempty_of_ncard_ne_zero (by omega)
  have hne := hc.ridge_neighbour_ne hX hfull (F := F) (R := T) (R' := T') (G := G.val)
    (G' := G'.val) (by omega) (by omega) (by omega) (by omega) (by omega) hTT'
    ⟨x, hx.1, hx'.1⟩ hTF hT'F hTG hT'G' hGF hG'F
  rcases Quotient.exact h with h' | h'
  · exact hne.1 h'.symm
  · exact hne.2 (by rw [h', neg_neg])

/-! ### Reindexing along the receiving nodes -/

/-- The common step of (c) and (d): let `φ` be a function of the ridges of `F` that vanishes on
the tetrahedral ridges, and `ψ` a function of the nodes with `φ T ≤ ψ {G, -G}` whenever `G ≠ F` is a
facet through the ridge `T` of `F`. Then `∑_T φ T ≤ ∑_{J ∈ 𝒞} ψ J`. The support of the left sum
lies in the nontetrahedral ridges, and `T ↦ {ν_F(T), -ν_F(T)}` maps these bijectively onto `𝒞`
(`existsUnique_ridge_neighbour`, `eq_of_mk_ridge_neighbour_eq`), so `finsum_mem_eq_of_bijOn`
reindexes the sum. -/
private theorem finsum_ridges_le_finsum_ridgeReceivers (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) {F : Face X} (hF : F.rank = 5)
    (h9 : (extremePoints ℝ (F : Set E)).ncard ≤ 9) (φ : Set E → ℤ)
    (ψ : AntipodalPairs X 5 → ℤ)
    (h0 : ∀ T : Face X, T.rank = 4 → (extremePoints ℝ (T : Set E)).ncard < 5 → φ T = 0)
    (hle : ∀ (T : Face X) (G : {G : Face X // G.rank = 5}), T.rank = 4 → T ≤ F → T ≤ G.val →
      G.val ≠ F → φ T ≤ ψ (Quotient.mk (antipodalSetoid X 5) G)) :
    ∑ᶠ T : {T : Face (F : Set E) // T.rank = 4}, φ ((T : Face (F : Set E)) : Set E) ≤
      ∑ᶠ π ∈ ridgeReceivers F, ψ π := by
  have := hX.finite_face
  have := (F.isFaceOf.polytopeSet hX).finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have hd : 2 ≤ finrank ℝ E := by omega
  have hF' : F.rank = finrank ℝ E := by omega
  -- the neighbour of `F` across each ridge of `F`
  have hN : ∀ T : {T : Face (F : Set E) // T.rank = 4}, ∃ G : {G : Face X // G.rank = 5},
      F.ofFace T.val ≤ G.val ∧ G.val ≠ F := fun T ↦ by
    obtain ⟨G, ⟨hG, hTG, hGF⟩, -⟩ := existsUnique_ridge_neighbour hX hfull hd hF'
      (R := F.ofFace T.val) (by rw [Face.rank_ofFace,
                                  T.property]; omega) T.val.isFaceOf.isExtreme.subset
    exact ⟨⟨G, by omega⟩, hTG, hGF⟩
  choose N hNT hNF using hN
  let S : Set {T : Face (F : Set E) // T.rank = 4} :=
    {T | 5 ≤ (extremePoints ℝ ((T : Face (F : Set E)) : Set E)).ncard}
  have hbij : BijOn (fun T ↦ Quotient.mk (antipodalSetoid X 5) (N T)) S (ridgeReceivers F) := by
    refine ⟨fun T hT ↦ ⟨F.ofFace T.val, N T, T.property, T.val.isFaceOf.isExtreme.subset, hT, hNT T,
        hNF T,
      rfl⟩, fun T hT T' hT' h ↦ ?_, fun π ⟨T, G, hT, hTF, hT5, hTG, hGF, hπ⟩ ↦ ?_⟩
    · have h' := eq_of_mk_ridge_neighbour_eq hX hfull hc h5 (T := F.ofFace T.val)
        (T' := F.ofFace T'.val) hF h9 T.property T'.property T.val.isFaceOf.isExtreme.subset
        T'.val.isFaceOf.isExtreme.subset hT hT' (hNT T) (hNT T') (hNF T) (hNF T') h
      have hcoe : ((T.val : Face (F : Set E)) : Set E) = T'.val :=
        congrArg (fun K : Face X ↦ (K : Set E)) h'
      exact Subtype.ext (SetLike.coe_injective hcoe)
    · obtain ⟨T', rfl⟩ := Face.exists_ofFace_eq F T hTF
      refine ⟨⟨T', hT⟩, hT5, ?_⟩
      have hu := existsUnique_ridge_neighbour hX hfull hd hF' (R := F.ofFace T')
        (by rw [hT]; omega) hTF
      have hNG : N ⟨T', hT⟩ = G := Subtype.ext (hu.unique
        ⟨by rw [(N ⟨T', hT⟩).property]; omega, hNT ⟨T', hT⟩, hNF ⟨T',
              hT⟩⟩ ⟨by rw [G.property]; omega, hTG, hGF⟩)
      rw [hπ]
      exact congrArg _ hNG
  refine le_of_le_of_eq ?_ (finsum_mem_eq_of_bijOn _ hbij (g := ψ)
    (f := fun T ↦ ψ (Quotient.mk (antipodalSetoid X 5) (N T))) fun T _ ↦ rfl)
  rw [finsum_mem_def]
  refine finsum_le_finsum (toFinite _) (toFinite _) fun T ↦ ?_
  by_cases hT : T ∈ S
  · rw [indicator_of_mem hT]
    exact hle _ _ T.property T.val.isFaceOf.isExtreme.subset (hNT T) (hNF T)
  · rw [indicator_of_notMem hT]
    exact (h0 (F.ofFace T.val) T.property (not_le.1 hT)).le

/-! ### (c), (d): the capacity sums -/

/-- **Selected ridge price (c)**: for a facet `F` with `f₀(F) ≤ 9`,
`3 u_F - z_F ≤ ∑_{J ∈ 𝒞} min M_F M_J`, with `M = u + ⌊z / 3⌋`. By ridge moments (6) in `F`,
`3 u_F - z_F = ∑_T ε_T`; tetrahedra contribute zero, and a nontetrahedral `T` received by the node
of `G` has `ε_T ≤ min M_F M_G` by the relative ridge bound in `F` and in `G`. -/
theorem three_mul_charge_sub_flagDefect_le_finsum_ridgeReceivers (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) {F : Face X}
    (hF : F.rank = 5) (h9 : (extremePoints ℝ (F : Set E)).ncard ≤ 9) :
    3 * charge (F : Set E) - flagDefect (F : Set E) ≤
      ∑ᶠ π ∈ ridgeReceivers F,
        min (charge (F : Set E) + flagDefect (F : Set E) / 3)
          (pairCharge π + pairLift flagDefect flagDefect_neg π / 3) := by
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  refine (hFP.finsum_ridgeMoment_ridges
    (F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF)).symm.le.trans ?_
  refine finsum_ridges_le_finsum_ridgeReceivers hX hfull hc h5 hF h9
    (fun Y ↦ 2 * ((Nat.card {K : Face Y // K.rank = 3} : ℤ) - 4) -
      (((extremePoints ℝ Y).ncard : ℤ) - 4)) _ (fun T hT hT5 ↦ ?_)
    (fun T G hT hTF hTG hGF ↦ ?_)
  · obtain ⟨hb, ha⟩ := tetra_counts hX hT hT5
    simp only [hb, ha]
    norm_num
  · have hεF := three_mul_ridgeMoment_le_of_le hX hF hT hTF
    have hεG := three_mul_ridgeMoment_le_of_le hX G.property hT hTG
    simp only [pairCharge_eq_pairLift, pairLift_mk]
    exact le_min (by omega) (by omega)

/-- **Selected ridge price (d)**, upper bound of the joint ridge moments: for a facet `F`
with `f₀(F) ≤ 9`, `∑_T max ε_T b_T ≤ ∑_{J ∈ 𝒞} min C_F C_J` over the ridges `T` of `F`, with
`C = max (u + ⌊z / 3⌋) (v - 1)`. Tetrahedra contribute zero, and a nontetrahedral `T` received by
the node of `G` has `max ε_T b_T ≤ min C_F C_G` (`PolytopeSet.max_ridgeMoment_le_min_capacity`). -/
theorem finsum_max_ridgeMoment_le (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) {F : Face X}
    (hF : F.rank = 5) (h9 : (extremePoints ℝ (F : Set E)).ncard ≤ 9) :
    ∑ᶠ T : {T : Face (F : Set E) // T.rank = 4},
        max (2 * ((Nat.card {K : Face ((T : Face (F : Set E)) : Set E) // K.rank = 3} : ℤ) -
              4) - (((extremePoints ℝ ((T : Face (F : Set E)) : Set E)).ncard : ℤ) - 4))
          ((Nat.card {K : Face ((T : Face (F : Set E)) : Set E) // K.rank = 3} : ℤ) - 4) ≤
      ∑ᶠ π ∈ ridgeReceivers F,
        min (max (charge (F : Set E) + flagDefect (F : Set E) / 3)
            (vertexSurplus (F : Set E) - 1))
          (max (pairCharge π + pairLift flagDefect flagDefect_neg π / 3)
            (pairLift vertexSurplus vertexSurplus_neg π - 1)) := by
  refine finsum_ridges_le_finsum_ridgeReceivers hX hfull hc h5 hF h9
    (fun Y ↦ max (2 * ((Nat.card {K : Face Y // K.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ Y).ncard : ℤ) - 4)) ((Nat.card {K : Face Y // K.rank = 3} : ℤ) - 4))
    _ (fun T hT hT5 ↦ ?_) (fun T G hT hTF hTG hGF ↦ ?_)
  · obtain ⟨hb, ha⟩ := tetra_counts hX hT hT5
    simp only [hb, ha]
    norm_num
  · simp only [pairCharge_eq_pairLift, pairLift_mk]
    exact PolytopeSet.max_ridgeMoment_le_min_capacity hX hF G.property hT hTF hTG

end CentralAt

/-! ### Helpers for (e), (f), (g): node sums -/

/-- A node function lifted from a function of four-polytopes that is nonnegative on them (such as
`charge` or `flagDefect`) is nonnegative on every antipodal facet pair. -/
private theorem pairLift_nonneg (hX : PolytopeSet X) (φ : Set E → ℤ) (hφ : ∀ Y, φ (-Y) = φ Y)
    (hnn : ∀ Y : Set E, PolytopeSet Y → finrank ℝ (vectorSpan ℝ Y) = 4 → 0 ≤ φ Y)
    (π : AntipodalPairs X 5) : 0 ≤ pairLift φ hφ π := by
  induction π using Quotient.inductionOn with
  | h G =>
    exact hnn _ (G.val.isFaceOf.polytopeSet hX)
      (G.val.finrank_vectorSpan_of_rank_eq_add_one (k := 4) G.property)

/-- For a nonnegative `g` on a finite type and `a ∉ s`: `∑_{b ∈ s} g b + g a ≤ ∑_b g b`. -/
private theorem finsum_mem_add_le_finsum {α : Type*} [Finite α] {g : α → ℤ}
    (hg : ∀ a, 0 ≤ g a) {s : Set α} {a : α} (ha : a ∉ s) :
    ∑ᶠ b ∈ s, g b + g a ≤ ∑ᶠ b, g b := by
  rw [add_comm, ← finsum_mem_insert g ha s.toFinite, finsum_mem_def]
  exact finsum_le_finsum (toFinite _) (toFinite _) (indicator_le_self' fun b _ ↦ hg b)

/-- Termwise comparison of two sums over a subset of a finite type. -/
private theorem finsum_mem_le_finsum_mem {α : Type*} [Finite α] {f g : α → ℤ} {s : Set α}
    (h : ∀ a ∈ s, f a ≤ g a) : ∑ᶠ a ∈ s, f a ≤ ∑ᶠ a ∈ s, g a := by
  rw [finsum_mem_def, finsum_mem_def]
  refine finsum_le_finsum (toFinite _) (toFinite _) fun a ↦ ?_
  by_cases ha : a ∈ s
  · simp only [indicator_of_mem ha, h a ha]
  · simp only [indicator_of_notMem ha, le_refl]

namespace CentralAt

/-- The node `{F, -F}` of `F` is outside `𝒞` and node charges are nonnegative, so
`∑_{J ∈ 𝒞} g_J + g_F ≤ ∑_J g_J` for a nonnegative node function `g`. -/
private theorem finsum_ridgeReceivers_add_le (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (hX : PolytopeSet X) {F : Face X} (hF : F.rank = 5)
    {g : AntipodalPairs X 5 → ℤ} (hg : ∀ π, 0 ≤ g π) :
    ∑ᶠ π ∈ ridgeReceivers F, g π + g (Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩) ≤
      ∑ᶠ π, g π := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  exact finsum_mem_add_le_finsum hg (mk_not_mem_ridgeReceivers hfull hc h5 ⟨F, hF⟩)

/-! ### (e), (f), (g) -/

/-- **Selected ridge price (e)**: for a facet `F` with `f₀(F) ≤ 9`,
`6 u_F - z_F ≤ R + S`, with `R = chargeSum X` and `S = chargeSum (polar X)`. By (c) and
`3 ⌊z / 3⌋ ≤ z`, `3 (3 u_F - z_F) ≤ ∑_{J ∈ 𝒞} (3 u_J + z_J)`; as `{F, -F} ∉ 𝒞` and all node values
are nonnegative, `∑_{J ∈ 𝒞} u_J ≤ R - u_F` and `∑_{J ∈ 𝒞} z_J ≤ 2 S - R - z_F` by the exact pair
ledger `∑_J z_J = 2 S - R` (`CentralAt.finsum_pairLift_flagDefect`). -/
theorem six_mul_charge_sub_flagDefect_le (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) {F : Face X}
    (hF : F.rank = 5) (h9 : (extremePoints ℝ (F : Set E)).ncard ≤ 9) :
    6 * charge (F : Set E) - flagDefect (F : Set E) ≤ chargeSum X + chargeSum (polar X) := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  have hfin : (ridgeReceivers F).Finite := toFinite _
  have hc3 := three_mul_charge_sub_flagDefect_le_finsum_ridgeReceivers hX hfull hc h5 hF h9
  -- `3 min M_F M_J ≤ 3 u_J + z_J`, summed over `𝒞`
  have h3 : 3 * ∑ᶠ π ∈ ridgeReceivers F,
        min (charge (F : Set E) + flagDefect (F : Set E) / 3)
          (pairCharge π + pairLift flagDefect flagDefect_neg π / 3) ≤
      3 * ∑ᶠ π ∈ ridgeReceivers F, pairCharge π +
        ∑ᶠ π ∈ ridgeReceivers F, pairLift flagDefect flagDefect_neg π := by
    rw [mul_finsum_mem' _ _ hfin, mul_finsum_mem' _ _ hfin, ← finsum_mem_add_distrib hfin]
    refine finsum_mem_le_finsum_mem fun π _ ↦ ?_
    have := min_le_right (charge (F : Set E) + flagDefect (F : Set E) / 3)
      (pairCharge π + pairLift flagDefect flagDefect_neg π / 3)
    omega
  have hu := finsum_ridgeReceivers_add_le hfull hc h5 hX hF (g := pairCharge)
    (pairLift_nonneg hX charge charge_neg fun _ hY h4 ↦ hY.charge_nonneg_of_finrank_eq_four h4)
  have hz := finsum_ridgeReceivers_add_le hfull hc h5 hX hF
    (g := pairLift flagDefect flagDefect_neg)
    (pairLift_nonneg hX flagDefect flagDefect_neg fun _ hY h4 ↦ hY.flagDefect_nonneg h4)
  have hS := finsum_pairLift_flagDefect hX hfull hc h5
  simp only [pairLift_mk] at hz
  change _ + charge (F : Set E) ≤ _ at hu
  simp only [chargeSum]
  omega

/-- **Selected ridge price (f)**: if every facet `G ≠ F` through a nonsimple ridge `T` of `F`
(one with `ε_T > 0`) has `z_G ≤ 2`, then `4 u_F - z_F ≤ R`. In `3 u_F - z_F = ∑_T ε_T`
(`PolytopeSet.finsum_ridgeMoment_ridges`) the ridges with `ε_T ≤ 0` are bounded by the nonnegative
`u` of their receiving node, and a nonsimple `T` received by the node of `G` has
`3 ε_T ≤ 3 u_G + z_G ≤ 3 u_G + 2`, so `ε_T ≤ u_G`. Reindexing along the bijection of (a),
`3 u_F - z_F ≤ ∑_{J ∈ 𝒞} u_J ≤ R - u_F`. -/
theorem four_mul_charge_sub_flagDefect_le_chargeSum (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) {F : Face X}
    (hF : F.rank = 5) (h9 : (extremePoints ℝ (F : Set E)).ncard ≤ 9)
    (hns : ∀ T G : Face X, T.rank = 4 → T ≤ F →
      0 < 2 * ((Nat.card {K : Face (T : Set E) // K.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ (T : Set E)).ncard : ℤ) - 4) →
      G.rank = 5 → T ≤ G → G ≠ F → flagDefect (G : Set E) ≤ 2) :
    4 * charge (F : Set E) - flagDefect (F : Set E) ≤ chargeSum X := by
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have hsum : 3 * charge (F : Set E) - flagDefect (F : Set E) ≤
      ∑ᶠ π ∈ ridgeReceivers F, pairCharge π := by
    refine (hFP.finsum_ridgeMoment_ridges
      (F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF)).symm.le.trans ?_
    refine finsum_ridges_le_finsum_ridgeReceivers hX hfull hc h5 hF h9
      (fun Y ↦ 2 * ((Nat.card {K : Face Y // K.rank = 3} : ℤ) - 4) -
        (((extremePoints ℝ Y).ncard : ℤ) - 4)) _ (fun T hT hT5 ↦ ?_)
      (fun T G hT hTF hTG hGF ↦ ?_)
    · obtain ⟨hb, ha⟩ := tetra_counts hX hT hT5
      simp only [hb, ha]
      norm_num
    · have hu : 0 ≤ charge (G.val : Set E) :=
        (G.val.isFaceOf.polytopeSet hX).charge_nonneg_of_finrank_eq_four
          (G.val.finrank_vectorSpan_of_rank_eq_add_one (k := 4) G.property)
      change _ ≤ charge (G.val : Set E)
      by_cases hpos : 0 < 2 * ((Nat.card {K : Face (T : Set E) // K.rank = 3} : ℤ) - 4) -
          (((extremePoints ℝ (T : Set E)).ncard : ℤ) - 4)
      · have hz := hns T G.val hT hTF hpos G.property hTG hGF
        have hεG := three_mul_ridgeMoment_le_of_le hX G.property hT hTG
        omega
      · omega
  have hu := finsum_ridgeReceivers_add_le hfull hc h5 hX hF (g := pairCharge)
    (pairLift_nonneg hX charge charge_neg fun _ hY h4 ↦ hY.charge_nonneg_of_finrank_eq_four h4)
  change _ + charge (F : Set E) ≤ _ at hu
  simp only [chargeSum]
  omega

/-- **Selected ridge price (g)**: if every node `J ∈ 𝒞` has `z_J ≤ 2` and `v_J ≤ u_J + 1`,
then `∑_T max ε_T b_T ≤ ∑_{J ∈ 𝒞} u_J` over the ridges `T` of `F`. Under these hypotheses
`C_J = max (u_J + ⌊z_J / 3⌋) (v_J - 1) ≤ u_J`, so (d) (`CentralAt.finsum_max_ridgeMoment_le`)
applies termwise. -/
theorem finsum_max_ridgeMoment_le_finsum_pairCharge (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) {F : Face X}
    (hF : F.rank = 5) (h9 : (extremePoints ℝ (F : Set E)).ncard ≤ 9)
    (hC : ∀ π ∈ ridgeReceivers F, pairLift flagDefect flagDefect_neg π ≤ 2 ∧
      pairLift vertexSurplus vertexSurplus_neg π ≤ pairCharge π + 1) :
    ∑ᶠ T : {T : Face (F : Set E) // T.rank = 4},
        max (2 * ((Nat.card {K : Face ((T : Face (F : Set E)) : Set E) // K.rank = 3} : ℤ) -
              4) - (((extremePoints ℝ ((T : Face (F : Set E)) : Set E)).ncard : ℤ) - 4))
          ((Nat.card {K : Face ((T : Face (F : Set E)) : Set E) // K.rank = 3} : ℤ) - 4) ≤
      ∑ᶠ π ∈ ridgeReceivers F, pairCharge π := by
  have := hX.finite_face
  have : Finite (AntipodalPairs X 5) := Quotient.finite _
  refine (finsum_max_ridgeMoment_le hX hfull hc h5 hF h9).trans
    (finsum_mem_le_finsum_mem fun π hπ ↦ ?_)
  obtain ⟨hz, hv⟩ := hC π hπ
  refine (min_le_right _ _).trans (max_le ?_ ?_) <;> omega

/-- **Selected ridge price (g)**, the consumer form: under the hypotheses of (g),
`max (3 u_F - z_F) (2 (u_F + v_F - e_F)) ≤ ∑_{J ∈ 𝒞} u_J`, from the lower bound of
the joint ridge moment bound (`PolytopeSet.max_le_finsum_max_ridgeMoment`) and (g). -/
theorem joint_ridge_moments_le_finsum_pairCharge (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) {F : Face X}
    (hF : F.rank = 5) (h9 : (extremePoints ℝ (F : Set E)).ncard ≤ 9)
    (hC : ∀ π ∈ ridgeReceivers F, pairLift flagDefect flagDefect_neg π ≤ 2 ∧
      pairLift vertexSurplus vertexSurplus_neg π ≤ pairCharge π + 1) :
    max (3 * charge (F : Set E) - flagDefect (F : Set E))
        (2 * (charge (F : Set E) + vertexSurplus (F : Set E) - facetSurplus (F : Set E))) ≤
      ∑ᶠ π ∈ ridgeReceivers F, pairCharge π :=
  ((F.isFaceOf.polytopeSet hX).max_le_finsum_max_ridgeMoment
    (F.finrank_vectorSpan_of_rank_eq_add_one (k := 4) hF)).trans
    (finsum_max_ridgeMoment_le_finsum_pairCharge hX hfull hc h5 hF h9 hC)

end CentralAt

end KalaiD5
