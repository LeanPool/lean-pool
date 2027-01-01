/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.CayleyStrictPairs
public import LeanPool.KalaiD5.LocalGeometry.DifferenceBody
public import LeanPool.KalaiD5.LocalGeometry.FullDifference
public import LeanPool.KalaiD5.LocalGeometry.SignedIntersections
public import LeanPool.KalaiD5.LocalGeometry.StrictPairEdges

/-!
# The edge formula for two full facets

Let `F, G` be full facets of a full-dimensional polytope `Q` centred at `0`, with `G ≠ F` and
`G ≠ -F`, `R = F ∩ G`, `T = F ∩ -G`, `D_R = R - R`, `D_T = T - T`, `D = conv (D_R ∪ D_T)` and
`S = V(D) \ (D_R ∩ D_T)`.

* `CentralAt.natCard_edges_of_isFullFacet_of_isFullFacet`: `f₁(Q) + 2 (f₁(R) + f₁(T)) =
  2 (f₁(F) + f₁(G) + ι)`, where `ι` is the number of antipodal pairs `{z, -z}` with `z ∈ S`.

The proof runs in five steps. Step 0: `R` and `T` are
nonempty (`G ≠ ±F`), `F = conv (R ∪ T)`, and the facet functional `φ_G` is `1` on `R` and `-1` on
`T`. Step 1: `CentralAt.natCard_edges_eq_add_mixed_of_isFullFacet` for `G`; the mixed ordered pairs
`R → T` and `T → R` correspond by `IsStrictlyAntipodal.symm`. Step 2: the ordered pairs inside `R`
and inside `T` are counted by `natCard_isStrictlyAntipodal_convexHull_union`, and their total is
`|S|`. Step 3: `-S = S` and `0 ∉ S`, so `|S| = 2 ι` (`ncard_eq_two_mul_ncard_image_pair_neg`).
Step 4: `CentralAt.natCard_edges_of_isFullFacet` and arithmetic in `ℕ`.

Everything holds in an arbitrary real vector space with `finrank E ≥ 2`; nothing refers to
dimension five.
-/

@[expose] public section

open Set Module
open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

local notation "f[" X ", " k "]" => Nat.card {K : Face X // Face.rank K = k}

/-! ### Helpers -/

/-- A full facet of a full-dimensional polytope is nonempty and proper. -/
private theorem nonempty_ne_of_isFullFacet {Q : Set E} (hfull : FullDim Q) {F : Face Q}
    (hF : IsFullFacet F) (h2 : 2 ≤ finrank ℝ E) : (F : Set E).Nonempty ∧ (F : Set E) ≠ Q := by
  have hne : (F : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff, hF.1]
    omega
  refine ⟨hne, fun h ↦ ?_⟩
  have := hF.1
  rw [Face.rank_eq_finrank_vectorSpan_add_one F hne, h, ← direction_affineSpan, hfull,
    AffineSubspace.direction_top, finrank_top] at this
  omega

/-- Two full facets, one contained in the other, are equal. -/
private theorem eq_of_subset_of_isFullFacet {Q : Set E} (hQ : PolytopeSet Q) {F K : Face Q}
    (hF : IsFullFacet F) (hK : IsFullFacet K) (h : (F : Set E) ⊆ K) : F = K :=
  (show F ≤ K from h).lt_or_eq.resolve_left fun hlt ↦ by
    have := Face.rank_strictMono hQ hlt
    have := hF.1
    have := hK.1
    omega

/-- A point in a strictly antipodal pair of a convex set `A` is a vertex of `A`: `{a} = A^ℓ` is a
face. -/
private theorem IsStrictlyAntipodal.mem_extremePoints_left {A : Set E} {a b : E}
    (hA : Convex ℝ A) (h : IsStrictlyAntipodal A a b) : a ∈ extremePoints ℝ A := by
  obtain ⟨-, ℓ, ha, -⟩ := h
  rw [← isExtreme_singleton, ← ha]
  exact (isFaceOf_argmax hA ℓ).isExtreme

/-- The set of ordered strictly antipodal pairs of `A` with first point in `U` and second in `W`. -/
private def pairsIn (A U W : Set E) : Set (E × E) :=
  {p | p.1 ∈ U ∧ p.2 ∈ W ∧ IsStrictlyAntipodal A p.1 p.2}

/-! ### The edge formula -/

/-- **The edge formula for two full facets**: for full facets `F`, `G` of
a full-dimensional polytope `Q` centred at `0`, with `G ≠ F`, `G ≠ -F` and `finrank E ≥ 2`, and
`R = F ∩ G`, `T = F ∩ -G`,
`f₁(Q) + 2 (f₁(R) + f₁(T)) = 2 (f₁(F) + f₁(G) + ι)`, where `ι` is the number of antipodal pairs
`{z, -z}` of vertices `z` of `D = conv ((R - R) ∪ (T - T))` outside `(R - R) ∩ (T - T)`. -/
theorem CentralAt.natCard_edges_of_isFullFacet_of_isFullFacet {Q : Set E} (hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) {F G : Face Q} (hF : IsFullFacet F)
    (hG : IsFullFacet G) (hGF : G ≠ F) (hGF' : (G : Set E) ≠ -(F : Set E))
    (h2 : 2 ≤ finrank ℝ E) {R T : Set E} (hR : (F : Set E) ∩ G = R)
    (hT : (F : Set E) ∩ -(G : Set E) = T) :
    f[Q, 2] + 2 * (f[R, 2] + f[T, 2]) =
      2 * (f[(F : Set E), 2] + f[(G : Set E), 2] +
        ((fun z : E ↦ ({z, -z} : Set E)) ''
          (extremePoints ℝ (convexHull ℝ ((R - R) ∪ (T - T))) \ ((R - R) ∩ (T - T)))).ncard) := by
  classical
  -- the polytopes involved
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hQ
  have hRpoly : PolytopeSet R := hR ▸ (F.isFaceOf.inter G.isFaceOf).polytopeSet hQ
  have hTpoly : PolytopeSet T := hT ▸ (hc.isFaceOf_inter_neg F G).polytopeSet hQ
  obtain ⟨hGne, hGQ⟩ := nonempty_ne_of_isFullFacet hfull hG h2
  obtain ⟨φ, -, hGφ0⟩ := hQ.exists_dual_eq_level (hc.core_zero hQ hfull) G.isFaceOf hGne hGQ
  have hGφ : (G : Set E) = {x ∈ Q | φ x = 1} := hGφ0
  -- Step 0: `φ = 1` on `R` and `φ = -1` on `T`
  have hφR : ∀ x ∈ R, φ x = 1 := fun x hx ↦ by
    rw [← hR] at hx
    have := hx.2
    rw [hGφ] at this
    exact this.2
  have hφT : ∀ x ∈ T, φ x = -1 := fun x hx ↦ by
    rw [← hT] at hx
    have hx2 : -x ∈ (G : Set E) := by simpa using hx.2
    rw [hGφ] at hx2
    have := hx2.2
    rw [map_neg] at this
    linarith
  -- the vertices of `F` lie in `R ∪ T`
  have hVF : extremePoints ℝ (F : Set E) ⊆ R ∪ T := by
    rw [hc.extremePoints_eq_union_of_isFullFacet F hG, ← hR, ← hT]
    exact union_subset_union extremePoints_subset extremePoints_subset
  have hFhull := hFpoly.convexHull_extremePoints
  -- `R` and `T` are nonempty, by `G ≠ F` and `G ≠ -F`
  obtain ⟨negG, hnegG⟩ : ∃ K : Face Q, (K : Set E) = -(G : Set E) :=
    ⟨⟨_, hc.isFaceOf_neg G.isFaceOf⟩, rfl⟩
  have hnegfull : IsFullFacet negG := by
    refine ⟨(Face.rank_eq_of_coe_eq_neg (F := G) (G := negG) hnegG).trans hG.1, ?_⟩
    intro x hx
    rcases hG.2 hx with h | h
    · exact Or.inr (by rw [hnegG]; simpa using h)
    · exact Or.inl (by rw [hnegG]; simpa using h)
  have hRne : R.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro hRe
    refine hGF' ?_
    have hsub : (F : Set E) ⊆ negG := by
      rw [← hFhull]
      refine convexHull_min (fun x hx ↦ ?_) negG.isFaceOf.convex
      rcases hVF hx with h | h
      · rw [hRe] at h
        exact h.elim
      · rw [← hT] at h
        rw [hnegG]
        exact h.2
    have := congrArg (fun K : Face Q ↦ (K : Set E)) (eq_of_subset_of_isFullFacet hQ hF hnegfull
      hsub)
    simp only [hnegG] at this
    rw [this, neg_neg]
  have hTne : T.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro hTe
    refine hGF ?_
    have hsub : (F : Set E) ⊆ G := by
      rw [← hFhull]
      refine convexHull_min (fun x hx ↦ ?_) G.isFaceOf.convex
      rcases hVF hx with h | h
      · rw [← hR] at h
        exact h.2
      · rw [hTe] at h
        exact h.elim
    exact (eq_of_subset_of_isFullFacet hQ hF hG hsub).symm
  -- `F = conv (R ∪ T)`
  have hFeq : (F : Set E) = convexHull ℝ (R ∪ T) :=
    Subset.antisymm
      (hFhull.symm.subset.trans (convexHull_mono hVF))
      (convexHull_min (union_subset (hR ▸ inter_subset_left) (hT ▸ inter_subset_left))
        hFpoly.convex)
  have hdisjRT : Disjoint R T := hR ▸ hT ▸ hc.disjoint_inter_inter_neg F hGQ
  -- the pairs of `F`, split by the position of the two points
  have hPifin : {p : E × E | IsStrictlyAntipodal (F : Set E) p.1 p.2}.Finite :=
    (hFpoly.extremePoints_finite.prod hFpoly.extremePoints_finite).subset fun p hp ↦
      ⟨hp.mem_extremePoints_left hFpoly.convex, hp.symm.mem_extremePoints_left hFpoly.convex⟩
  have hmemF : ∀ {a b : E}, IsStrictlyAntipodal (F : Set E) a b → a ∈ R ∪ T :=
    fun h ↦ hVF (h.mem_extremePoints_left hFpoly.convex)
  have hsub : ∀ U W : Set E, (pairsIn (F : Set E) U W).Finite := fun U W ↦
    hPifin.subset fun p hp ↦ hp.2.2
  have hsplit : {p : E × E | IsStrictlyAntipodal (F : Set E) p.1 p.2} =
      (pairsIn F R R ∪ pairsIn F R T) ∪ (pairsIn F T R ∪ pairsIn F T T) := by
    ext p
    constructor
    · intro hp
      rcases hmemF hp with h1 | h1 <;> rcases hmemF hp.symm with h2 | h2
      · exact Or.inl (Or.inl ⟨h1, h2, hp⟩)
      · exact Or.inl (Or.inr ⟨h1, h2, hp⟩)
      · exact Or.inr (Or.inl ⟨h1, h2, hp⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, hp⟩)
    · rintro ((h | h) | (h | h)) <;> exact h.2.2
  have hdisj1 : Disjoint (pairsIn (F : Set E) R R) (pairsIn F R T) :=
    Set.disjoint_left.2 fun p hp hp' ↦ Set.disjoint_left.1 hdisjRT hp.2.1 hp'.2.1
  have hdisj2 : Disjoint (pairsIn (F : Set E) T R) (pairsIn F T T) :=
    Set.disjoint_left.2 fun p hp hp' ↦ Set.disjoint_left.1 hdisjRT hp.2.1 hp'.2.1
  have hdisj3 : Disjoint (pairsIn (F : Set E) R R ∪ pairsIn F R T)
      (pairsIn F T R ∪ pairsIn F T T) :=
    Set.disjoint_left.2 fun p hp hp' ↦ by
      have h1 : p.1 ∈ R := by rcases hp with hp | hp <;> exact hp.1
      have h2 : p.1 ∈ T := by rcases hp' with hp' | hp' <;> exact hp'.1
      exact Set.disjoint_left.1 hdisjRT h1 h2
  have hPicard : Nat.card {p : E × E // IsStrictlyAntipodal (F : Set E) p.1 p.2} =
      (pairsIn (F : Set E) R R).ncard + (pairsIn F R T).ncard + (pairsIn F T R).ncard +
        (pairsIn F T T).ncard := by
    have : Nat.card {p : E × E // IsStrictlyAntipodal (F : Set E) p.1 p.2} =
        {p : E × E | IsStrictlyAntipodal (F : Set E) p.1 p.2}.ncard :=
      Nat.card_coe_set_eq {p : E × E | IsStrictlyAntipodal (F : Set E) p.1 p.2}
    rw [this, hsplit, Set.ncard_union_eq hdisj3 ((hsub _ _).union (hsub _ _))
      ((hsub _ _).union (hsub _ _)), Set.ncard_union_eq hdisj1 (hsub _ _) (hsub _ _),
      Set.ncard_union_eq hdisj2 (hsub _ _) (hsub _ _)]
    ring
  -- Step 1: mixed pairs
  have hmixed : f[(G : Set E), 2] = f[R, 2] + f[T, 2] + (pairsIn (F : Set E) R T).ncard := by
    have h := hc.natCard_edges_eq_add_mixed_of_isFullFacet hQ hfull hF h2 G
    rw [hR, hT] at h
    rw [h]
    exact congrArg _ (Nat.card_coe_set_eq (pairsIn (F : Set E) R T))
  have hswap : (pairsIn (F : Set E) T R).ncard = (pairsIn (F : Set E) R T).ncard := by
    have himg : pairsIn (F : Set E) R T = Prod.swap '' pairsIn (F : Set E) T R := by
      ext p
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨p.swap, ⟨h2, h1, h3.symm⟩, Prod.swap_swap p⟩
      · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
        exact ⟨h2, h1, h3.symm⟩
    rw [himg, Set.ncard_image_of_injective _ Prod.swap_injective]
  -- Step 2: internal pairs
  have hDpoly : PolytopeSet (convexHull ℝ ((R - R) ∪ (T - T))) := by
    obtain ⟨SA, hSA⟩ := hRpoly.sub hRpoly
    obtain ⟨SB, hSB⟩ := hTpoly.sub hTpoly
    refine ⟨SA ∪ SB, ?_⟩
    rw [hSA, hSB, convexHull_convexHull_union_left, convexHull_convexHull_union_right,
      Finset.coe_union]
  set D := convexHull ℝ ((R - R) ∪ (T - T)) with hD
  have hRR : (pairsIn (F : Set E) R R).ncard = (extremePoints ℝ D \ (T - T)).ncard := by
    have h := natCard_isStrictlyAntipodal_convexHull_union hRpoly hTpoly hTne
      (ψ := φ) (a := 1) (b := -1) (by norm_num) hφR hφT
    rw [← hFeq] at h
    rw [← h]
    exact (Nat.card_coe_set_eq (pairsIn (F : Set E) R R)).symm
  have hTT : (pairsIn (F : Set E) T T).ncard = (extremePoints ℝ D \ (R - R)).ncard := by
    have h := natCard_isStrictlyAntipodal_convexHull_union hTpoly hRpoly hRne
      (ψ := φ) (a := -1) (b := 1) (by norm_num) hφT hφR
    rw [Set.union_comm T R, Set.union_comm (T - T) (R - R), ← hFeq] at h
    rw [← h]
    exact (Nat.card_coe_set_eq (pairsIn (F : Set E) T T)).symm
  -- Step 3: the factor two
  have hVfin : (extremePoints ℝ D).Finite := hDpoly.extremePoints_finite
  have hVsub : extremePoints ℝ D ⊆ (R - R) ∪ (T - T) := extremePoints_convexHull_subset
  set S := extremePoints ℝ D \ ((R - R) ∩ (T - T)) with hS
  have hSsum : (extremePoints ℝ D \ (T - T)).ncard + (extremePoints ℝ D \ (R - R)).ncard =
      S.ncard := by
    rw [← Set.ncard_union_eq (Set.disjoint_left.2 fun z hz hz' ↦ ?_)
      (hVfin.subset sdiff_subset) (hVfin.subset sdiff_subset)]
    · congr 1
      ext z
      simp only [hS, mem_union, mem_sdiff, mem_inter_iff]
      tauto
    · rcases hVsub hz.1 with h | h
      · exact hz'.2 h
      · exact hz.2 h
  obtain ⟨r, hr⟩ := hRne
  obtain ⟨t, ht⟩ := hTne
  have h0R : (0 : E) ∈ R - R := ⟨r, hr, r, hr, sub_self r⟩
  have h0T : (0 : E) ∈ T - T := ⟨t, ht, t, ht, sub_self t⟩
  have hcR := centralAt_zero_sub_self R
  have hcT := centralAt_zero_sub_self T
  have hcD : CentralAt 0 D := by
    have hneg : -D = D := by
      rw [hD, ← convexHull_neg, union_neg, hcR.neg_eq, hcT.neg_eq]
    intro x hx
    have : -x ∈ D := hneg ▸ neg_mem_neg.2 hx
    simpa [AffineEquiv.pointReflection_apply, Equiv.pointReflection_apply] using this
  have hSpair := ncard_eq_two_mul_ncard_image_pair_neg (S := S) (hVfin.subset fun _ h ↦ h.1)
    (fun z hz ↦ ⟨hcD.neg_extremePoints ▸ neg_mem_neg.2 hz.1, fun h ↦ hz.2 (by
      simpa using And.intro (hcR.neg_mem h.1) (hcT.neg_mem h.2))⟩)
    (fun h ↦ h.2 ⟨h0R, h0T⟩)
  -- Step 4
  have hedges := hc.natCard_edges_of_isFullFacet hQ hfull hF h2
  omega

end KalaiD5
