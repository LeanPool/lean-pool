/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.BoundaryBalance
public import LeanPool.KalaiD5.Counting.FigureEdge
public import LeanPool.KalaiD5.Geometry.FaceInterval
public import LeanPool.KalaiD5.LocalGeometry.IncidenceLabels

/-!
# The exterior cycle rank and the corner balance at a vertex of a facet

For a polytope `X`, a face `R` and a vertex `w` of `R`:
* `exteriorCycleRank X R w` is C's `η_{wR}`: the faces of rank `3` (`2`-faces) of `X` meeting `R`
  exactly in `{w}`, minus the faces of rank `2` (edges) meeting `R` exactly in `{w}`, plus one.
* `PolytopeSet.exteriorCycleRank_nonneg`: `η_{wR} ≥ 0`, with no dimension or rank hypothesis.
* `PolytopeSet.facetExcess_eq_add_exteriorCycleRank`: the corner balance
  `β_w = c_{wR} + ∑_{K ⊆ R, w ∈ K} δ_K + η_{wR}` at a vertex `w` of a facet `R` of a four-polytope.

Route. The vertex figure `Y` at `w` is the interval `[{w}, X]` of
`PolytopeSet.exists_orderIso_Icc`, with `Ψ` lowering ranks by one, and `C = Ψ R`. For a face `H ∋ w`
of `X`, `H ∩ R` is the meet of `H` and `R` in `[{w}, X]`, so `Ψ (H ∩ R) = Ψ H ∩ C`; and `Ψ {w} = ∅`.
Hence `H ∩ R = {w}` iff `Ψ H` is disjoint from `C` (`inter_eq_iff_disjoint`), and `η_{wR}` is the
cycle rank `η_C` of `C` in `Y`, nonnegative by `ncard_extremePoints_diff_le_natCard_add_one`. If
`X` has dimension `4` and `R` is a facet, then `Y` is a three-polytope with the facet `C`, whose
vertices are the edges of `X` at `w` in `R`; the degree of the vertex of `K` in `Y` is the number of
`2`-faces of `X` through `K` (`natCard_rank_ge_orderIso_Icc`), which is `δ_K + 3`
(`natCard_facets_supset_edge_eq`). The facet balance `natCard_rank_three_sub_four_eq` of `Y` at `C`
is then the corner balance. The vertex-figure construction of `IncidenceLabels.lean` is private
there, so it is restated here.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- **The exterior cycle rank** `η_{wR}`: the number of
faces of rank `3` (the `2`-faces) of `X` meeting `R` exactly in `{w}`, minus the number of faces of
rank `2` (the edges) of `X` meeting `R` exactly in `{w}`, plus one, in `ℤ`. For a vertex `w` of a
face `R` of a polytope `X`, it is the cycle rank of the graph of the vertex figure `X/w` induced on
its vertices outside the face `R/w`. -/
noncomputable def exteriorCycleRank (X R : Set E) (w : E) : ℤ :=
  (Nat.card {T : Face X // T.rank = 3 ∧ (T : Set E) ∩ R = {w}} : ℤ) -
    Nat.card {K : Face X // K.rank = 2 ∧ (K : Set E) ∩ R = {w}} + 1

namespace PolytopeSet

variable {w : E}

/-! ### Transport along a face interval -/

/-- Faces of `X` of rank `k + rk F` in `[F, G]` with a property `P` correspond to faces of `Y` of
rank `k` with a property `Q`, along an order isomorphism `Ψ : [F, G] ≃o Face Y` that lowers ranks
by `rk F`, if `P H ↔ Q (Ψ H)`. -/
private def iccRankEquiv {Y : Set E} {F G : Face X} (Ψ : Set.Icc F G ≃o Face Y)
    (hΨ : ∀ H : Set.Icc F G, (Ψ H).rank + F.rank = (H : Face X).rank) (k : ℕ)
    (P : Face X → Prop) (Q : Face Y → Prop) (hPQ : ∀ H : Set.Icc F G, P H ↔ Q (Ψ H)) :
    {K : Face X // K.rank = k + F.rank ∧ (F ≤ K ∧ K ≤ G) ∧ P K} ≃
      {L : Face Y // L.rank = k ∧ Q L} where
  toFun K := ⟨Ψ ⟨K.val, K.property.2.1⟩, by
      have h1 := hΨ ⟨K.val, K.property.2.1⟩
      have h2 := K.property.1
      change (Ψ ⟨K.val, K.property.2.1⟩).rank + F.rank = K.val.rank at h1
      omega, (hPQ ⟨K.val, K.property.2.1⟩).1 K.property.2.2⟩
  invFun L := ⟨(Ψ.symm L.val : Face X), by
      have h1 := hΨ (Ψ.symm L.val)
      have h2 := L.property.1
      rw [Ψ.apply_symm_apply] at h1
      omega, (Ψ.symm L.val).property, (hPQ (Ψ.symm L.val)).2
          (by rw [Ψ.apply_symm_apply]; exact L.property.2)⟩
  left_inv K := Subtype.ext (by simp)
  right_inv L := Subtype.ext (Ψ.apply_symm_apply L.val)

/-- Along an order isomorphism `Ψ : [F, G] ≃o Face Y` that lowers ranks by `rk F`, two faces of
the interval meet exactly in `F` iff their images are disjoint: `H ∩ H'` is their meet in `[F, G]`,
`Ψ` carries it to the meet `Ψ H ∩ Ψ H'` in `Face Y`, and `Ψ F = ∅` (it has rank `0`). -/
private theorem inter_eq_iff_disjoint {Y : Set E} {F G : Face X} (Ψ : Set.Icc F G ≃o Face Y)
    (hΨ : ∀ H : Set.Icc F G, (Ψ H).rank + F.rank = (H : Face X).rank) (H H' : Set.Icc F G) :
    ((H : Face X) : Set E) ∩ (H' : Face X) = F ↔ Disjoint (Ψ H : Set E) (Ψ H') := by
  let M : Set.Icc F G := ⟨⟨_, H.val.isFaceOf.inter H'.val.isFaceOf⟩,
    subset_inter H.property.1 H'.property.1, inter_subset_left.trans H.property.2⟩
  have hMH : M ≤ H := show ((H : Face X) : Set E) ∩ (H' : Face X) ⊆ (H : Face X) from
    inter_subset_left
  have hMH' : M ≤ H' := show ((H : Face X) : Set E) ∩ (H' : Face X) ⊆ (H' : Face X) from
    inter_subset_right
  -- `Ψ` carries the meet to the meet
  have hM : (Ψ M : Set E) = (Ψ H : Set E) ∩ (Ψ H' : Set E) := by
    refine subset_antisymm (subset_inter (Ψ.monotone hMH) (Ψ.monotone hMH')) ?_
    let N : Face Y := ⟨_, (Ψ H).isFaceOf.inter (Ψ H').isFaceOf⟩
    have h1 : Ψ.symm N ≤ H := Ψ.symm_apply_le.2 (show (N : Set E) ⊆ Ψ H from inter_subset_left)
    have h2 : Ψ.symm N ≤ H' := Ψ.symm_apply_le.2 (show (N : Set E) ⊆ Ψ H' from inter_subset_right)
    have h3 : Ψ.symm N ≤ M := show ((Ψ.symm N : Face X) : Set E) ⊆ (H : Face X) ∩ (H' : Face X)
      from subset_inter h1 h2
    exact Ψ.symm_apply_le.1 h3
  let bot : Set.Icc F G := ⟨F, le_rfl, H.property.1.trans H.property.2⟩
  have hbot : (Ψ bot : Set E) = ∅ := by
    have h := hΨ bot
    change (Ψ bot).rank + F.rank = F.rank at h
    exact (Face.rank_eq_zero_iff _).1 (by omega)
  rw [Set.disjoint_iff_inter_eq_empty, ← hM]
  constructor
  · intro h
    have : M = bot := Subtype.ext (SetLike.coe_injective h)
    rw [this, hbot]
  · intro h
    have hle : M ≤ bot := Ψ.le_iff_le.1 (show (Ψ M : Set E) ⊆ Ψ bot by rw [h]; exact empty_subset _)
    exact subset_antisymm hle (subset_inter H.property.1 H'.property.1)

/-- The vertices `x` of a polytope `Z` with a property `p` correspond to the faces `{x}` of rank `1`
all of whose points have the property `p`. -/
private noncomputable def singletonFaceEquiv {Z : Set E} (hZ : PolytopeSet Z) (p : E → Prop) :
    {x : E // x ∈ extremePoints ℝ Z ∧ p x} ≃
      {L : Face Z // L.rank = 1 ∧ ∀ y ∈ (L : Set E), p y} :=
  Equiv.ofBijective
    (fun x ↦ ⟨⟨{x.val}, convex_singleton _, isExtreme_singleton.2 x.property.1⟩,
      (Face.rank_eq_one_iff hZ _).2 ⟨x.val, x.property.1, rfl⟩,
      fun y hy ↦ (mem_singleton_iff.1 hy) ▸ x.property.2⟩)
    ⟨fun x x' h ↦ Subtype.ext (singleton_eq_singleton_iff.1
        (congrArg (fun L : {L : Face Z // L.rank = 1 ∧ ∀ y ∈ (L : Set E), p y} ↦
          (L.val : Set E)) h)),
      fun L ↦ by
        obtain ⟨v, hv, hL⟩ := (Face.rank_eq_one_iff hZ L.val).1 L.property.1
        exact ⟨⟨v, hv, L.property.2 v (hL ▸ rfl)⟩, Subtype.ext (SetLike.coe_injective hL.symm)⟩⟩

/-- A vertex of a face `R` of `X` is a vertex of `X`. -/
private theorem mem_extremePoints_of_face (R : Face X) (hw : w ∈ extremePoints ℝ (R : Set E)) :
    w ∈ extremePoints ℝ X := by
  have h : extremePoints ℝ (R : Set E) = (R : Set E) ∩ extremePoints ℝ X :=
    R.isFaceOf.extremePoints_eq
  rw [h] at hw
  exact hw.2

/-! ### The exterior cycle rank in the vertex figure -/

/-- **`η_{wR}` in the vertex figure**: if `Ψ : [{w}, X] ≃o Face Y` lowers ranks by one and `R ∋ w`,
then `exteriorCycleRank X R w` is the cycle rank `b - q + 1` of `C = Ψ R` in `Y`, with `b` the
number of edges of `Y` disjoint from `C` and `q` the number of vertices of `Y` outside `C`. -/
private theorem exteriorCycleRank_eq {Y : Set E} (hY : PolytopeSet Y) {F G R : Face X}
    (hF : (F : Set E) = {w}) (hG : (G : Set E) = X) (hFR : F ≤ R) (hRG : R ≤ G)
    (Ψ : Set.Icc F G ≃o Face Y)
    (hΨ : ∀ H : Set.Icc F G, (Ψ H).rank + F.rank = (H : Face X).rank) :
    exteriorCycleRank X R w =
      (Nat.card {L : Face Y // L.rank = 2 ∧ Disjoint (L : Set E) (Ψ ⟨R, hFR, hRG⟩ : Set E)} : ℤ) -
        ((extremePoints ℝ Y) \ (Ψ ⟨R, hFR, hRG⟩ : Set E)).ncard + 1 := by
  have hF1 := Face.rank_eq_one_of_coe_eq_singleton _ hF
  set C : Face Y := Ψ ⟨R, hFR, hRG⟩
  -- a face meets `R` exactly in `{w}` iff it lies in `[{w}, X]` and meets `R` exactly in `F`
  have hiff : ∀ (k : ℕ) (T : Face X), T.rank = k + 1 ∧ (T : Set E) ∩ R = {w} ↔
      T.rank = k + F.rank ∧ (F ≤ T ∧ T ≤ G) ∧ (T : Set E) ∩ R = F := fun k T ↦ by
    rw [hF1, hF]
    refine ⟨fun h ↦ ⟨h.1, ⟨?_, ?_⟩, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
    · have hwT : w ∈ (T : Set E) ∩ R := by
        rw [h.2]
        exact mem_singleton w
      change (F : Set E) ⊆ T
      rw [hF, singleton_subset_iff]
      exact hwT.1
    · change (T : Set E) ⊆ G
      rw [hG]
      exact T.isFaceOf.isExtreme.subset
  have hPQ : ∀ H : Set.Icc F G, ((H : Face X) : Set E) ∩ R = F ↔ Disjoint (Ψ H : Set E) C :=
    fun H ↦ inter_eq_iff_disjoint Ψ hΨ H ⟨R, hFR, hRG⟩
  have h3 : Nat.card {T : Face X // T.rank = 3 ∧ (T : Set E) ∩ R = {w}} =
      Nat.card {L : Face Y // L.rank = 2 ∧ Disjoint (L : Set E) C} :=
    Nat.card_congr ((Equiv.subtypeEquivRight (hiff 2)).trans
      (iccRankEquiv Ψ hΨ 2 _ (fun L : Face Y ↦ Disjoint (L : Set E) C) hPQ))
  have h2 : Nat.card {K : Face X // K.rank = 2 ∧ (K : Set E) ∩ R = {w}} =
      ((extremePoints ℝ Y) \ (C : Set E)).ncard := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_congr ((Equiv.subtypeEquivRight (hiff 1)).trans
      ((iccRankEquiv Ψ hΨ 1 _ (fun L : Face Y ↦ Disjoint (L : Set E) C) hPQ).trans
        ((Equiv.subtypeEquivRight fun L ↦ and_congr_right fun _ ↦ Set.disjoint_left).trans
          (singletonFaceEquiv hY (fun y ↦ y ∉ (C : Set E))).symm)))
  rw [exteriorCycleRank, h3, h2]

/-! ### The vertices of `R/w` -/

/-- **The vertices of the facet `C = Ψ R` of the vertex figure** are the edges `K ∋ w` of `X` in
`R`: an equivalence sending `K` to the vertex `x` with `{x} = Ψ K`. -/
private theorem exists_extremePoints_equiv {Y : Set E} (hY : PolytopeSet Y) {F G R : Face X}
    (hF : (F : Set E) = {w}) (hG : (G : Set E) = X) (hFR : F ≤ R) (hRG : R ≤ G)
    (Ψ : Set.Icc F G ≃o Face Y)
    (hΨ : ∀ H : Set.Icc F G, (Ψ H).rank + F.rank = (H : Face X).rank) :
    ∃ Φ : {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E) ∧ (K : Set E) ⊆ R} ≃
        extremePoints ℝ (Ψ ⟨R, hFR, hRG⟩ : Set E),
      ∀ K, ∃ hK : K.val ∈ Set.Icc F G, ({(Φ K).val} : Set E) = Ψ ⟨K.val, hK⟩ := by
  have hF1 := Face.rank_eq_one_of_coe_eq_singleton _ hF
  set C : Face Y := Ψ ⟨R, hFR, hRG⟩
  have hiff : ∀ K : Face X, K.rank = 2 ∧ w ∈ (K : Set E) ∧ (K : Set E) ⊆ R ↔
      K.rank = 1 + F.rank ∧ (F ≤ K ∧ K ≤ G) ∧ K ≤ R := fun K ↦ by
    have hFK : F ≤ K ↔ w ∈ (K : Set E) :=
      show (F : Set E) ⊆ K ↔ w ∈ (K : Set E) by rw [hF, singleton_subset_iff]
    have hKG : K ≤ G := show (K : Set E) ⊆ G by
      rw [hG]
      exact K.isFaceOf.isExtreme.subset
    rw [hF1, hFK]
    exact ⟨fun h ↦ ⟨h.1, ⟨h.2.1, hKG⟩, h.2.2⟩, fun h ↦ ⟨h.1, h.2.1.1, h.2.2⟩⟩
  have hPQ : ∀ H : Set.Icc F G, (H : Face X) ≤ R ↔ ∀ y ∈ (Ψ H : Set E), y ∈ (C : Set E) :=
    fun H ↦ (Ψ.le_iff_le (y := ⟨R, hFR, hRG⟩)).symm
  have hCV : extremePoints ℝ (C : Set E) = (C : Set E) ∩ extremePoints ℝ Y :=
    C.isFaceOf.extremePoints_eq
  have hV : ∀ x : E, x ∈ extremePoints ℝ Y ∧ x ∈ (C : Set E) ↔
      x ∈ extremePoints ℝ (C : Set E) := fun x ↦ by
    rw [hCV]
    exact and_comm
  let e := iccRankEquiv Ψ hΨ 1 (fun K : Face X ↦ K ≤ R)
    (fun L : Face Y ↦ ∀ y ∈ (L : Set E), y ∈ (C : Set E)) hPQ
  let s := singletonFaceEquiv hY (fun y ↦ y ∈ (C : Set E))
  refine ⟨(Equiv.subtypeEquivRight hiff).trans (e.trans (s.symm.trans
    (Equiv.subtypeEquivRight hV))), fun K ↦ ⟨((hiff K.val).1 K.property).2.1, ?_⟩⟩
  exact congrArg (fun L : {L : Face Y // L.rank = 1 ∧ ∀ y ∈ (L : Set E), y ∈ (C : Set E)} ↦
    (L.val : Set E)) (s.apply_symm_apply (e ⟨K.val, (hiff K.val).1 K.property⟩))

/-! ### Main results -/

/-- **Part (a), sign**: the exterior cycle rank is nonnegative,
`η_{wR} ≥ 0`, for every vertex `w` of a face `R` of a polytope `X` (no dimension or rank
hypothesis). In the vertex figure `Y` at `w` it is the cycle rank of the graph induced on the
vertices outside the face `Ψ R`, which is connected
(`ncard_extremePoints_diff_le_natCard_add_one`). -/
theorem exteriorCycleRank_nonneg (hX : PolytopeSet X) {R : Face X} {w : E}
    (hw : w ∈ extremePoints ℝ (R : Set E)) : 0 ≤ exteriorCycleRank X R w := by
  have hwR : w ∈ (R : Set E) := extremePoints_subset hw
  have hwX : w ∈ extremePoints ℝ X := mem_extremePoints_of_face R hw
  let top : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  let vf : Face X := ⟨{w}, convex_singleton _, isExtreme_singleton.2 hwX⟩
  have hFR : vf ≤ R := singleton_subset_iff.2 hwR
  have hRG : R ≤ top := R.isFaceOf.isExtreme.subset
  obtain ⟨Y, hY, Ψ, hΨ⟩ := hX.exists_orderIso_Icc (hFR.trans hRG)
  rw [exteriorCycleRank_eq hY rfl rfl hFR hRG Ψ hΨ]
  have h := hY.ncard_extremePoints_diff_le_natCard_add_one (Ψ ⟨R, hFR, hRG⟩)
  have h' : (((extremePoints ℝ Y) \ (Ψ ⟨R, hFR, hRG⟩ : Set E)).ncard : ℤ) ≤
      Nat.card {L : Face Y // L.rank = 2 ∧ Disjoint (L : Set E) (Ψ ⟨R, hFR, hRG⟩ : Set E)} + 1 := by
    exact_mod_cast h
  linarith

/-- **Part (a), the corner balance**: for a vertex `w` of a facet
`R` (a face of rank `4`) of a four-polytope `X`,
`β_w = c_{wR} + ∑_{K ⊆ R, w ∈ K} δ_K + η_{wR}`, where `c_{wR} = deg_R(w) - 3` with `deg_R(w)` the
number of edges of `X` at `w` lying in `R`, the sum runs over these edges, and `η_{wR}` is the
exterior cycle rank. It is the facet balance `natCard_rank_three_sub_four_eq` of the vertex figure
`Y` at its facet `Ψ R`. -/
theorem facetExcess_eq_add_exteriorCycleRank (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {R : Face X} (hR : R.rank = 4) {w : E}
    (hw : w ∈ extremePoints ℝ (R : Set E)) :
    facetExcess X w =
      ((Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E) ∧ (K : Set E) ⊆ R} : ℤ) - 3) +
        ∑ᶠ K : {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E) ∧ (K : Set E) ⊆ R},
          edgeDefect X (K.val : Set E) +
        exteriorCycleRank X R w := by
  have hwR : w ∈ (R : Set E) := extremePoints_subset hw
  have hwX : w ∈ extremePoints ℝ X := mem_extremePoints_of_face R hw
  let top : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  let vf : Face X := ⟨{w}, convex_singleton _, isExtreme_singleton.2 hwX⟩
  have hvf1 : vf.rank = 1 := Face.rank_eq_one_of_coe_eq_singleton _ rfl
  have hFR : vf ≤ R := singleton_subset_iff.2 hwR
  have hRG : R ≤ top := R.isFaceOf.isExtreme.subset
  obtain ⟨Y, hY, Ψ, hΨ⟩ := hX.exists_orderIso_Icc (hFR.trans hRG)
  set C : Face Y := Ψ ⟨R, hFR, hRG⟩ with hCdef
  -- `Y` is a three-polytope and `C` is a facet of `Y`
  have hC : C.rank = 3 := by
    have h := hΨ ⟨R, hFR, hRG⟩
    change C.rank + vf.rank = R.rank at h
    omega
  have hY3 : finrank ℝ (vectorSpan ℝ Y) = 3 := by
    have htop : top.rank = 4 + 1 := by
      rw [← h4]
      exact Face.rank_eq_finrank_vectorSpan_add_one top ⟨w, extremePoints_subset hwX⟩
    have h := hΨ ⟨top, hFR.trans hRG, le_rfl⟩
    change (Ψ ⟨top, hFR.trans hRG, le_rfl⟩).rank + vf.rank = top.rank at h
    have hle : Ψ.symm ⟨Y, IsFaceOf.self hY.convex⟩ ≤ ⟨top, hFR.trans hRG, le_rfl⟩ :=
      (Ψ.symm ⟨Y, IsFaceOf.self hY.convex⟩).property.2
    have hYtop : ((Ψ ⟨top, hFR.trans hRG, le_rfl⟩ : Face Y) : Set E) = Y :=
      subset_antisymm (Ψ ⟨top, hFR.trans hRG, le_rfl⟩).isFaceOf.isExtreme.subset
        (Ψ.symm_apply_le.1 hle)
    have := Face.finrank_vectorSpan_of_rank_eq_add_one (Ψ ⟨top, hFR.trans hRG, le_rfl⟩)
      (k := 3) (by omega)
    rwa [hYtop] at this
  have key := hY.natCard_rank_three_sub_four_eq hY3 C hC
  -- `f_2(Y) = β_w + 4`
  have hf2 : Nat.card {G : Face Y // G.rank = 3} =
      Nat.card {G : Face X // G.rank = 4 ∧ w ∈ (G : Set E)} := by
    refine (Nat.card_congr ((Equiv.subtypeEquivRight fun G ↦ ?_).trans
      ((iccRankEquiv Ψ hΨ 3 (fun _ ↦ True) (fun _ ↦ True) fun _ ↦ Iff.rfl).trans
        (Equiv.subtypeEquivRight fun _ ↦ Iff.of_eq (and_true _))))).symm
    rw [hvf1]
    exact ⟨fun h ↦ ⟨h.1, ⟨singleton_subset_iff.2 h.2, G.isFaceOf.isExtreme.subset⟩, trivial⟩,
      fun h ↦ ⟨h.1, singleton_subset_iff.1 h.2.1.1⟩⟩
  -- `η_C = η_{wR}`
  have hη := exteriorCycleRank_eq hY rfl rfl hFR hRG Ψ hΨ
  -- the vertices of `C` are the edges at `w` in `R`, with degrees `δ_K + 3`
  obtain ⟨Φ, hΦ⟩ := exists_extremePoints_equiv hY (w := w) rfl rfl hFR hRG Ψ hΨ
  have hf0 : ((extremePoints ℝ (C : Set E)).ncard : ℤ) =
      Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E) ∧ (K : Set E) ⊆ R} := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr Φ.symm]
  have hdeg : ∀ K : {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E) ∧ (K : Set E) ⊆ R},
      (Nat.card {G : Face Y // G.rank = 2 ∧ (Φ K).val ∈ (G : Set E)} : ℤ) - 3 =
        edgeDefect X (K.val : Set E) := fun K ↦ by
    obtain ⟨hK, hKs⟩ := hΦ K
    have h := natCard_rank_ge_orderIso_Icc Ψ hΨ ⟨K.val, hK⟩ 2
    rw [hvf1] at h
    have h1 : Nat.card {G : Face Y // G.rank = 2 ∧ (Φ K).val ∈ (G : Set E)} =
        Nat.card {G : Face X // G.rank = 3 ∧ (K.val : Set E) ⊆ G} := by
      refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun G ↦ ?_))
        (h.trans (Nat.card_congr (Equiv.subtypeEquivRight fun G ↦ ?_)))
      · rw [← singleton_subset_iff, hKs]
        rfl
      · exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, G.isFaceOf.isExtreme.subset⟩⟩
    obtain ⟨a, -, b, -, -, hKab⟩ := (Face.rank_eq_two_iff hX K.val).1 K.property.1
    have hab : IsEdge X a b := ⟨K.val, K.property.1, hKab⟩
    rw [h1, edgeDefect, hKab, hX.natCard_facets_supset_edge_eq h4 hab]
  have hsum : ∑ᶠ x ∈ extremePoints ℝ (C : Set E),
      ((Nat.card {G : Face Y // G.rank = 2 ∧ x ∈ (G : Set E)} : ℤ) - 3) =
        ∑ᶠ K : {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E) ∧ (K : Set E) ⊆ R},
          edgeDefect X (K.val : Set E) := by
    rw [← finsum_set_coe_eq_finsum_mem, ← finsum_comp_equiv Φ]
    exact finsum_congr hdeg
  rw [facetExcess, ← hf2, hη, hf0.symm, ← hsum]
  linarith

end PolytopeSet

end KalaiD5
