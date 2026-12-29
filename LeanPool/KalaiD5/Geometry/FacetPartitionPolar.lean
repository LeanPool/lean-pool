/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FewFacets
public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv
public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.Counting.FlagTransport

/-!
# Facets through a simple vertex, by polarity

This is the polar step in the proof of the `d + 2` facet bound: a triple containing an edge is the
complement of a ridge, and exactly two facets contain that ridge.

* `PolytopeSet.ncard_extremePoints_mem_facets_ne`: let `v` be a vertex of a polytope `X` of
  dimension `d = k + 2` that lies in exactly `d` facets, and let `F₀` be a facet through `v`.
  Exactly two vertices of `X`, namely `v` and one more, lie in every facet through `v` other than
  `F₀`.

The proof is the dual of "a ridge of a simplicial polytope lies in exactly two facets".
* Polar side (`natCard_facets_supset_diff`): in a polytope `K` of dimension `k + 2`, a facet `P`
  with `k + 2` vertices is a simplex. A facet `R` of `P` avoiding a vertex `a` of `P`
  (`PolytopeSet.exists_facet_notMem`) has `rk R = k + 1` vertices
  (`PolytopeSet.ncard_extremePoints_face_eq_rank`), so its vertices are those of `P` other than
  `a`. It is a ridge of `K`, so it lies in exactly two facets
  (`PolytopeSet.natCard_facets_ge_ridge`), and a facet contains `R` iff it contains these vertices.
* Transfer (`ncard_extremePoints_mem_facets_ne_of_antiEquiv`): an order isomorphism
  `Face X ≃o (Face K)ᵒᵈ` with `rk G + rk G^◇ = d + 1` exchanges vertices and facets and reverses
  inclusion.
* Construction: intrinsic coordinates (`PolytopeSet.exists_injective_fullDim_preimage`), a core
  point (`PolytopeSet.exists_core`) and `polarFaceEquiv` with `rank_add_rank_polarFaceEquiv`.

Everything here is general polyhedral geometry; no finite-dimensionality of `E` is assumed.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

section Helpers

variable {X : Set E}

/-- Faces of rank `1` with a property `p` correspond to the vertices `x` with a property `q`,
whenever `p {x} ↔ q x`. -/
private theorem natCard_rank_one_eq_ncard (hX : PolytopeSet X) (p : Face X → Prop) (q : E → Prop)
    (hpq : ∀ x (hx : x ∈ extremePoints ℝ X), p (Face.ofExtremePoint hx) ↔ q x) :
    Nat.card {B : Face X // B.rank = 1 ∧ p B} = {x ∈ extremePoints ℝ X | q x}.ncard := by
  rw [← Nat.card_coe_set_eq]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun x ↦ ⟨Face.ofExtremePoint x.property.1,
    Face.rank_ofExtremePoint x.property.1, (hpq x.val x.property.1).2 x.property.2⟩)
    ⟨fun x y h ↦ ?_, fun B ↦ ?_⟩)
  · have := congrArg (fun B : {B : Face X // B.rank = 1 ∧ p B} ↦ ((B.val : Face X) : Set E)) h
    exact Subtype.ext (singleton_eq_singleton_iff.1 this)
  · obtain ⟨x, hx, hB⟩ := (Face.rank_eq_one_iff hX B.val).1 B.property.1
    have hBeq : Face.ofExtremePoint hx = B.val := SetLike.coe_injective hB.symm
    exact ⟨⟨x, hx, (hpq x hx).1 (hBeq ▸ B.property.2)⟩, Subtype.ext hBeq⟩

/-- The faces of two equal sets. -/
private def faceCongr {P Q : Set E} (h : P = Q) : Face P ≃o Face Q where
  toFun G := ⟨G, h ▸ G.isFaceOf⟩
  invFun G := ⟨G, h ▸ G.isFaceOf⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Helpers

section Polar

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {K : Set F}

/-- In a polytope `K` of dimension `k + 2`, let the facet `P` have `k + 2` vertices and let `a` be
one of them. Exactly two facets of `K` contain all vertices of `P` other than `a`: a facet `R` of
the simplex `P` avoiding `a` has exactly these vertices, and it is a ridge of `K`. -/
private theorem natCard_facets_supset_diff (hK : PolytopeSet K) {k : ℕ}
    (hd : finrank ℝ (vectorSpan ℝ K) = k + 2) {P : Face K} (hP : P.rank = k + 2)
    (hPv : (extremePoints ℝ (P : Set F)).ncard = k + 2) {a : F}
    (ha : a ∈ extremePoints ℝ (P : Set F)) :
    Nat.card {H : Face K // H.rank = k + 2 ∧ extremePoints ℝ (P : Set F) \ {a} ⊆ H} = 2 := by
  have hPpoly : PolytopeSet (P : Set F) := P.isFaceOf.polytopeSet hK
  have hPd : finrank ℝ (vectorSpan ℝ (P : Set F)) = k + 1 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one P ⟨a, ha.1⟩
    omega
  have hfin := hPpoly.extremePoints_finite
  obtain ⟨R, hR, haR⟩ := hPpoly.exists_facet_notMem ha
  rw [hPd] at hR
  have hRV : extremePoints ℝ (R : Set F) = extremePoints ℝ (P : Set F) \ {a} := by
    have hsub : extremePoints ℝ (R : Set F) ⊆ extremePoints ℝ (P : Set F) \ {a} := by
      have hRe : extremePoints ℝ (R : Set F) = (R : Set F) ∩ extremePoints ℝ (P : Set F) :=
        R.isFaceOf.extremePoints_eq
      rw [hRe]
      rintro x ⟨hxR, hxP⟩
      exact ⟨hxP, fun hxa ↦ haR ((mem_singleton_iff.1 hxa) ▸ hxR)⟩
    refine eq_of_subset_of_ncard_le hsub ?_ (hfin.subset sdiff_subset)
    have h1 := ncard_sdiff_singleton_of_mem ha
    have h2 := hPpoly.ncard_extremePoints_face_eq_rank (by omega) R
    omega
  refine Eq.trans ?_ (hK.natCard_facets_ge_ridge hd (Face.ofFace P R) hR)
  refine Nat.card_congr (Equiv.subtypeEquivRight fun H ↦ ?_)
  have hRconv : convexHull ℝ (extremePoints ℝ (R : Set F)) = R :=
    (R.isFaceOf.polytopeSet hPpoly).convexHull_extremePoints
  constructor
  · rintro ⟨hH, hsub⟩
    refine ⟨?_, hH⟩
    change (R : Set F) ⊆ H
    rw [← hRconv, hRV]
    exact convexHull_min hsub H.isFaceOf.convex
  · rintro ⟨hRH, hH⟩
    refine ⟨hH, ?_⟩
    rw [← hRV]
    exact extremePoints_subset.trans hRH

variable {X : Set E}

/-- Transfer along an order isomorphism `ψ : Face X ≃o (Face K)ᵒᵈ` with `rk G + rk ψ G = k + 3`,
onto a polytope `K` of dimension `k + 2`: if the vertex `v` of `X` lies in exactly `k + 2` facets,
and `F₀` is one of them, exactly two vertices of `X` lie in every facet through `v` other than
`F₀`. The facet `ψ {v}` of `K` has `k + 2` vertices, and the vertices of `X` in question are those
`w` whose facet `ψ {w}` contains the vertices of `ψ {v}` other than `ψ F₀`. -/
private theorem ncard_extremePoints_mem_facets_ne_of_antiEquiv (hX : PolytopeSet X)
    (hK : PolytopeSet K) {k : ℕ} (hd : finrank ℝ (vectorSpan ℝ K) = k + 2)
    (ψ : Face X ≃o (Face K)ᵒᵈ) (hψ : ∀ G, G.rank + (OrderDual.ofDual (ψ G)).rank = k + 3)
    {v : E} (hv : v ∈ extremePoints ℝ X)
    (hs : Nat.card {G : Face X // G.rank = k + 2 ∧ v ∈ (G : Set E)} = k + 2)
    {F₀ : Face X} (hF₀ : F₀.rank = k + 2) (hvF₀ : v ∈ (F₀ : Set E)) :
    {w ∈ extremePoints ℝ X | ∀ G : Face X, G.rank = k + 2 → v ∈ (G : Set E) → G ≠ F₀ →
      w ∈ (G : Set E)}.ncard = 2 := by
  set f : Face X ≃ Face K := ψ.toEquiv.trans OrderDual.ofDual
  have hf : ∀ G, f G = OrderDual.ofDual (ψ G) := fun _ ↦ rfl
  have hle : ∀ G G', f G ≤ f G' ↔ G' ≤ G := fun G G' ↦ by
    rw [hf, hf, OrderDual.ofDual_le_ofDual, ψ.le_iff_le]
  have hr1 : ∀ G, G.rank = 1 ↔ (f G).rank = k + 2 := fun G ↦ by
    have := hψ G
    rw [hf]
    omega
  have hr2 : ∀ G, G.rank = k + 2 ↔ (f G).rank = 1 := fun G ↦ by
    have := hψ G
    rw [hf]
    omega
  have hmem : ∀ x (hx : x ∈ extremePoints ℝ X) (G : Face X), Face.ofExtremePoint hx ≤ G ↔
      x ∈ (G : Set E) := fun x hx G ↦ Face.ofExtremePoint_le_iff hx G
  set V := Face.ofExtremePoint hv
  set P := f V
  have hP : P.rank = k + 2 := (hr1 V).1 (Face.rank_ofExtremePoint hv)
  have hPe : extremePoints ℝ (P : Set F) = (P : Set F) ∩ extremePoints ℝ K :=
    P.isFaceOf.extremePoints_eq
  obtain ⟨a, haK, ha⟩ := (Face.rank_eq_one_iff hK (f F₀)).1 ((hr2 F₀).1 hF₀)
  have haP : a ∈ extremePoints ℝ (P : Set F) := by
    have hF₀P : f F₀ ≤ P := (hle F₀ V).2 ((hmem v hv F₀).2 hvF₀)
    have haF₀ : a ∈ (f F₀ : Set F) := by
      rw [ha]
      exact mem_singleton a
    exact hPe ▸ ⟨hF₀P haF₀, haK⟩
  -- the vertices of `P` are the facets of `X` through `v`
  have hPv : (extremePoints ℝ (P : Set F)).ncard = k + 2 := by
    have h := natCard_rank_one_eq_ncard hK (fun B ↦ B ≤ P) (fun x ↦ x ∈ (P : Set F))
      fun x hx ↦ singleton_subset_iff
    have hset : {x ∈ extremePoints ℝ K | x ∈ (P : Set F)} = extremePoints ℝ (P : Set F) := by
      rw [hPe, inter_comm]
      rfl
    rw [← hset, ← h, ← hs]
    refine Nat.card_congr (f.subtypeEquiv fun G ↦ ?_).symm
    rw [hr2, ← hmem v hv, ← hle]
  -- the vertices of `X` in question are the facets of `K` through `V(P) \ {a}`
  have hW := natCard_rank_one_eq_ncard hX
    (fun W ↦ ∀ G : Face X, G.rank = k + 2 → V ≤ G → G ≠ F₀ → W ≤ G)
    (fun w ↦ ∀ G : Face X, G.rank = k + 2 → v ∈ (G : Set E) → G ≠ F₀ → w ∈ (G : Set E))
    fun x hx ↦ by simp only [hmem, show ∀ G, V ≤ G ↔ v ∈ (G : Set E) from hmem v hv]
  refine hW.symm.trans (Eq.trans ?_ (natCard_facets_supset_diff hK hd hP hPv haP))
  refine Nat.card_congr (f.subtypeEquiv fun W ↦ ?_)
  rw [hr1]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h G hG hVG hGF₀ ↦ ?_⟩
  · obtain ⟨hxP, hxa⟩ := hx
    have hxK : x ∈ extremePoints ℝ K := (hPe ▸ hxP).2
    set B : Face K := Face.ofExtremePoint hxK
    have hB : f (f.symm B) = B := f.apply_symm_apply B
    have hB1 : (f (f.symm B)).rank = 1 := by
      rw [hB]
      exact Face.rank_ofExtremePoint hxK
    have hBP : f (f.symm B) ≤ P := by
      rw [hB]
      exact singleton_subset_iff.2 (hPe ▸ hxP).1
    have hBF₀ : f.symm B ≠ F₀ := fun he ↦ hxa <| by
      have h1 : B = f F₀ := by rw [← he, hB]
      have h2 := congrArg (fun B : Face K ↦ (B : Set F)) h1
      exact singleton_eq_singleton_iff.1 (h2.trans ha)
    have hG := (hle _ _).2 (h (f.symm B) ((hr2 _).2 hB1) ((hle _ _).1 hBP) hBF₀)
    rw [hB] at hG
    exact hG (mem_singleton x)
  · rw [← hle]
    obtain ⟨b, hbK, hb⟩ := (Face.rank_eq_one_iff hK (f G)).1 ((hr2 G).1 hG)
    have hbG : b ∈ (f G : Set F) := by
      rw [hb]
      exact mem_singleton b
    have hbP : b ∈ (P : Set F) := (hle G V).2 hVG hbG
    have hba : b ≠ a := fun hba ↦ hGF₀ (f.injective (SetLike.coe_injective (by rw [hb, ha, hba])))
    have hbW : b ∈ (f W : Set F) := h ⟨hPe ▸ ⟨hbP, hbK⟩, hba⟩
    change (f G : Set F) ⊆ f W
    rw [hb]
    exact singleton_subset_iff.2 hbW

end Polar

namespace PolytopeSet

/-- **Facets through a simple vertex** (the polar step of the `d + 2` facet bound):
let `v` be a vertex of a polytope `X` of dimension `k + 2` lying in exactly `k + 2` facets, and
let `F₀` be a facet through `v`. Exactly two vertices of `X`, namely `v` and the other end of the
edge at `v` leaving `F₀`, lie in every facet through `v` other than `F₀`. Dually, the facet of the
polar dual to `v` is a simplex, and its ridge opposite to the vertex dual to `F₀` lies in exactly
two facets. -/
theorem ncard_extremePoints_mem_facets_ne {X : Set E} {k : ℕ} (hX : PolytopeSet X)
    (hd : finrank ℝ (vectorSpan ℝ X) = k + 2) {v : E} (hv : v ∈ extremePoints ℝ X)
    (hs : Nat.card {G : Face X // G.rank = k + 2 ∧ v ∈ (G : Set E)} = k + 2)
    {F₀ : Face X} (hF₀ : F₀.rank = k + 2) (hvF₀ : v ∈ (F₀ : Set E)) :
    {w ∈ extremePoints ℝ X | ∀ G : Face X, G.rank = k + 2 → v ∈ (G : Set E) → G ≠ F₀ →
      w ∈ (G : Set E)}.ncard = 2 := by
  obtain ⟨T, hT, himage, hY, hfull⟩ := hX.exists_injective_fullDim_preimage ⟨v, hv.1⟩
  have := hX.finiteDimensional_vectorSpan
  obtain ⟨c, -, hc⟩ := hY.exists_core hfull
  set Y := T ⁻¹' X
  -- translate the core point `c` to `0`
  set e₀ : vectorSpan ℝ X ≃ᵃ[ℝ] vectorSpan ℝ X := (AffineEquiv.vaddConst ℝ c).symm
  have hZ : PolytopeSet (e₀ '' Y) := hY.image e₀.toAffineMap
  have h0 : ∀ x, ∃ t : ℝ, 0 < t ∧ t • x ∈ e₀ '' Y := core_image_sub hc
  have hK := hZ.polytopeSet_polar h0
  have hKd : finrank ℝ (vectorSpan ℝ (polar (e₀ '' Y))) = k + 2 := by
    rw [vectorSpan_eq_top_of_core hZ.core_polar, finrank_top, Subspace.dual_finrank_eq, hd]
  set e : Face X ≃o Face (e₀ '' Y) :=
    (faceCongr himage.symm).trans ((Face.mapOfInjective T hT Y).symm.trans
      (Face.mapAffineEquiv e₀))
  have he : ∀ G, (e G).rank = G.rank := fun G ↦ by
    set H := (Face.mapOfInjective T hT Y).symm (faceCongr himage.symm G)
    have h1 : (Face.mapOfInjective T hT Y H).rank = H.rank :=
      Face.rank_image_of_injective T hT H _
    rw [OrderIso.apply_symm_apply] at h1
    exact (Face.rank_mapAffineEquiv e₀ H).trans h1.symm
  have hψ : ∀ G, G.rank + (OrderDual.ofDual ((e.trans (polarFaceEquiv hZ h0)) G)).rank =
      k + 3 := fun G ↦ by
    have := rank_add_rank_polarFaceEquiv hZ h0 (e G)
    rw [he, hd] at this
    exact this
  exact ncard_extremePoints_mem_facets_ne_of_antiEquiv hX hK hKd _ hψ hv hs hF₀ hvF₀

end PolytopeSet

end KalaiD5
