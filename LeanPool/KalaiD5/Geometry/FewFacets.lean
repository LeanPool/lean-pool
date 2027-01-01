/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.SimplexFaces
public import LeanPool.KalaiD5.Geometry.FacetNormals
public import LeanPool.KalaiD5.Geometry.Pyramid

/-!
# Facets at a vertex, the one-missing-facet characterisation of pyramids, and `d + 1` facets

A facet of a polytope `X` is a face of rank `d = Module.finrank ℝ (vectorSpan ℝ X)`.

For a vertex `v` of a polytope `X`:
* `PolytopeSet.finrank_le_natCard_facets_mem`: `v` lies in at least `d`
  facets. The directions of the facets through `v` have codimension one in `W_X`, and meet in `0`
  by `PolytopeSet.eq_zero_of_forall_facet`; so there are at least `d` of them.
* `PolytopeSet.natCard_facets_mem_add_one_le`: `v` lies in at most `q - 1` of the
  `q` facets. Some facet avoids `v`: for `d ≥ 1` take a vertex `w ≠ v` and a facet through `w`
  whose direction misses `v - w`; for `d = 0` the empty face is a facet.
* `PolytopeSet.natCard_facets_mem_add_one_eq_iff`: equality holds iff `X` is a
  geometric pyramid with apex `v` (`IsPyramid X R v`, `KalaiD5.Geometry.Pyramid`).

No hypothesis `1 ≤ d` is needed. For `d = 0`, `X = {v}` and the only rank-`0`
face is `∅` (`Face.rank_eq_zero_iff`), so the count of facets through `v` is `0`, the count of
facets is `1`, equality holds in the second statement, and `IsPyramid {v} ∅ v` holds.

For a nonempty `d`-polytope with `d + 1` facets:

* `PolytopeSet.ncard_extremePoints_of_natCard_facets_eq_add_one` has `d + 1` vertices, by induction
  on `d`: a vertex `v` lies in exactly `d` facets, so `X` is a pyramid over a nonempty `R` of
  dimension `d - 1` with `d` facets, and `V(X) = insert v V(R)` with `v ∉ V(R)`.
* `PolytopeSet.combEquiv_simplexModel_of_natCard_facets` (the combinatorial companion) shows `X` is
  the closed interior of an affine `d`-simplex and has the type of `simplexModel d`, from the
  vertex count and `PolytopeSet.exists_affineSimplex_of_ncard_extremePoints_eq`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

section LinearAlgebra

/-- Intersecting `W` with `s.card` subspaces of `W` of codimension at most one leaves dimension at
least `finrank W - s.card`. -/
private theorem finrank_le_finrank_inf_iInf_add_card {W : Submodule ℝ E} [FiniteDimensional ℝ W]
    {ι : Type*} (U : ι → Submodule ℝ E) (hU : ∀ i, U i ≤ W)
    (hd : ∀ i, finrank ℝ W ≤ finrank ℝ (U i) + 1) (s : Finset ι) :
    finrank ℝ W ≤ finrank ℝ ↥(W ⊓ ⨅ i ∈ s, U i) + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : (⨅ i ∈ (∅ : Finset ι), U i) = ⊤ := by simp
    rw [this, inf_top_eq, Finset.card_empty, add_zero]
  | insert a s ha ih =>
    have hB : W ⊓ ⨅ i ∈ insert a s, U i = (W ⊓ ⨅ i ∈ s, U i) ⊓ U a := by
      rw [Finset.iInf_insert]
      ext x
      simp only [Submodule.mem_inf]
      tauto
    rw [Finset.card_insert_of_notMem ha, hB]
    set B := W ⊓ ⨅ i ∈ s, U i
    have hBW : B ≤ W := inf_le_left
    have : FiniteDimensional ℝ (U a) := Submodule.finiteDimensional_of_le (hU a)
    have : FiniteDimensional ℝ B := Submodule.finiteDimensional_of_le hBW
    have hsup : finrank ℝ ↥(B ⊔ U a) ≤ finrank ℝ W :=
      Submodule.finrank_mono (sup_le hBW (hU a))
    have := Submodule.finrank_sup_add_finrank_inf_eq B (U a)
    have := hd a
    omega

end LinearAlgebra

variable {X : Set E} {v : E}

/-- If `w ≠ v` are points of a polytope `X` with `w` a vertex, some facet through `w` avoids `v`. -/
theorem exists_facet_mem_notMem (hX : PolytopeSet X) {w : E} (hw : w ∈ Set.extremePoints ℝ X)
    (hv : v ∈ X) (hne : v ≠ w) :
    ∃ F : Face X, F.rank = finrank ℝ (vectorSpan ℝ X) ∧ w ∈ (F : Set E) ∧ v ∉ (F : Set E) := by
  by_contra h
  replace h : ∀ F : Face X, F.rank = finrank ℝ (vectorSpan ℝ X) → w ∈ (F : Set E) →
      v ∈ (F : Set E) := fun F hF hwF ↦ by_contra fun hvF ↦ h ⟨F, hF, hwF, hvF⟩
  have hk : v - w ∈ vectorSpan ℝ X := vsub_mem_vectorSpan ℝ hv (extremePoints_subset hw)
  refine sub_ne_zero.2 hne (hX.eq_zero_of_forall_facet hw hk fun F hF hwF ↦ ?_)
  exact vsub_mem_vectorSpan ℝ (h F hF hwF) hwF

/-- A vertex `v` of a polytope `X` lies in at least `d = dim X` facets. The facets are the faces of
rank `d`. -/
theorem finrank_le_natCard_facets_mem (hX : PolytopeSet X) (hv : v ∈ Set.extremePoints ℝ X) :
    finrank ℝ (vectorSpan ℝ X) ≤
      Nat.card {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X) ∧ v ∈ (G : Set E)} := by
  classical
  have := hX.finite_face
  have := hX.finiteDimensional_vectorSpan
  set W := vectorSpan ℝ X
  let ι := {G : Face X // G.rank = finrank ℝ W ∧ v ∈ (G : Set E)}
  have : Fintype ι := Fintype.ofFinite ι
  let U : ι → Submodule ℝ E := fun G ↦ vectorSpan ℝ (G.val : Set E)
  have hU : ∀ i, U i ≤ W := fun i ↦ vectorSpan_mono ℝ i.val.isFaceOf.isExtreme.subset
  have hd : ∀ i, finrank ℝ W ≤ finrank ℝ (U i) + 1 := fun i ↦ by
    have h1 := Face.rank_eq_finrank_vectorSpan_add_one i.val ⟨v, i.property.2⟩
    have h2 := i.property.1
    change finrank ℝ W ≤ finrank ℝ (vectorSpan ℝ (i.val : Set E)) + 1
    omega
  have key := finrank_le_finrank_inf_iInf_add_card U hU hd Finset.univ
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  by_contra hlt
  replace hlt := not_le.1 hlt
  have hpos : 1 ≤ finrank ℝ ↥(W ⊓ ⨅ i ∈ (Finset.univ : Finset ι), U i) := by omega
  obtain ⟨k, hk, hk0⟩ := Submodule.ne_bot_iff _ |>.1 (Submodule.one_le_finrank_iff.1 hpos)
  rw [Submodule.mem_inf] at hk
  refine hk0 (hX.eq_zero_of_forall_facet hv hk.1 fun F hF hvF ↦ ?_)
  have := (Submodule.mem_iInf _).1 hk.2 ⟨F, hF, hvF⟩
  simpa [U] using this

/-- The facets through `v` and the facets avoiding `v` partition the facets. -/
private theorem natCard_facets_mem_add_natCard_notMem (hX : PolytopeSet X) :
    Nat.card {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X) ∧ v ∈ (G : Set E)} +
        Nat.card {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X) ∧ v ∉ (G : Set E)} =
      Nat.card {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)} := by
  classical
  have := hX.finite_face
  set α := {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)}
  have h1 := Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun G : Face X ↦ G.rank = finrank ℝ (vectorSpan ℝ X)) (fun G ↦ v ∈ (G : Set E))).symm
  have h2 := Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun G : Face X ↦ G.rank = finrank ℝ (vectorSpan ℝ X)) (fun G ↦ v ∉ (G : Set E))).symm
  rw [h1, h2]
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl (fun G : α ↦ v ∈ (G.val : Set E)))

/-- Some facet of a polytope `X` avoids a vertex `v`. -/
theorem exists_facet_notMem (hX : PolytopeSet X) (hv : v ∈ Set.extremePoints ℝ X) :
    ∃ F : Face X, F.rank = finrank ℝ (vectorSpan ℝ X) ∧ v ∉ (F : Set E) := by
  rcases Nat.eq_zero_or_pos (finrank ℝ (vectorSpan ℝ X)) with h0 | hpos
  · exact ⟨⟨∅, IsFaceOf.empty⟩, ((Face.rank_eq_zero_iff _).2 rfl).trans h0.symm, notMem_empty v⟩
  · have hcard := hX.finrank_vectorSpan_add_one_le_ncard ⟨v, extremePoints_subset hv⟩
    obtain ⟨w, hw, hwv⟩ := Set.exists_ne_of_one_lt_ncard (s := Set.extremePoints ℝ X) (by omega) v
    obtain ⟨F, hF, -, hvF⟩ := exists_facet_mem_notMem hX hw (extremePoints_subset hv) hwv.symm
    exact ⟨F, hF, hvF⟩

/-- A vertex `v` of a polytope `X` lies in at most `q - 1` of the `q` facets, stated as
`#(facets through v) + 1 ≤ q`. No hypothesis on the dimension is needed. -/
theorem natCard_facets_mem_add_one_le (hX : PolytopeSet X) (hv : v ∈ Set.extremePoints ℝ X) :
    Nat.card {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X) ∧ v ∈ (G : Set E)} + 1 ≤
      Nat.card {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)} := by
  have := hX.finite_face
  obtain ⟨F, hF, hvF⟩ := exists_facet_notMem hX hv
  have hpos : 0 < Nat.card {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X) ∧ v ∉ (G : Set E)} :=
    Nat.card_pos_iff.2 ⟨⟨⟨F, hF, hvF⟩⟩, inferInstance⟩
  have := natCard_facets_mem_add_natCard_notMem (v := v) hX
  omega

/-- If exactly one facet `R` of `X` avoids the vertex `v`, then `X` is the pyramid over `R` with
apex `v` (the forward direction of the equality characterisation). -/
private theorem isPyramid_of_natCard_notMem_eq_one (hX : PolytopeSet X)
    (hv : v ∈ Set.extremePoints ℝ X)
    (h : Nat.card {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X) ∧ v ∉ (G : Set E)} = 1) :
    ∃ R : Set E, IsPyramid X R v := by
  obtain ⟨hsub, ⟨⟨R, hRr, hvR⟩⟩⟩ := Nat.card_eq_one_iff_unique.1 h
  have hRX := R.isFaceOf
  have hvX := extremePoints_subset hv
  have hpoly : PolytopeSet (R : Set E) := hRX.polytopeSet hX
  refine ⟨R, hpoly, fun hva ↦ hvR ?_, ?_⟩
  · have := (IsFaceOf.eq_inter_affineSpan hX hRX).symm.subset ⟨hvX, hva⟩
    exact this
  refine Subset.antisymm (fun x hx ↦ ?_)
    (convexHull_min (insert_subset hvX hRX.isExtreme.subset) hX.convex)
  rw [← hX.convexHull_extremePoints] at hx
  refine convexHull_mono (fun w hw ↦ ?_) hx
  by_cases hwv : w = v
  · exact Or.inl hwv
  · obtain ⟨F, hF, hwF, hvF⟩ := exists_facet_mem_notMem hX hw hvX (Ne.symm hwv)
    have hFR : F = R := congrArg Subtype.val (hsub.elim ⟨F, hF, hvF⟩ ⟨R, hRr, hvR⟩)
    exact Or.inr (hFR ▸ hwF)

/-- If a facet `G` of a polytope `X` has one vertex fewer than `X`, then `X` is a pyramid over some
`R`, whose apex `a` is the vertex of `X` outside `G`. Any
other facet `G'` contains `a`: otherwise `V(G') ⊆ V(X) \ {a} ⊆ G`, so `G' = conv V(G') ⊆ G`, and
`G' = G` by equal ranks. So `G` is the only facet avoiding `a`, and
`isPyramid_of_natCard_notMem_eq_one` applies. No hypothesis on the dimension is needed. -/
theorem exists_isPyramid_of_ncard_add_one (hX : PolytopeSet X) {G : Face X}
    (hG : G.rank = finrank ℝ (vectorSpan ℝ X))
    (hGn : (extremePoints ℝ (G : Set E)).ncard + 1 = (extremePoints ℝ X).ncard) :
    ∃ a ∈ extremePoints ℝ X, a ∉ (G : Set E) ∧ ∃ R : Set E, IsPyramid X R a := by
  have hVG : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
    G.isFaceOf.extremePoints_eq
  have hfin := hX.extremePoints_finite
  have hsub : extremePoints ℝ (G : Set E) ⊆ extremePoints ℝ X := hVG ▸ inter_subset_right
  have hdiff : (extremePoints ℝ X \ extremePoints ℝ (G : Set E)).ncard = 1 := by
    rw [Set.ncard_sdiff hsub (hfin.subset hsub)]
    omega
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hdiff
  have haX : a ∈ extremePoints ℝ X ∧ a ∉ extremePoints ℝ (G : Set E) := by
    have : a ∈ ({a} : Set E) := rfl
    rw [← ha] at this
    exact this
  have haG : a ∉ (G : Set E) := fun h ↦ haX.2 (hVG ▸ ⟨h, haX.1⟩)
  -- every vertex of `X` other than `a` lies in `G`
  have hother : ∀ w ∈ extremePoints ℝ X, w ≠ a → w ∈ (G : Set E) := fun w hw hwa ↦ by
    by_contra hwG
    have : w ∈ extremePoints ℝ X \ extremePoints ℝ (G : Set E) :=
      ⟨hw, fun h ↦ hwG (hVG ▸ h).1⟩
    rw [ha] at this
    exact hwa this
  refine ⟨a, haX.1, haG, isPyramid_of_natCard_notMem_eq_one hX haX.1 ?_⟩
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun G' G'' ↦ ?_⟩, ⟨⟨G, hG, haG⟩⟩⟩
  -- a facet avoiding `a` equals `G`
  have key : ∀ G' : {G' : Face X // G'.rank = finrank ℝ (vectorSpan ℝ X) ∧ a ∉ (G' : Set E)},
      G'.val = G := fun G' ↦ by
    have hG'p : PolytopeSet (G'.val : Set E) := G'.val.isFaceOf.polytopeSet hX
    have hle : G'.val ≤ G := by
      change (G'.val : Set E) ⊆ (G : Set E)
      rw [← hG'p.convexHull_extremePoints]
      refine convexHull_min (fun w hw ↦ ?_) G.isFaceOf.convex
      have hw' : w ∈ (G'.val : Set E) ∩ extremePoints ℝ X := G'.val.isFaceOf.extremePoints_eq ▸ hw
      exact hother w hw'.2 fun h ↦ G'.property.2 (h ▸ hw'.1)
    refine hle.eq_or_lt.elim id fun hlt ↦ ?_
    have := Face.rank_strictMono hX hlt
    omega
  exact Subtype.ext ((key G').trans (key G'').symm)

/-- If `X` is a pyramid with apex `v` over `R`, exactly one facet of `X` avoids `v`, namely `R`
(the converse direction of the equality characterisation, from
`IsPyramid.eq_of_rank_eq_of_notMem`). -/
private theorem natCard_notMem_eq_one_of_isPyramid {R : Set E} (h : IsPyramid X R v) :
    Nat.card {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X) ∧ v ∉ (G : Set E)} = 1 := by
  have hvR : v ∉ R := fun hvR ↦ h.notMem_affineSpan (subset_affineSpan ℝ R hvR)
  let T : Face X := ⟨R, h.isFaceOf⟩
  have hT : T.rank = finrank ℝ (vectorSpan ℝ X) := by
    rcases R.eq_empty_or_nonempty with hR | hR
    · have hX := h.eq_convexHull
      rw [hR, insert_empty_eq, convexHull_singleton] at hX
      have hd : finrank ℝ (vectorSpan ℝ X) = 0 := by
        rw [hX, vectorSpan_singleton, finrank_bot]
      rw [hd]
      exact (Face.rank_eq_zero_iff T).2 hR
    · rw [h.finrank_vectorSpan hR]
      exact Face.rank_eq_finrank_vectorSpan_add_one T hR
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun G G' ↦ ?_⟩, ⟨⟨T, hT, hvR⟩⟩⟩
  have hG := h.eq_of_rank_eq_of_notMem G.val G.property.1 G.property.2
  have hG' := h.eq_of_rank_eq_of_notMem G'.val G'.property.1 G'.property.2
  exact Subtype.ext (SetLike.coe_injective (hG.trans hG'.symm))

/-- Exactly one facet of `X` avoids the vertex `v` iff `v` lies in all facets but one: with
`#(facets through v) + 1 = #facets`, iff `X` is a pyramid with apex `v` over some `R`. Then `R` is
the only facet avoiding `v` (`IsPyramid.eq_of_rank_eq_of_notMem`). No hypothesis on the dimension is
needed: for `d = 0`, `X = {v}` is the pyramid over `∅`. -/
theorem natCard_facets_mem_add_one_eq_iff (hX : PolytopeSet X) (hv : v ∈ Set.extremePoints ℝ X) :
    Nat.card {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X) ∧ v ∈ (G : Set E)} + 1 =
        Nat.card {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)} ↔
      ∃ R : Set E, IsPyramid X R v := by
  have hsum := natCard_facets_mem_add_natCard_notMem (v := v) hX
  constructor
  · intro h
    exact isPyramid_of_natCard_notMem_eq_one hX hv (by omega)
  · rintro ⟨R, hR⟩
    have := natCard_notMem_eq_one_of_isPyramid hR
    omega

/-- A nonempty polytope with `d + 1` facets (`d` its dimension) has `d + 1` vertices (the
vertex-count companion of `combEquiv_simplexModel_of_natCard_facets`).
Induction on `d`: a vertex is the apex of a pyramid over a nonempty `(d - 1)`-polytope with `d`
facets. -/
theorem ncard_extremePoints_of_natCard_facets_eq_add_one {X : Set E} {d : ℕ} (hX : PolytopeSet X)
    (hne : X.Nonempty) (hd : finrank ℝ (vectorSpan ℝ X) = d)
    (hq : Nat.card {G : Face X // G.rank = d} = d + 1) :
    (extremePoints ℝ X).ncard = d + 1 := by
  induction d generalizing X with
  | zero =>
    have hlow := hX.finrank_vectorSpan_add_one_le_ncard hne
    have := hX.finiteDimensional_vectorSpan
    have hbot : vectorSpan ℝ X = ⊥ := Submodule.finrank_eq_zero.1 hd
    have hsub : (extremePoints ℝ X).Subsingleton := fun x hx y hy ↦ by
      have : x -ᵥ y ∈ vectorSpan ℝ X :=
        vsub_mem_vectorSpan ℝ (extremePoints_subset hx) (extremePoints_subset hy)
      rw [hbot, Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at this
      exact this
    have := hX.extremePoints_finite.to_subtype
    have := Set.ncard_le_one_iff_subsingleton.2 hsub
    omega
  | succ n ih =>
    obtain ⟨v, hv⟩ := hX.extremePoints_nonempty hne
    rw [← hd] at hq
    have h1 := hX.finrank_le_natCard_facets_mem hv
    have h2 := hX.natCard_facets_mem_add_one_le hv
    rw [hq] at h2
    have h3 : Nat.card {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X) ∧ v ∈ (G : Set E)} + 1 =
        Nat.card {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)} := by omega
    obtain ⟨R, hR⟩ := (hX.natCard_facets_mem_add_one_eq_iff hv).1 h3
    have hRne : R.Nonempty := by
      refine Set.ne_empty_iff_nonempty.1 fun hR0 ↦ ?_
      have hX1 := hR.eq_convexHull
      rw [hR0, insert_empty_eq, convexHull_singleton] at hX1
      have h0 : finrank ℝ (vectorSpan ℝ X) = 0 := by
        rw [hX1, vectorSpan_singleton, finrank_bot]
      omega
    have hdim := hR.finrank_vectorSpan hRne
    have hfac := hR.natCard_facets hRne
    rw [hq] at hfac
    have hfac' : Nat.card {G : Face R // G.rank = n} = n + 1 := by
      rw [← show finrank ℝ (vectorSpan ℝ R) = n by omega]
      omega
    have := ih hR.polytopeSet hRne (by omega) hfac'
    rw [hR.extremePoints_eq, Set.ncard_insert_of_notMem
      (fun h ↦ hR.notMem_affineSpan (subset_affineSpan ℝ R (extremePoints_subset h)))
      hR.polytopeSet.extremePoints_finite]
    omega

/-- A nonempty polytope with `d + 1` facets (`d` its dimension) is the closed interior of an
affine `d`-simplex and has the type of `simplexModel d`. -/
theorem combEquiv_simplexModel_of_natCard_facets {X : Set E} {d : ℕ} (hX : PolytopeSet X)
    (hne : X.Nonempty) (hd : finrank ℝ (vectorSpan ℝ X) = d)
    (hq : Nat.card {G : Face X // G.rank = d} = d + 1) :
    CombEquiv X (simplexModel d) ∧ ∃ s : Affine.Simplex ℝ E d, X = s.closedInterior := by
  have hn := hX.ncard_extremePoints_of_natCard_facets_eq_add_one hne hd hq
  subst hd
  obtain ⟨s, -, hs⟩ := hX.exists_affineSimplex_of_ncard_extremePoints_eq hn
  have hc := combEquiv_closedInterior_simplexModel s
  rw [hs] at hc
  exact ⟨hc, s, hs.symm⟩

end PolytopeSet

end KalaiD5
