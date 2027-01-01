/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LocalSignature
public import LeanPool.KalaiD5.LocalGeometry.CubeIntervalFaces
public import LeanPool.KalaiD5.LocalGeometry.SectionGapInputs

/-!
# The equality incidence gap, steps (i)–(iv)

Setting `(H)`: `X` is a full-dimensional polytope in a space of dimension `5`, centred at `0`, `F`
is a full facet of `X` with seven vertices, and `F^◇ = {φ}`. Write `V(Y)` for `extremePoints ℝ Y`
and `N = {ψ | IsEdge (polar X) φ ψ}` for the neighbours of `φ` in `X°`. A neighbour `ψ ∈ N` is
`ψ_R` with `R^◇ = [φ, ψ]` for a facet `R` of `F` (`CentralAt.isEdge_polar_iff`), and on `V(F)`,
`ψ = 1` exactly on `V(R)` (`CentralAt.apply_eq_one_iff_of_polarFace_eq_segment`).

* (i) `CentralAt.ncard_ne_one_le_three`: `ψ ∈ N` differs from `1` at most at three vertices of `F`
  (`|D_R| = 7 - f₀(R) ≤ 3`). `CentralAt.ne_neg_of_isEdge_polar`,
  `CentralAt.ne_neg_left_of_isEdge_polar`:
  two facets of `F` share a vertex, so `ψ ≠ -ψ'` and `ψ ≠ -φ` for `ψ, ψ' ∈ N`. Hence the star
  `S = {φ, -φ} ∪ N ∪ -N` is a disjoint union with `|S| = 2 (f₃(F) + 1) = 2 (e_F + 6)`
  (`CentralAt.ncard_polarStar`), and `S ⊆ V(X°)` (`CentralAt.polarStar_subset_extremePoints`).
* (ii) `PolytopeSet.exists_inter_rank_add_two_of_seven`: two facets `R₁, R₂` of `F` with five
  vertices and disjoint omitted pairs meet in a face `E₀` of rank `3 = d - 2`, the input `hE₀`,
  `hrank` of the square corollary cube interval square (CI3).
* (iii) is CI3: `CentralAt.extremePoints_polarFace_inter_eq`, `CentralAt.add_sub_ne`,
  `CentralAt.add_sub_ne_neg`, `CentralAt.not_isEdge_polar_add_sub` and
  `CentralAt.eq_or_eq_of_add_sub_eq`; no new declaration.
* (iv) `CentralAt.apply_eq_neg_one_of_add_sub_eq_neg`: if the corner `w = ψ₁ + ψ₂ - φ` is `-ψ` for
  `ψ ∈ N`, then both directions are full flips (`ψⱼ = -1` on `Dⱼ`), and `ψ = ψ_R` for the facet `R`
  of `F` with `V(R) = D₁ ∪ D₂`. `CentralAt.add_sub_notMem_neg`: so `w ∉ -N` as soon as a third
  facet `R₃` of `F` with five vertices has its omitted pair disjoint from `D₁ ∪ D₂`.

No residual field and no declaration depending on `sorry` is used.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- Two subsets of a finite set `u` share at least `|s| + |t| - |u|` elements. -/
private theorem ncard_add_ncard_le_add_ncard_inter {α : Type*} {s t u : Set α} (hu : u.Finite)
    (hs : s ⊆ u) (ht : t ⊆ u) : s.ncard + t.ncard ≤ u.ncard + (s ∩ t).ncard := by
  have h₁ := ncard_union_add_ncard_inter s t (hu.subset hs) (hu.subset ht)
  have h₂ := ncard_le_ncard (union_subset hs ht) hu
  omega

/-- The vertices of a face `R` of `X` are `R ∩ V(X)`. -/
private theorem extremePoints_face_eq (R : Face X) :
    extremePoints ℝ (R : Set E) = (R : Set E) ∩ extremePoints ℝ X :=
  R.isFaceOf.extremePoints_eq

/-- A face of a polytope has finitely many vertices. -/
private theorem extremePoints_face_finite (hX : PolytopeSet X) (R : Face X) :
    (extremePoints ℝ (R : Set E)).Finite :=
  (R.isFaceOf.polytopeSet hX).extremePoints_finite

/-- The vertices of a face `R ≤ F` are vertices of `F`. -/
private theorem extremePoints_subset_of_le {R F : Face X} (h : R ≤ F) :
    extremePoints ℝ (R : Set E) ⊆ extremePoints ℝ (F : Set E) := by
  rw [extremePoints_face_eq, extremePoints_face_eq]
  exact inter_subset_inter_left _ h

/-- In dimension `5`, a face of rank `4` has at least four vertices (cnt in faces (e)). -/
private theorem four_le_ncard_extremePoints (hX : PolytopeSet X) (h5 : finrank ℝ E = 5)
    {R : Face X} (hR : R.rank + 1 = finrank ℝ E) : 4 ≤ (extremePoints ℝ (R : Set E)).ncard := by
  have hne : (R : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff]
    omega
  have hdim := Face.rank_eq_finrank_vectorSpan_add_one R hne
  have hlow : finrank ℝ (vectorSpan ℝ (R : Set E)) + 1 ≤ (extremePoints ℝ (R : Set E)).ncard :=
    (R.isFaceOf.polytopeSet hX).finrank_vectorSpan_add_one_le_ncard hne
  omega

/-- **Seven section gap (ii)**: two facets `R₁, R₂` of a facet `F` with seven vertices, each
with five vertices and with disjoint omitted pairs `V(F) \ V(Rⱼ)`, meet in a face `E₀` of `X` of
rank `3 = d - 2`. The disjointness gives `R₁ ≠ R₂`, and `R₁ ∩ R₂` has at least `5 + 5 - 7 = 3`
vertices (`IsFaceOf.extremePoints_inter`), so `rank_eq_three_of_coe_eq_inter` applies. -/
theorem PolytopeSet.exists_inter_rank_add_two_of_seven (hX : PolytopeSet X)
    (h5 : finrank ℝ E = 5) {F : Face X} (h7 : (extremePoints ℝ (F : Set E)).ncard = 7)
    {R₁ R₂ : Face X} (hR₁ : R₁.rank + 1 = finrank ℝ E) (hR₂ : R₂.rank + 1 = finrank ℝ E)
    (hRF₁ : R₁ ≤ F) (hRF₂ : R₂ ≤ F) (h₁ : (extremePoints ℝ (R₁ : Set E)).ncard = 5)
    (h₂ : (extremePoints ℝ (R₂ : Set E)).ncard = 5)
    (hD : Disjoint (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R₁ : Set E))
      (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R₂ : Set E))) :
    ∃ E₀ : Face X, (E₀ : Set E) = (R₁ : Set E) ∩ (R₂ : Set E) ∧ E₀.rank + 2 = finrank ℝ E := by
  have hfin := extremePoints_face_finite hX F
  have hsub₁ := extremePoints_subset_of_le hRF₁
  have h12 : R₁ ≠ R₂ := by
    rintro rfl
    have hF₁ : extremePoints ℝ (F : Set E) ⊆ extremePoints ℝ (R₁ : Set E) :=
      sdiff_eq_empty.1 (disjoint_self.1 hD)
    have := ncard_le_ncard hF₁ (hfin.subset hsub₁)
    omega
  let E₀ : Face X := ⟨(R₁ : Set E) ∩ R₂, R₁.isFaceOf.inter R₂.isFaceOf⟩
  have hV : extremePoints ℝ (E₀ : Set E) =
      extremePoints ℝ (R₁ : Set E) ∩ extremePoints ℝ (R₂ : Set E) :=
    R₁.isFaceOf.extremePoints_inter R₂.isFaceOf
  have h3 := ncard_add_ncard_le_add_ncard_inter hfin hsub₁ (extremePoints_subset_of_le hRF₂)
  have := hX.rank_eq_three_of_coe_eq_inter (K := E₀) (by omega) (by omega) h12 rfl
    (by rw [hV]; omega)
  exact ⟨E₀, rfl, by omega⟩

section Star

variable [FiniteDimensional ℝ E] (hX : PolytopeSet X) (hc : CentralAt 0 X) (hfull : FullDim X)
  (h5 : finrank ℝ E = 5) {F : Face X} (hfF : IsFullFacet F)
  (h7 : (extremePoints ℝ (F : Set E)).ncard = 7) {φ : Module.Dual ℝ E}
  (hφ : polarFace X (F : Set E) = {φ})

omit [FiniteDimensional ℝ E] in
include hφ in
/-- `φ = 1` on `F`, as `φ ∈ F^◇`. -/
private theorem apply_eq_one_of_mem {y : E} (hy : y ∈ (F : Set E)) : φ y = 1 := by
  have h : φ ∈ polarFace X (F : Set E) := by
    rw [hφ]
    exact mem_singleton φ
  exact h.2 y hy

include hX hc hfull hfF hφ in
/-- Full facet polar edges (b) on the vertices of `F`: if `R^◇ = [φ, ψ]` for a facet `R` of
`F`, then for `y ∈ V(F)`, `ψ y = 1` iff `y ∈ V(R)`. -/
private theorem apply_eq_one_iff_mem_extremePoints {R : Face X} {ψ : Module.Dual ℝ E}
    (hR : R.rank + 1 = finrank ℝ E) (hRF : R ≤ F)
    (hψ : polarFace X (R : Set E) = segment ℝ φ ψ) {y : E}
    (hy : y ∈ extremePoints ℝ (F : Set E)) :
    ψ y = 1 ↔ y ∈ extremePoints ℝ (R : Set E) := by
  rw [CentralAt.apply_eq_one_iff_of_polarFace_eq_segment hX hc hfull hfF.1 hR hRF hφ hψ
    (extremePoints_subset hy)]
  rw [extremePoints_face_eq] at hy
  rw [extremePoints_face_eq]
  exact ⟨fun h ↦ ⟨h, hy.2⟩, fun h ↦ h.1⟩

include hX hc hfull h5 hfF hφ in
/-- A neighbour `ψ` of `φ` is `ψ_R` for a facet `R` of `F` with at least four vertices, and on
`V(F)`, `ψ = 1` exactly on `V(R)`. -/
private theorem exists_ridge {ψ : Module.Dual ℝ E} (hψ : IsEdge (polar X) φ ψ) :
    ∃ R : Face X, R.rank + 1 = finrank ℝ E ∧ R ≤ F ∧ 4 ≤ (extremePoints ℝ (R : Set E)).ncard ∧
      extremePoints ℝ (R : Set E) ⊆ extremePoints ℝ (F : Set E) ∧
      ∀ y ∈ extremePoints ℝ (F : Set E), ψ y = 1 ↔ y ∈ extremePoints ℝ (R : Set E) := by
  obtain ⟨R, hR, hRF, hseg⟩ := (CentralAt.isEdge_polar_iff hX hc hfull hφ).1 hψ
  exact ⟨R, hR, hRF, four_le_ncard_extremePoints hX h5 hR, extremePoints_subset_of_le hRF,
    fun y hy ↦ apply_eq_one_iff_mem_extremePoints hX hc hfull hfF hφ hR hRF hseg hy⟩

include hX hc hfull hφ in
/-- The neighbours of `φ` in `X°` are vertices of `X°`. -/
private theorem setOf_isEdge_subset :
    {ψ | IsEdge (polar X) φ ψ} ⊆ extremePoints ℝ (polar X) := fun ψ hψ ↦ by
  obtain ⟨R, hR, -, hseg⟩ := (CentralAt.isEdge_polar_iff hX hc hfull hφ).1 hψ
  exact (CentralAt.mem_extremePoints_polar_of_polarFace_eq_segment hX hc hfull hR hseg).1

include hX hc hfull h5 hfF h7 hφ in
/-- **Seven section gap (i)**: a neighbour `ψ` of `φ` in `X°` differs from `1` at most at
three vertices of `F`: these are the vertices of `D_R = V(F) \ V(R)`, where `ψ = ψ_R`, and
`|D_R| = 7 - f₀(R) ≤ 3` as the facet `R` of `F` has at least four vertices. -/
theorem CentralAt.ncard_ne_one_le_three {ψ : Module.Dual ℝ E} (hψ : IsEdge (polar X) φ ψ) :
    {y ∈ extremePoints ℝ (F : Set E) | ψ y ≠ 1}.ncard ≤ 3 := by
  obtain ⟨R, -, -, h4, hsub, hiff⟩ := exists_ridge hX hc hfull h5 hfF hφ hψ
  have heq : {y ∈ extremePoints ℝ (F : Set E) | ψ y ≠ 1} =
      extremePoints ℝ (F : Set E) \ extremePoints ℝ (R : Set E) := by
    ext y
    simp only [mem_sep_iff, mem_sdiff]
    exact and_congr_right fun hy ↦ not_congr (hiff y hy)
  rw [heq, ncard_sdiff hsub ((extremePoints_face_finite hX F).subset hsub)]
  omega

include hX hc hfull h5 hfF h7 hφ in
/-- **Seven section gap (i)**: for neighbours `ψ, ψ'` of `φ` in `X°`, equal or not,
`ψ ≠ -ψ'`: the facets `R, R'` of `F` with `ψ = ψ_R`, `ψ' = ψ_{R'}` have `4 + 4 > 7` vertices, so
they share a vertex `y`, and `ψ y = ψ' y = 1`. -/
theorem CentralAt.ne_neg_of_isEdge_polar {ψ ψ' : Module.Dual ℝ E} (hψ : IsEdge (polar X) φ ψ)
    (hψ' : IsEdge (polar X) φ ψ') : ψ ≠ -ψ' := by
  obtain ⟨R, -, -, h4, hsub, hiff⟩ := exists_ridge hX hc hfull h5 hfF hφ hψ
  obtain ⟨R', -, -, h4', hsub', hiff'⟩ := exists_ridge hX hc hfull h5 hfF hφ hψ'
  have h := ncard_add_ncard_le_add_ncard_inter (extremePoints_face_finite hX F) hsub hsub'
  obtain ⟨y, hyR, hyR'⟩ :
      (extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (R' : Set E)).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro he
    rw [he, ncard_empty] at h
    omega
  intro heq
  have h1 := (hiff y (hsub hyR)).2 hyR
  rw [heq, LinearMap.neg_apply, (hiff' y (hsub hyR)).2 hyR'] at h1
  norm_num at h1

include hX hc hfull h5 hfF hφ in
/-- `CentralAt.ne_neg_left_of_isEdge_polar` without the vertex count of `F`. -/
private theorem ne_neg_left_aux {ψ : Module.Dual ℝ E} (hψ : IsEdge (polar X) φ ψ) : ψ ≠ -φ := by
  obtain ⟨R, -, -, h4, hsub, hiff⟩ := exists_ridge hX hc hfull h5 hfF hφ hψ
  obtain ⟨y, hy⟩ := nonempty_of_ncard_ne_zero (s := extremePoints ℝ (R : Set E)) (by omega)
  intro heq
  have h1 := (hiff y (hsub hy)).2 hy
  rw [heq, LinearMap.neg_apply, apply_eq_one_of_mem hφ (extremePoints_subset (hsub hy))] at h1
  norm_num at h1

include hX hc hfull h5 hfF h7 hφ in
/-- **Seven section gap (i)**: the polar star `S = {φ, -φ} ∪ N ∪ -N`, with `N` the set of
neighbours of `φ` in `X°`, has `2 (f₃(F) + 1) = 2 (e_F + 6)` elements. The four parts are pairwise
disjoint (`φ ≠ -φ`, `φ ∉ N`, `ψ ≠ -φ` as in `CentralAt.ne_neg_left_of_isEdge_polar`,
`CentralAt.ne_neg_of_isEdge_polar`), and `|N| = f₃(F)` (`CentralAt.natCard_isEdge_polar`,
`Face.natCard_rank_eq`). -/
theorem CentralAt.ncard_polarStar :
    (({φ, -φ} ∪ {ψ | IsEdge (polar X) φ ψ} ∪ -{ψ | IsEdge (polar X) φ ψ} :
      Set (Module.Dual ℝ E)).ncard : ℤ) = 2 * (facetSurplus (F : Set E) + 6) := by
  set N := {ψ | IsEdge (polar X) φ ψ} with hN
  have hNfin : N.Finite :=
    ((hX.polytopeSet_polar (hc.core_zero hX hfull)).extremePoints_finite).subset
      (setOf_isEdge_subset hX hc hfull hφ)
  -- `φ ≠ -φ`, as `φ = 1` at a vertex of `F`
  have hφne : φ ≠ -φ := by
    obtain ⟨y, hy⟩ := nonempty_of_ncard_ne_zero (s := extremePoints ℝ (F : Set E)) (by omega)
    intro h
    have h1 := apply_eq_one_of_mem hφ (extremePoints_subset hy)
    have h2 := congrArg (fun χ : Module.Dual ℝ E ↦ χ y) h
    simp only [LinearMap.neg_apply, h1] at h2
    norm_num at h2
  have hφN : φ ∉ N := fun ⟨G, hG, hseg⟩ ↦ (Face.rank_eq_two_iff_of_coe_eq_segment G hseg).1 hG rfl
  have hnφN : -φ ∉ N := fun h ↦ ne_neg_left_aux hX hc hfull h5 hfF hφ h rfl
  have hd₁ : Disjoint ({φ, -φ} : Set (Module.Dual ℝ E)) N := by
    rw [disjoint_insert_left, disjoint_singleton_left]
    exact ⟨hφN, hnφN⟩
  have hd₂ : Disjoint ({φ, -φ} ∪ N) (-N) := by
    rw [disjoint_union_left, disjoint_insert_left, disjoint_singleton_left, mem_neg, mem_neg,
      neg_neg]
    refine ⟨⟨hnφN, hφN⟩, disjoint_left.2 fun ψ hψ hψ' ↦ ?_⟩
    exact CentralAt.ne_neg_of_isEdge_polar hX hc hfull h5 hfF h7 hφ hψ hψ' (neg_neg ψ).symm
  rw [ncard_union_eq hd₂ ((toFinite _).union hNfin) hNfin.neg,
    ncard_union_eq hd₁ (toFinite _) hNfin, ncard_pair hφne, ncard_neg]
  have hcard : N.ncard = Nat.card {G : Face (F : Set E) // G.rank = 4} := by
    rw [← Nat.card_coe_set_eq, Face.natCard_rank_eq F 4]
    refine (CentralAt.natCard_isEdge_polar hX hc hfull hfF.1 hφ).trans
      (Nat.card_congr (Equiv.subtypeEquivRight fun K ↦ and_congr SetLike.coe_subset_coe.symm ?_))
    rw [h5]
    omega
  rw [facetSurplus, ← hcard]
  push_cast
  ring

include hX hc hfull hφ hfF in
/-- `CentralAt.polarStar_subset_extremePoints` without the dimension and the vertex count. -/
private theorem polarStar_subset_aux :
    ({φ, -φ} ∪ {ψ | IsEdge (polar X) φ ψ} ∪ -{ψ | IsEdge (polar X) φ ψ} :
      Set (Module.Dual ℝ E)) ⊆ extremePoints ℝ (polar X) := by
  have hφe : φ ∈ extremePoints ℝ (polar X) := by
    obtain ⟨φ', hφ', hφ'e, -⟩ := CentralAt.exists_polarFace_eq_singleton hX hc hfull hfF.1
    rw [hφ, singleton_eq_singleton_iff] at hφ'
    rwa [hφ']
  have hneg := (centralAt_polar hc).neg_extremePoints
  have hN := setOf_isEdge_subset hX hc hfull hφ
  refine union_subset (union_subset (insert_subset hφe (singleton_subset_iff.2 ?_)) hN) ?_
  · rw [← hneg, mem_neg, neg_neg]
    exact hφe
  · rw [← hneg]
    exact neg_subset_neg.2 hN

variable {R₁ R₂ : Face X} {ψ₁ ψ₂ : Module.Dual ℝ E}
  (hR₁ : R₁.rank + 1 = finrank ℝ E) (hR₂ : R₂.rank + 1 = finrank ℝ E)
  (hRF₁ : R₁ ≤ F) (hRF₂ : R₂ ≤ F)
  (hψ₁ : polarFace X (R₁ : Set E) = segment ℝ φ ψ₁)
  (hψ₂ : polarFace X (R₂ : Set E) = segment ℝ φ ψ₂)
  (hD : Disjoint (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R₁ : Set E))
    (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R₂ : Set E)))
  (h₁ : (extremePoints ℝ (R₁ : Set E)).ncard = 5) (h₂ : (extremePoints ℝ (R₂ : Set E)).ncard = 5)

include hX hc hfull h5 hfF h7 hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD h₁ h₂ in
/-- **Seven section gap (iv)**: if the corner `w = ψ₁ + ψ₂ - φ` of the square `E₀^◇` is `-ψ`
for a neighbour `ψ = ψ_R` of `φ`, then both directions are full flips: `ψⱼ = -1` on
`Dⱼ = V(F) \ V(Rⱼ)`; and `V(R) = D₁ ∪ D₂`. On `T = V(R₁) ∩ V(R₂)`, `ψ = -w = -1`, so `T ⊆ D_R`, and
`|T| ≥ 3 ≥ |D_R|` (step (i)) gives `D_R = T`. -/
theorem CentralAt.apply_eq_neg_one_of_add_sub_eq_neg {ψ : Module.Dual ℝ E}
    (hψ : IsEdge (polar X) φ ψ) (hw : ψ₁ + ψ₂ - φ = -ψ) :
    (∀ y ∈ extremePoints ℝ (F : Set E) \ extremePoints ℝ (R₁ : Set E), ψ₁ y = -1) ∧
      (∀ y ∈ extremePoints ℝ (F : Set E) \ extremePoints ℝ (R₂ : Set E), ψ₂ y = -1) ∧
      ∃ R : Face X, R.rank + 1 = finrank ℝ E ∧ R ≤ F ∧
        extremePoints ℝ (R : Set E) = (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R₁ : Set E)) ∪
          (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R₂ : Set E)) := by
  obtain ⟨R, hR, hRF, h4, hsub, hiff⟩ := exists_ridge hX hc hfull h5 hfF hφ hψ
  have hfin := extremePoints_face_finite hX F
  have hsub₁ := extremePoints_subset_of_le hRF₁
  have hsub₂ := extremePoints_subset_of_le hRF₂
  have hone₁ := fun y (hy : y ∈ extremePoints ℝ (F : Set E)) ↦
    apply_eq_one_iff_mem_extremePoints hX hc hfull hfF hφ hR₁ hRF₁ hψ₁ hy
  have hone₂ := fun y (hy : y ∈ extremePoints ℝ (F : Set E)) ↦
    apply_eq_one_iff_mem_extremePoints hX hc hfull hfF hφ hR₂ hRF₂ hψ₂ hy
  have hφF := fun y (hy : y ∈ extremePoints ℝ (F : Set E)) ↦
    apply_eq_one_of_mem hφ (extremePoints_subset hy)
  have hw' : ∀ y, ψ y = φ y - ψ₁ y - ψ₂ y := fun y ↦ by
    have := congrArg (fun χ : Module.Dual ℝ E ↦ χ y) hw
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply] at this
    linarith
  -- `T = V(R₁) ∩ V(R₂) ⊆ D_R`, as `ψ = -1` on `T`
  have hT : extremePoints ℝ (R₁ : Set E) ∩ extremePoints ℝ (R₂ : Set E) ⊆
      extremePoints ℝ (F : Set E) \ extremePoints ℝ (R : Set E) := fun y ⟨hy₁, hy₂⟩ ↦ by
    have hyF := hsub₁ hy₁
    refine ⟨hyF, fun hyR ↦ ?_⟩
    have := hw' y
    rw [(hiff y hyF).2 hyR, hφF y hyF, (hone₁ y hyF).2 hy₁, (hone₂ y hyF).2 hy₂] at this
    norm_num at this
  have h3 := ncard_add_ncard_le_add_ncard_inter hfin hsub₁ hsub₂
  have hDR := ncard_sdiff hsub (hfin.subset hsub)
  have hTeq : extremePoints ℝ (R₁ : Set E) ∩ extremePoints ℝ (R₂ : Set E) =
      extremePoints ℝ (F : Set E) \ extremePoints ℝ (R : Set E) :=
    eq_of_subset_of_ncard_le hT (by omega) (hfin.subset sdiff_subset)
  have hVR : extremePoints ℝ (R : Set E) =
      (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R₁ : Set E)) ∪
        (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R₂ : Set E)) := by
    rw [← sdiff_inter, hTeq, sdiff_sdiff_cancel_left hsub]
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, R, hR, hRF, hVR⟩
  · have hyR : y ∈ extremePoints ℝ (R : Set E) := by
      rw [hVR]
      exact Or.inl hy
    have hy₂ : y ∈ extremePoints ℝ (R₂ : Set E) :=
      not_not.1 fun h ↦ disjoint_left.1 hD hy ⟨hy.1, h⟩
    have := hw' y
    rw [(hiff y hy.1).2 hyR, hφF y hy.1, (hone₂ y hy.1).2 hy₂] at this
    linarith
  · have hyR : y ∈ extremePoints ℝ (R : Set E) := by
      rw [hVR]
      exact Or.inr hy
    have hy₁ : y ∈ extremePoints ℝ (R₁ : Set E) :=
      not_not.1 fun h ↦ disjoint_right.1 hD hy ⟨hy.1, h⟩
    have := hw' y
    rw [(hiff y hy.1).2 hyR, hφF y hy.1, (hone₁ y hy.1).2 hy₁] at this
    linarith

include hX hc hfull h5 hfF h7 hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD h₁ h₂ in
/-- **Seven section gap (iv)**, non-nesting form: if a third facet `R₃` of `F` with five
vertices has its omitted pair disjoint from `D₁ ∪ D₂`, the corner `w = ψ₁ + ψ₂ - φ` is not in
`-N`. Otherwise the facet `R` of `F` with `V(R) = D₁ ∪ D₂` (at most four vertices) has
`V(R) ⊆ V(R₃)`, so `R ≤ R₃` (`PolytopeSet.convexHull_extremePoints`) and `R = R₃` by rank
(`Face.rank_strictMono`), against `f₀(R₃) = 5`. The hypothesis `_hRF₃` is not needed. -/
theorem CentralAt.add_sub_notMem_neg {R₃ : Face X} (hR₃ : R₃.rank + 1 = finrank ℝ E)
    (_hRF₃ : R₃ ≤ F) (h₃ : (extremePoints ℝ (R₃ : Set E)).ncard = 5)
    (hD₃ : Disjoint (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R₃ : Set E))
      ((extremePoints ℝ (F : Set E) \ extremePoints ℝ (R₁ : Set E)) ∪
        (extremePoints ℝ (F : Set E) \ extremePoints ℝ (R₂ : Set E)))) :
    ψ₁ + ψ₂ - φ ∉ -{ψ | IsEdge (polar X) φ ψ} := by
  intro hmem
  rw [mem_neg] at hmem
  obtain ⟨-, -, R, hR, -, hVR⟩ := CentralAt.apply_eq_neg_one_of_add_sub_eq_neg hX hc hfull h5 hfF
    h7 hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD h₁ h₂ hmem (neg_neg _).symm
  have hfin := extremePoints_face_finite hX F
  have hsubR : extremePoints ℝ (R : Set E) ⊆ extremePoints ℝ (R₃ : Set E) := fun y hy ↦ by
    rw [hVR] at hy
    have hyF : y ∈ extremePoints ℝ (F : Set E) := hy.elim (·.1) (·.1)
    exact not_not.1 fun h ↦ disjoint_left.1 hD₃ ⟨hyF, h⟩ hy
  have hle : R ≤ R₃ := by
    have hR' : convexHull ℝ (extremePoints ℝ (R : Set E)) = R :=
      (R.isFaceOf.polytopeSet hX).convexHull_extremePoints
    have hR₃' : convexHull ℝ (extremePoints ℝ (R₃ : Set E)) = R₃ :=
      (R₃.isFaceOf.polytopeSet hX).convexHull_extremePoints
    change (R : Set E) ⊆ R₃
    rw [← hR', ← hR₃']
    exact convexHull_mono hsubR
  have hRR : R = R₃ := by
    by_contra hne
    have := Face.rank_strictMono hX (lt_of_le_of_ne hle hne)
    omega
  have h4 : (extremePoints ℝ (R : Set E)).ncard ≤ 4 := by
    rw [hVR]
    refine (ncard_union_le _ _).trans ?_
    have hs₁ := extremePoints_subset_of_le hRF₁
    have hs₂ := extremePoints_subset_of_le hRF₂
    rw [ncard_sdiff hs₁ (hfin.subset hs₁), ncard_sdiff hs₂ (hfin.subset hs₂)]
    omega
  rw [hRR] at h4
  omega

end Star

/-- **Seven section gap (i)**: a neighbour `ψ` of `φ` in `X°` is not `-φ`: at a vertex `y`
of the facet `R` of `F` with `ψ = ψ_R`, `ψ y = φ y = 1`. The hypothesis `_h7` is not needed. -/
theorem CentralAt.ne_neg_left_of_isEdge_polar [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hc : CentralAt 0 X) (hfull : FullDim X) (h5 : finrank ℝ E = 5) {F : Face X}
    (hfF : IsFullFacet F) (_h7 : (extremePoints ℝ (F : Set E)).ncard = 7)
    {φ : Module.Dual ℝ E} (hφ : polarFace X (F : Set E) = {φ}) {ψ : Module.Dual ℝ E}
    (hψ : IsEdge (polar X) φ ψ) : ψ ≠ -φ :=
  ne_neg_left_aux hX hc hfull h5 hfF hφ hψ

/-- **Seven section gap (i)**: the polar star `S = {φ, -φ} ∪ N ∪ -N` consists of vertices of
`X°`: `φ` and its neighbours are vertices, and `V(X°) = -V(X°)` (`centralAt_polar`). The hypotheses
`_h5` and `_h7` are not needed. -/
theorem CentralAt.polarStar_subset_extremePoints [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hc : CentralAt 0 X) (hfull : FullDim X) (_h5 : finrank ℝ E = 5) {F : Face X}
    (hfF : IsFullFacet F) (_h7 : (extremePoints ℝ (F : Set E)).ncard = 7)
    {φ : Module.Dual ℝ E} (hφ : polarFace X (F : Set E) = {φ}) :
    ({φ, -φ} ∪ {ψ | IsEdge (polar X) φ ψ} ∪ -{ψ | IsEdge (polar X) φ ψ} :
      Set (Module.Dual ℝ E)) ⊆ extremePoints ℝ (polar X) :=
  polarStar_subset_aux hX hc hfull hfF hφ

end KalaiD5
