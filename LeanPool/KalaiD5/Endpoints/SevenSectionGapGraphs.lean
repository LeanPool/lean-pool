/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.SevenPairGap
public import LeanPool.KalaiD5.Endpoints.SevenSectionGap
public import LeanPool.KalaiD5.LocalGeometry.ThreeLineSection
public import LeanPool.KalaiD5.Recognition.FullProducts

/-!
# The equality incidence gap: the two omitted-pair graphs, the assembly and the strict form

`X` is a full-dimensional polytope in a space of dimension `5`, centred at `0`, `F` is a full
facet of `X`, `F^◇ = {φ}`, and `N = {ψ | IsEdge (polar X) φ ψ}`; the polar star is
`S = {φ, -φ} ∪ N ∪ -N`, with `|S| = 2 (e_F + 6)` (`CentralAt.ncard_polarStar`). For an omitted
pair `D` of `F`, `R_D` is the facet of `F` with `V(F) \ V(R_D) = D` and `R_D^◇ = [φ, ψ_D]`. The
corner of two omitted pairs `D₁, D₂` is `ψ₁ + ψ₂ - φ`: a vertex of `X°` outside `{φ, -φ} ∪ N`
which, on `V(F)`, is `1` exactly outside `D₁ ∪ D₂`.

* (v) `CentralAt.twenty_two_le_ncard_extremePoints_polar_of_omittedPairs_eq`: for the graph
  `{ac, bc, d₁d₂, d₃d₄}`, the five corners of disjoint pairs are outside `S` (each complementary
  triple contains a third omitted pair, `CentralAt.add_sub_notMem_neg`) and pairwise distinct
  (their values at `a`, `b` or `d₁`), so `f₀(X°) ≥ 16 + 5`, and `f₀(X°)` is even.
* (vi) `CentralAt.exists_flips_of_omittedPairs_eq`: for the graph `{ac, bc, d₁d₃, d₂d₃}` and
  `f₀(X°) ≤ 20`, `Δ₂(F) ≥ 2` and `u_F ≥ 3` give `g_F ≥ 1`, so `|S| ≥ 18`. Each omitted pair `D` has
  two cross partners; if neither cross corner were in `-N`, the corners `w`, `-w`, `w'` would be
  three vertices of `X°` outside `S`. So one of them is in `-N`, and `ψ_D` is a full flip
  (`CentralAt.apply_eq_neg_one_of_add_sub_eq_neg`).
* `CentralAt.seven_section_gap`: the labels of seven local gap (e), then (v), or evenness, or
  (vi) and the section model (vii) (`CubeSection.coe_rowSpace_eq_of_flips`,
  `IsAntipodalReps.exists_isFullFacet_combEquiv_two_two`) for `v = ![a, b, c, d₁, d₂, d₃, d₄]`.
* `CentralAt.vertexSurplus_add_toricG2_add_one_le_facetSurplus_of_ncard_eq_fourteen`
  (seven section gap strict): at `f₄(X) ≤ 20`, `f₀(X°) = f₄(X) ≤ 20` rules out the first
  alternative and `s(X°) = s(X) ≤ 239 < 267` the second (rec full products (b)).

Each of the last two has an equality-form sibling `..._of_noFullPyramid`, with
`faceCount X ≤ 239` replaced by the hypothesis `hpyr` that no full facet of `X` is a pyramid (and,
for the strict form, `faceCount X ≤ 266`); the `≤ 239` statements are derived from the siblings.

No residual field, no declaration depending on `sorry` and no double polar is used.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- `V S`: the vertices (extreme points) of `S`. -/
local notation "V" => extremePoints ℝ

/-- A duplicate-free list has as many elements as its length. -/
private theorem ncard_setOf_mem_eq_length {α : Type*} {l : List α} (hl : l.Nodup) :
    {x | x ∈ l}.ncard = l.length := by
  classical
  rw [show {x | x ∈ l} = (l.toFinset : Set α) by ext; simp, ncard_coe_finset,
    List.toFinset_card_of_nodup hl]

/-- A duplicate-free list of points of `U \ S` adds its length to `|S|`. -/
private theorem ncard_add_length_le {α : Type*} {S U : Set α} (hU : U.Finite) (hSU : S ⊆ U)
    {l : List α} (hl : l.Nodup) (hlU : ∀ x ∈ l, x ∈ U ∧ x ∉ S) :
    S.ncard + l.length ≤ U.ncard := by
  have hd : Disjoint S {x | x ∈ l} := disjoint_right.2 fun x hx ↦ (hlU x hx).2
  rw [← ncard_setOf_mem_eq_length hl, ← ncard_union_eq hd (hU.subset hSU) (List.finite_toSet l)]
  exact ncard_le_ncard (union_subset hSU fun x hx ↦ (hlU x hx).1) hU

/-- The polar star `{a, -a} ∪ N ∪ -N` is symmetric. -/
private theorem neg_mem_star {G : Type*} [InvolutiveNeg G] {a x : G} {N : Set G}
    (h : x ∈ ({a, -a} ∪ N ∪ -N : Set G)) : -x ∈ ({a, -a} ∪ N ∪ -N : Set G) := by
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_neg, neg_neg,
    neg_eq_iff_eq_neg] at h ⊢
  tauto

/-- The labelled vertex set `{a, b, c, d₁, d₂, d₃, d₄}` has seven elements. -/
private theorem ncard_labels {α : Type*} {a b c d1 d2 d3 d4 : α}
    (hl : [a, b, c, d1, d2, d3, d4].Nodup) : ({a, b, c, d1, d2, d3, d4} : Set α).ncard = 7 := by
  calc ({a, b, c, d1, d2, d3, d4} : Set α).ncard = {x | x ∈ [a, b, c, d1, d2, d3, d4]}.ncard := by
        congr 1
        ext
        simp
    _ = 7 := ncard_setOf_mem_eq_length hl

/-- Seven distinct labels give an injective enumeration `![a, b, c, d₁, d₂, d₃, d₄]`. -/
private theorem injective_labels {α : Type*} {a b c d1 d2 d3 d4 : α}
    (hl : [a, b, c, d1, d2, d3, d4].Nodup) : Function.Injective ![a, b, c, d1, d2, d3, d4] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hl
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- `f₀(X°)` is even (cnt even for the centred centrally symmetric polytope `X°`). -/
private theorem even_ncard_extremePoints_polar [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hc : CentralAt 0 X) (hfull : FullDim X) (h5 : finrank ℝ E = 5) :
    Even (V (polar X)).ncard := by
  have h0 := hc.core_zero hX hfull
  rw [← (hX.polytopeSet_polar h0).natCard_rank_eq_one]
  refine (centralAt_polar hc).even_natCard_rank le_rfl ?_
  rw [← direction_affineSpan, hX.fullDim_polar, AffineSubspace.direction_top, finrank_top,
    Subspace.dual_finrank_eq, h5]
  norm_num

/-- A facet `F` of `X`, in dimension `5`, spans a `4`-dimensional space. -/
private theorem finrank_vectorSpan_facet {F : Face X} (h5 : finrank ℝ E = 5)
    (hF : F.rank = finrank ℝ E) : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 := by
  have hne : (F : Set E).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, ← Face.rank_eq_zero_iff]
    omega
  have := Face.rank_eq_finrank_vectorSpan_add_one F hne
  omega

section Corners

variable [FiniteDimensional ℝ E] (hX : PolytopeSet X) (hc : CentralAt 0 X) (hfull : FullDim X)
  (h5 : finrank ℝ E = 5) {F : Face X} (hfF : IsFullFacet F)
  (h7 : (V (F : Set E)).ncard = 7) {φ : Module.Dual ℝ E}
  (hφ : polarFace X (F : Set E) = {φ})

include hX hc hfull h5 hfF h7 hφ in
/-- An omitted pair `D` of `F` is `V(F) \ V(R)` for a facet `R` of `F` with five vertices, viewed
as a face of `X` (`Face.ofFace`), and `R^◇ = [φ, ψ]` (`CentralAt.exists_polarFace_eq_segment`). -/
private theorem exists_ridge_of_mem_omittedPairs {D : Set E}
    (hD : D ∈ omittedPairs (F : Set E)) :
    ∃ R : Face X, ∃ ψ : Module.Dual ℝ E, R.rank + 1 = finrank ℝ E ∧ R ≤ F ∧
      (V (R : Set E)).ncard = 5 ∧ V (F : Set E) \ V (R : Set E) = D ∧
      polarFace X (R : Set E) = segment ℝ φ ψ := by
  obtain ⟨G, hG, hGn, rfl⟩ := hD
  have hR : (F.ofFace G).rank + 1 = finrank ℝ E := by rw [Face.rank_ofFace, hG, h5]
  have hRF : F.ofFace G ≤ F := G.isFaceOf.isExtreme.subset
  obtain ⟨ψ, hψ⟩ := CentralAt.exists_polarFace_eq_segment hX hc hfull hfF.1 hR hRF hφ
  exact ⟨F.ofFace G, ψ, hR, hRF, by rw [Face.coe_ofFace]; omega, rfl, hψ⟩

omit [FiniteDimensional ℝ E] in
/-- `ψ_D = 1` on `V(F) \ D`, as `ψ_D ∈ R_D^◇` and `V(F) \ D = V(R_D)`. -/
private theorem apply_eq_one_of_ridge {D : Set E} {R : Face X} {ψ : Module.Dual ℝ E}
    (hD : V (F : Set E) \ V (R : Set E) = D) (hψ : polarFace X (R : Set E) = segment ℝ φ ψ) :
    ∀ y ∈ V (F : Set E) \ D, ψ y = 1 := by
  rintro y ⟨hyF, hyD⟩
  rw [← hD, mem_sdiff, not_and, not_not] at hyD
  have hψR : ψ ∈ polarFace X (R : Set E) := by
    rw [hψ]
    exact right_mem_segment ℝ φ ψ
  exact hψR.2 y (extremePoints_subset (hyD hyF))

include hX hc hfull h5 hfF h7 hφ in
/-- **Seven section gap (iii)**: the corner `w = ψ₁ + ψ₂ - φ` of two facets `R₁, R₂` of `F`
with five vertices and disjoint omitted pairs `D₁, D₂` is a vertex of `X°` (a vertex of the square
`E₀^◇`, `E₀ = R₁ ∩ R₂`) outside `{φ, -φ} ∪ N`, and on `V(F)`, `w = 1` exactly outside `D₁ ∪ D₂`:
`ψⱼ ≤ 1` on `X`, and `ψⱼ = 1` on `V(F)` exactly outside `Dⱼ`. -/
private theorem corner_spec {D₁ D₂ : Set E} {R₁ R₂ : Face X} {ψ₁ ψ₂ : Module.Dual ℝ E}
    (hr₁ : R₁.rank + 1 = finrank ℝ E ∧ R₁ ≤ F ∧ (V (R₁ : Set E)).ncard = 5 ∧
      V (F : Set E) \ V (R₁ : Set E) = D₁ ∧ polarFace X (R₁ : Set E) = segment ℝ φ ψ₁)
    (hr₂ : R₂.rank + 1 = finrank ℝ E ∧ R₂ ≤ F ∧ (V (R₂ : Set E)).ncard = 5 ∧
      V (F : Set E) \ V (R₂ : Set E) = D₂ ∧ polarFace X (R₂ : Set E) = segment ℝ φ ψ₂)
    (hD : Disjoint D₁ D₂) :
    ψ₁ + ψ₂ - φ ∈ V (polar X) ∧
      ψ₁ + ψ₂ - φ ∉ ({φ, -φ} ∪ {ψ | IsEdge (polar X) φ ψ} : Set (Module.Dual ℝ E)) ∧
      ∀ y ∈ V (F : Set E), ((ψ₁ + ψ₂ - φ) y = 1 ↔ y ∉ D₁ ∧ y ∉ D₂) := by
  obtain ⟨hR₁, hRF₁, h₁, rfl, hψ₁⟩ := hr₁
  obtain ⟨hR₂, hRF₂, h₂, rfl, hψ₂⟩ := hr₂
  obtain ⟨E₀, hE₀, hrank⟩ :=
    hX.exists_inter_rank_add_two_of_seven h5 h7 hR₁ hR₂ hRF₁ hRF₂ h₁ h₂ hD
  have hne : (E₀ : Set E).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, ← Face.rank_eq_zero_iff]
    omega
  refine ⟨?_, ?_, fun y hy ↦ ?_⟩
  · have hw : ψ₁ + ψ₂ - φ ∈ V (polarFace X (E₀ : Set E)) := by
      rw [CentralAt.extremePoints_polarFace_inter_eq hX hc hfull hfF hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁
        hψ₂ hD hE₀ hrank]
      simp
    exact (isFaceOf_polarFace E₀.isFaceOf.isExtreme.subset).isExtreme
      |>.extremePoints_subset_extremePoints hw
  · simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, not_or]
    exact ⟨⟨CentralAt.add_sub_ne hX hc hfull hfF hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD,
      CentralAt.add_sub_ne_neg hX hc hfull hfF hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD hE₀ hrank hne⟩,
      CentralAt.not_isEdge_polar_add_sub hX hc hfull hfF hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD hE₀
        hrank⟩
  · have hyF : y ∈ (F : Set E) := extremePoints_subset hy
    have hyX : y ∈ X := F.isFaceOf.isExtreme.subset hyF
    have hφy : φ y = 1 := by
      have : φ ∈ polarFace X (F : Set E) := by
        rw [hφ]
        exact mem_singleton φ
      exact this.2 y hyF
    -- on `V(F)`, `ψ = 1` exactly outside `V(F) \ V(R)`, and `ψ ≤ 1`
    have hone : ∀ (R : Face X) (ψ : Module.Dual ℝ E), R.rank + 1 = finrank ℝ E → R ≤ F →
        polarFace X (R : Set E) = segment ℝ φ ψ →
        (ψ y = 1 ↔ y ∉ V (F : Set E) \ V (R : Set E)) ∧ ψ y ≤ 1 := fun R ψ hR hRF hψ ↦ by
      have hVR : V (R : Set E) = (R : Set E) ∩ V X := R.isFaceOf.extremePoints_eq
      refine ⟨?_, ?_⟩
      · rw [CentralAt.apply_eq_one_iff_of_polarFace_eq_segment hX hc hfull hfF.1 hR hRF hφ hψ
          hyF, mem_sdiff, not_and, not_not, hVR]
        exact ⟨fun h _ ↦ ⟨h, F.isFaceOf.isExtreme.extremePoints_subset_extremePoints hy⟩,
          fun h ↦ (h hy).1⟩
      · have hψR : ψ ∈ polarFace X (R : Set E) := by
          rw [hψ]
          exact right_mem_segment ℝ φ ψ
        exact hψR.1 y hyX
    obtain ⟨hi₁, hl₁⟩ := hone R₁ ψ₁ hR₁ hRF₁ hψ₁
    obtain ⟨hi₂, hl₂⟩ := hone R₂ ψ₂ hR₂ hRF₂ hψ₂
    rw [← hi₁, ← hi₂, LinearMap.sub_apply, LinearMap.add_apply, hφy]
    constructor
    · intro h
      constructor <;> linarith
    · rintro ⟨h₁', h₂'⟩
      rw [h₁', h₂']
      norm_num

include hX hc hfull h5 hfF h7 hφ in
/-- **Seven section gap (v)**: if a third omitted pair `D₃` is disjoint from `D₁ ∪ D₂`, the
corner of `D₁, D₂` is a vertex of `X°` outside the polar star `S`
(`CentralAt.add_sub_notMem_neg`). -/
private theorem corner_notMem_polarStar {D₁ D₂ D₃ : Set E} {R₁ R₂ R₃ : Face X}
    {ψ₁ ψ₂ ψ₃ : Module.Dual ℝ E}
    (hr₁ : R₁.rank + 1 = finrank ℝ E ∧ R₁ ≤ F ∧ (V (R₁ : Set E)).ncard = 5 ∧
      V (F : Set E) \ V (R₁ : Set E) = D₁ ∧ polarFace X (R₁ : Set E) = segment ℝ φ ψ₁)
    (hr₂ : R₂.rank + 1 = finrank ℝ E ∧ R₂ ≤ F ∧ (V (R₂ : Set E)).ncard = 5 ∧
      V (F : Set E) \ V (R₂ : Set E) = D₂ ∧ polarFace X (R₂ : Set E) = segment ℝ φ ψ₂)
    (hr₃ : R₃.rank + 1 = finrank ℝ E ∧ R₃ ≤ F ∧ (V (R₃ : Set E)).ncard = 5 ∧
      V (F : Set E) \ V (R₃ : Set E) = D₃ ∧ polarFace X (R₃ : Set E) = segment ℝ φ ψ₃)
    (hD : Disjoint D₁ D₂) (hD₃ : Disjoint D₃ (D₁ ∪ D₂)) :
    ψ₁ + ψ₂ - φ ∈ V (polar X) \ ({φ, -φ} ∪ {ψ | IsEdge (polar X) φ ψ} ∪
        -{ψ | IsEdge (polar X) φ ψ}) ∧
      ∀ y ∈ V (F : Set E), ((ψ₁ + ψ₂ - φ) y = 1 ↔ y ∉ D₁ ∧ y ∉ D₂) := by
  obtain ⟨hV, hS, hy⟩ := corner_spec hX hc hfull h5 hfF h7 hφ hr₁ hr₂ hD
  obtain ⟨hR₁, hRF₁, h₁, rfl, hψ₁⟩ := hr₁
  obtain ⟨hR₂, hRF₂, h₂, rfl, hψ₂⟩ := hr₂
  obtain ⟨hR₃, hRF₃, h₃, rfl, -⟩ := hr₃
  refine ⟨⟨hV, ?_⟩, hy⟩
  rw [mem_union, not_or]
  exact ⟨hS, CentralAt.add_sub_notMem_neg hX hc hfull h5 hfF h7 hφ hR₁ hR₂ hRF₁ hRF₂ hψ₁ hψ₂ hD
    h₁ h₂ hR₃ hRF₃ h₃ hD₃⟩

include hX hc hfull h5 hfF h7 hφ in
/-- **Seven section gap (vi)**, full flips: let `D` have two partners `D', D''` disjoint
from it, all omitted pairs, with a vertex `y₀` of `F` outside `D ∪ D' ∪ D''` and a vertex `y₁` of
`D' \ D''`. If `f₀(X°) < |S| + 3`, then `ψ_D = -1` on `D`. Otherwise neither corner
`w = ψ_D + ψ_{D'} - φ`, `w' = ψ_D + ψ_{D''} - φ` is in `-N`, and `w`, `-w`, `w'` are three distinct
vertices of `X°` outside `S = -S` (`w y₀ = w' y₀ = 1`, and `w y₁ ≠ 1 = w' y₁`). -/
private theorem apply_eq_neg_one_of_partners {D D' D'' : Set E} {R R' R'' : Face X}
    {ψ ψ' ψ'' : Module.Dual ℝ E}
    (hr : R.rank + 1 = finrank ℝ E ∧ R ≤ F ∧ (V (R : Set E)).ncard = 5 ∧
      V (F : Set E) \ V (R : Set E) = D ∧ polarFace X (R : Set E) = segment ℝ φ ψ)
    (hr' : R'.rank + 1 = finrank ℝ E ∧ R' ≤ F ∧ (V (R' : Set E)).ncard = 5 ∧
      V (F : Set E) \ V (R' : Set E) = D' ∧ polarFace X (R' : Set E) = segment ℝ φ ψ')
    (hr'' : R''.rank + 1 = finrank ℝ E ∧ R'' ≤ F ∧ (V (R'' : Set E)).ncard = 5 ∧
      V (F : Set E) \ V (R'' : Set E) = D'' ∧ polarFace X (R'' : Set E) = segment ℝ φ ψ'')
    (hD' : Disjoint D D') (hD'' : Disjoint D D'') {y₀ y₁ : E} (hy₀ : y₀ ∈ V (F : Set E))
    (hy₀D : y₀ ∉ D ∪ D' ∪ D'') (hy₁ : y₁ ∈ D') (hy₁' : y₁ ∉ D'')
    (hlt : (V (polar X)).ncard < ({φ, -φ} ∪ {ψ | IsEdge (polar X) φ ψ} ∪
      -{ψ | IsEdge (polar X) φ ψ} : Set (Module.Dual ℝ E)).ncard + 3) :
    ∀ y ∈ D, ψ y = -1 := by
  obtain ⟨hV', hS', hy'⟩ := corner_spec hX hc hfull h5 hfF h7 hφ hr hr' hD'
  obtain ⟨hV'', hS'', hy''⟩ := corner_spec hX hc hfull h5 hfF h7 hφ hr hr'' hD''
  -- a corner in `-N` makes `ψ_D` a full flip
  have hflip : ∀ {Dₓ : Set E} {Rₓ : Face X} {ψₓ : Module.Dual ℝ E},
      Rₓ.rank + 1 = finrank ℝ E ∧ Rₓ ≤ F ∧ (V (Rₓ : Set E)).ncard = 5 ∧
        V (F : Set E) \ V (Rₓ : Set E) = Dₓ ∧ polarFace X (Rₓ : Set E) = segment ℝ φ ψₓ →
      Disjoint D Dₓ → ψ + ψₓ - φ ∈ -{ψ | IsEdge (polar X) φ ψ} → ∀ y ∈ D, ψ y = -1 :=
    fun hrₓ hDₓ hm ↦ by
      obtain ⟨hR, hRF, h₁, rfl, hψ⟩ := hr
      obtain ⟨hRₓ, hRFₓ, hₓ, rfl, hψₓ⟩ := hrₓ
      exact (CentralAt.apply_eq_neg_one_of_add_sub_eq_neg hX hc hfull h5 hfF h7 hφ hR hRₓ hRF
        hRFₓ hψ hψₓ hDₓ h₁ hₓ (mem_neg.1 hm) (neg_neg _).symm).1
  by_cases hm' : ψ + ψ' - φ ∈ -{ψ | IsEdge (polar X) φ ψ}
  · exact hflip hr' hD' hm'
  by_cases hm'' : ψ + ψ'' - φ ∈ -{ψ | IsEdge (polar X) φ ψ}
  · exact hflip hr'' hD'' hm''
  exfalso
  have hD'F : D' ⊆ V (F : Set E) := hr'.2.2.2.1 ▸ sdiff_subset
  have hy₁D : y₁ ∉ D := fun h ↦ disjoint_left.1 hD' h hy₁
  simp only [mem_union, not_or] at hy₀D
  have h₀' := (hy' y₀ hy₀).2 ⟨hy₀D.1.1, hy₀D.1.2⟩
  have h₀'' := (hy'' y₀ hy₀).2 ⟨hy₀D.1.1, hy₀D.2⟩
  have h₁' : (ψ + ψ' - φ) y₁ ≠ 1 := fun h ↦ ((hy' y₁ (hD'F hy₁)).1 h).2 hy₁
  have h₁'' := (hy'' y₁ (hD'F hy₁)).2 ⟨hy₁D, hy₁'⟩
  have hnS : ∀ w, w ∉ ({φ, -φ} ∪ {ψ | IsEdge (polar X) φ ψ} : Set (Module.Dual ℝ E)) →
      w ∉ -{ψ | IsEdge (polar X) φ ψ} → w ∉ ({φ, -φ} ∪ {ψ | IsEdge (polar X) φ ψ} ∪
        -{ψ | IsEdge (polar X) φ ψ} : Set (Module.Dual ℝ E)) := fun w h h' ↦ by
    rw [mem_union, not_or]
    exact ⟨h, h'⟩
  have hcount := ncard_add_length_le
    (hX.polytopeSet_polar (hc.core_zero hX hfull)).extremePoints_finite
    (CentralAt.polarStar_subset_extremePoints hX hc hfull h5 hfF h7 hφ)
    (l := [ψ + ψ' - φ, -(ψ + ψ' - φ), ψ + ψ'' - φ]) ?_ ?_
  · simp only [List.length_cons, List.length_nil] at hcount
    omega
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨fun h ↦ ?_, fun h ↦ h₁' (h ▸ h₁'')⟩, fun h ↦ ?_⟩
    · have := congrArg (fun χ : Module.Dual ℝ E ↦ χ y₀) h
      simp only [LinearMap.neg_apply, h₀'] at this
      norm_num at this
    · have := congrArg (fun χ : Module.Dual ℝ E ↦ χ y₀) h
      simp only [LinearMap.neg_apply, h₀', h₀''] at this
      norm_num at this
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl)
    · exact ⟨hV', hnS _ hS' hm'⟩
    · refine ⟨?_, fun h ↦ hnS _ hS' hm' ?_⟩
      · rw [← (centralAt_polar hc).neg_extremePoints, mem_neg, neg_neg]
        exact hV'
      have := neg_mem_star h
      rwa [neg_neg] at this
    · exact ⟨hV'', hnS _ hS'' hm''⟩

end Corners

/-- **Seven section gap (v)**, the graph `P₃ ⊔ K₂ ⊔ K₂`: if the omitted pairs of the full
facet `F` (with `e_F = v_F + g_F` and vertices `a, b, c, d₁, d₂, d₃, d₄`) are
`{ac, bc, d₁d₂, d₃d₄}`, then `f₀(X°) ≥ 22`. The five pairs of disjoint omitted pairs have corners
outside the polar star `S` (each complementary triple contains a third omitted pair), distinct
by their values at `a`, `b` or `d₁`; so `f₀(X°) ≥ |S| + 5 = 21 + 2 g_F ≥ 21`
(`PolytopeSet.toricG2_nonneg`), and `f₀(X°)` is even (`CentralAt.even_natCard_rank`). -/
theorem CentralAt.twenty_two_le_ncard_extremePoints_polar_of_omittedPairs_eq
    [FiniteDimensional ℝ E] (hX : PolytopeSet X) (hc : CentralAt 0 X) (hfull : FullDim X)
    (h5 : finrank ℝ E = 5) {F : Face X} (hfF : IsFullFacet F)
    (heq : facetSurplus (F : Set E) = vertexSurplus (F : Set E) + toricG2 (F : Set E))
    {a b c d1 d2 d3 d4 : E} (hl : [a, b, c, d1, d2, d3, d4].Nodup)
    (hV : extremePoints ℝ (F : Set E) = {a, b, c, d1, d2, d3, d4})
    (hO : omittedPairs (F : Set E) = {{a, c}, {b, c}, {d1, d2}, {d3, d4}}) :
    22 ≤ (extremePoints ℝ (polar X)).ncard := by
  obtain ⟨φ, hφ, -, -⟩ := CentralAt.exists_polarFace_eq_singleton hX hc hfull hfF.1
  have h7 : (V (F : Set E)).ncard = 7 := hV ▸ ncard_labels hl
  have hmem : ∀ {D : Set E}, D ∈ ({{a, c}, {b, c}, {d1, d2}, {d3, d4}} : Set (Set E)) →
      D ∈ omittedPairs (F : Set E) := fun hD ↦ hO ▸ hD
  obtain ⟨R₁, ψ₁, r₁⟩ := exists_ridge_of_mem_omittedPairs hX hc hfull h5 hfF h7 hφ
    (hmem (D := {a, c}) (by simp))
  obtain ⟨R₂, ψ₂, r₂⟩ := exists_ridge_of_mem_omittedPairs hX hc hfull h5 hfF h7 hφ
    (hmem (D := {b, c}) (by simp))
  obtain ⟨R₃, ψ₃, r₃⟩ := exists_ridge_of_mem_omittedPairs hX hc hfull h5 hfF h7 hφ
    (hmem (D := {d1, d2}) (by simp))
  obtain ⟨R₄, ψ₄, r₄⟩ := exists_ridge_of_mem_omittedPairs hX hc hfull h5 hfF h7 hφ
    (hmem (D := {d3, d4}) (by simp))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hl
  obtain ⟨⟨hab, hac, had₁, had₂, had₃, had₄⟩, ⟨hbc, hbd₁, hbd₂, hbd₃, hbd₄⟩,
    ⟨hcd₁, hcd₂, hcd₃, hcd₄⟩, ⟨h₁₂, h₁₃, h₁₄⟩, ⟨h₂₃, h₂₄⟩, h₃₄⟩ := hl
  -- the five corners
  have c₁ := corner_notMem_polarStar hX hc hfull h5 hfF h7 hφ r₁ r₃ r₄ (by grind) (by grind)
  have c₂ := corner_notMem_polarStar hX hc hfull h5 hfF h7 hφ r₁ r₄ r₃ (by grind) (by grind)
  have c₃ := corner_notMem_polarStar hX hc hfull h5 hfF h7 hφ r₂ r₃ r₄ (by grind) (by grind)
  have c₄ := corner_notMem_polarStar hX hc hfull h5 hfF h7 hφ r₂ r₄ r₃ (by grind) (by grind)
  have c₅ := corner_notMem_polarStar hX hc hfull h5 hfF h7 hφ r₃ r₄ r₁ (by grind) (by grind)
  -- corners differing at a vertex `y` of `F` are distinct
  have hne : ∀ {D₁ D₂ D₁' D₂' : Set E} {w w' : Module.Dual ℝ E} {y : E}, y ∈ V (F : Set E) →
      (∀ y ∈ V (F : Set E), (w y = 1 ↔ y ∉ D₁ ∧ y ∉ D₂)) →
      (∀ y ∈ V (F : Set E), (w' y = 1 ↔ y ∉ D₁' ∧ y ∉ D₂')) →
      ¬ ((y ∉ D₁ ∧ y ∉ D₂) ↔ (y ∉ D₁' ∧ y ∉ D₂')) → w ≠ w' := by
    rintro D₁ D₂ D₁' D₂' w w' y hy h h' hn rfl
    exact hn ((h y hy).symm.trans (h' y hy))
  have ha : a ∈ V (F : Set E) := by rw [hV]; simp
  have hb : b ∈ V (F : Set E) := by rw [hV]; simp
  have hd₁ : d1 ∈ V (F : Set E) := by rw [hV]; simp
  have hcount := ncard_add_length_le
    (hX.polytopeSet_polar (hc.core_zero hX hfull)).extremePoints_finite
    (CentralAt.polarStar_subset_extremePoints hX hc hfull h5 hfF h7 hφ)
    (l := [ψ₁ + ψ₃ - φ, ψ₁ + ψ₄ - φ, ψ₂ + ψ₃ - φ, ψ₂ + ψ₄ - φ, ψ₃ + ψ₄ - φ]) ?_ ?_
  · have hS := CentralAt.ncard_polarStar hX hc hfull h5 hfF h7 hφ
    have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
    have hg := hFP.toricG2_nonneg (by rw [finrank_vectorSpan_facet h5 hfF.1]; norm_num)
    have hv : vertexSurplus (F : Set E) = 2 := by
      rw [vertexSurplus, h7]
      norm_num
    obtain ⟨k, hk⟩ := even_ncard_extremePoints_polar hX hc hfull h5
    simp only [List.length_cons, List.length_nil] at hcount
    omega
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hne hd₁ c₁.2 c₂.2 (by simp; grind), hne ha c₁.2 c₃.2 (by simp; grind),
      hne ha c₁.2 c₄.2 (by simp; grind), hne ha c₁.2 c₅.2 (by simp; grind)⟩,
      ⟨hne ha c₂.2 c₃.2 (by simp; grind), hne ha c₂.2 c₄.2 (by simp; grind),
      hne ha c₂.2 c₅.2 (by simp; grind)⟩, ⟨hne hd₁ c₃.2 c₄.2 (by simp; grind),
      hne hb c₃.2 c₅.2 (by simp; grind)⟩, hne hb c₄.2 c₅.2 (by simp; grind)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl)
    exacts [c₁.1, c₂.1, c₃.1, c₄.1, c₅.1]

/-- **Seven section gap (vi)**, the graph `P₃ ⊔ P₃ ⊔ K₁`: if the omitted pairs of the full
facet `F` are `{ac, bc, d₁d₃, d₂d₃}` and `f₀(X°) ≤ 20`, then every omitted pair `D` is a full flip:
some `ψ` is `-1` on `D` and `1` on `V(F) \ D` (namely `ψ_D`). The squares `{d₁, d₂, d₃, d₄}` and
`{a, b, c, d₄}` give `Δ₂(F) ≥ 2`, so `g_F = Δ₂(F) + u_F - 2 v_F ≥ 1` by `hu`, and `|S| ≥ 18`; then
each `D` has two cross partners and `apply_eq_neg_one_of_partners` applies at `y₀ = d₄`. The
hypothesis `hu` is seven local gap (b), discharged in `CentralAt.seven_section_gap`. -/
theorem CentralAt.exists_flips_of_omittedPairs_eq [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hc : CentralAt 0 X) (hfull : FullDim X) (h5 : finrank ℝ E = 5) {F : Face X}
    (hfF : IsFullFacet F)
    (heq : facetSurplus (F : Set E) = vertexSurplus (F : Set E) + toricG2 (F : Set E))
    (hu : vertexSurplus (F : Set E) + 1 ≤ charge (F : Set E))
    {a b c d1 d2 d3 d4 : E} (hl : [a, b, c, d1, d2, d3, d4].Nodup)
    (hV : extremePoints ℝ (F : Set E) = {a, b, c, d1, d2, d3, d4})
    (hO : omittedPairs (F : Set E) = {{a, c}, {b, c}, {d1, d3}, {d2, d3}})
    (h20 : (extremePoints ℝ (polar X)).ncard ≤ 20) :
    ∀ D ∈ omittedPairs (F : Set E), ∃ ψ : Module.Dual ℝ E,
      (∀ y ∈ D, ψ y = -1) ∧ ∀ y ∈ extremePoints ℝ (F : Set E) \ D, ψ y = 1 := by
  obtain ⟨φ, hφ, -, -⟩ := CentralAt.exists_polarFace_eq_singleton hX hc hfull hfF.1
  have h7 : (V (F : Set E)).ncard = 7 := hV ▸ ncard_labels hl
  have hmem : ∀ {D : Set E}, D ∈ ({{a, c}, {b, c}, {d1, d3}, {d2, d3}} : Set (Set E)) →
      D ∈ omittedPairs (F : Set E) := fun hD ↦ hO ▸ hD
  obtain ⟨R₁, ψ₁, r₁⟩ := exists_ridge_of_mem_omittedPairs hX hc hfull h5 hfF h7 hφ
    (hmem (D := {a, c}) (by simp))
  obtain ⟨R₂, ψ₂, r₂⟩ := exists_ridge_of_mem_omittedPairs hX hc hfull h5 hfF h7 hφ
    (hmem (D := {b, c}) (by simp))
  obtain ⟨R₃, ψ₃, r₃⟩ := exists_ridge_of_mem_omittedPairs hX hc hfull h5 hfF h7 hφ
    (hmem (D := {d1, d3}) (by simp))
  obtain ⟨R₄, ψ₄, r₄⟩ := exists_ridge_of_mem_omittedPairs hX hc hfull h5 hfF h7 hφ
    (hmem (D := {d2, d3}) (by simp))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hl
  obtain ⟨⟨hab, hac, had₁, had₂, had₃, had₄⟩, ⟨hbc, hbd₁, hbd₂, hbd₃, hbd₄⟩,
    ⟨hcd₁, hcd₂, hcd₃, hcd₄⟩, ⟨h₁₂, h₁₃, h₁₄⟩, ⟨h₂₃, h₂₄⟩, h₃₄⟩ := hl
  -- the two squares give `Δ₂(F) ≥ 2`
  have hFP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  obtain ⟨K₁, hK₁, hVK₁⟩ := hFP.exists_rank_eq_three_of_mem_omittedPairs (by omega)
    (hmem (D := {a, c}) (by simp)) (hmem (D := {b, c}) (by simp))
    (fun h ↦ by
      have : a ∈ ({b, c} : Set E) := by rw [← h]; simp
      simp only [mem_insert_iff, mem_singleton_iff] at this
      grind) ⟨c, by simp⟩
  obtain ⟨K₂, hK₂, hVK₂⟩ := hFP.exists_rank_eq_three_of_mem_omittedPairs (by omega)
    (hmem (D := {d1, d3}) (by simp)) (hmem (D := {d2, d3}) (by simp))
    (fun h ↦ by
      have : d1 ∈ ({d2, d3} : Set E) := by rw [← h]; simp
      simp only [mem_insert_iff, mem_singleton_iff] at this
      grind) ⟨d3, by simp⟩
  have h4 : ∀ {K : Face (F : Set E)} {p q r s : E}, [p, q, r, s].Nodup →
      ({p, q, r, s} : Set E) ⊆ V (K : Set E) → 4 ≤ (V (K : Set E)).ncard := fun {K} _ _ _ _ hn hs ↦
    (ncard_setOf_mem_eq_length hn).symm.le.trans (ncard_le_ncard
      (fun x hx ↦ hs (by simpa using hx)) (K.isFaceOf.polytopeSet hFP).extremePoints_finite)
  have hK : K₁ ≠ K₂ := by
    rintro rfl
    have ha : a ∈ V (K₁ : Set E) := by
      rw [hVK₂, hV]
      simp only [mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff]
      grind
    rw [hVK₁] at ha
    simp at ha
  have hΔ := hFP.two_le_twoFaceExcess hK₁ hK₂ hK
    (h4 (p := d1) (q := d2) (r := d3) (s := d4) (by simp; grind) (by
      rw [hVK₁, hV]
      intro x hx
      simp only [mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff] at hx ⊢
      grind))
    (h4 (p := a) (q := b) (r := c) (s := d4) (by simp; grind) (by
      rw [hVK₂, hV]
      intro x hx
      simp only [mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff] at hx ⊢
      grind))
  -- `g_F ≥ 1`, so `|S| ≥ 18`
  have hg := toricG2_eq_twoFaceExcess (F : Set E)
  rw [finrank_vectorSpan_facet h5 hfF.1, h7, show Nat.choose (4 + 1) 2 = 10 from rfl] at hg
  rw [charge, h7] at hu
  rw [vertexSurplus, h7] at hu heq
  have hS := CentralAt.ncard_polarStar hX hc hfull h5 hfF h7 hφ
  have hlt : (V (polar X)).ncard < ({φ, -φ} ∪ {ψ | IsEdge (polar X) φ ψ} ∪
      -{ψ | IsEdge (polar X) φ ψ} : Set (Module.Dual ℝ E)).ncard + 3 := by
    push_cast at hg hu heq
    omega
  have hd₄ : d4 ∈ V (F : Set E) := by rw [hV]; simp
  intro D hD
  rw [hO] at hD
  simp only [mem_insert_iff, mem_singleton_iff] at hD
  rcases hD with rfl | rfl | rfl | rfl
  · exact ⟨ψ₁, apply_eq_neg_one_of_partners hX hc hfull h5 hfF h7 hφ r₁ r₃ r₄ (by grind)
      (by grind) hd₄ (by simp; grind) (y₁ := d1) (by simp) (by simp; grind) hlt,
      apply_eq_one_of_ridge r₁.2.2.2.1 r₁.2.2.2.2⟩
  · exact ⟨ψ₂, apply_eq_neg_one_of_partners hX hc hfull h5 hfF h7 hφ r₂ r₃ r₄ (by grind)
      (by grind) hd₄ (by simp; grind) (y₁ := d1) (by simp) (by simp; grind) hlt,
      apply_eq_one_of_ridge r₂.2.2.2.1 r₂.2.2.2.2⟩
  · exact ⟨ψ₃, apply_eq_neg_one_of_partners hX hc hfull h5 hfF h7 hφ r₃ r₁ r₂ (by grind)
      (by grind) hd₄ (by simp; grind) (y₁ := a) (by simp) (by simp; grind) hlt,
      apply_eq_one_of_ridge r₃.2.2.2.1 r₃.2.2.2.2⟩
  · exact ⟨ψ₄, apply_eq_neg_one_of_partners hX hc hfull h5 hfF h7 hφ r₄ r₁ r₂ (by grind)
      (by grind) hd₄ (by simp; grind) (y₁ := a) (by simp) (by simp; grind) hlt,
      apply_eq_one_of_ridge r₄.2.2.2.1 r₄.2.2.2.2⟩

/-- **Seven section gap**, equality form: let `X` be a full-dimensional polytope centred at
`0` in a `5`-dimensional space, with `f₀(X) = 14`, such that no full facet of `X` is a pyramid, and
`F` a full facet of `X` with `e_F = v_F + g_F`. Then `f₀(X°) ≥ 22`, or `X°` has a full facet `G`
combinatorially equivalent to `Δ₂ × Δ₂`. This is the sibling of `CentralAt.seven_section_gap`
with `s(X) ≤ 239` replaced by `hpyr`, the only fact it supplies. The labels and the two graphs are
seven local gap (e); the first graph is (v); in the second, `f₀(X°) ≥ 21` gives `22` by
evenness, and otherwise (vi) gives the four full flips, whose values on
`v = ![a, b, c, d₁, d₂, d₃, d₄]` fix the row space (`CubeSection.coe_rowSpace_eq_of_flips`), and
`G = {d₄}^◇` (`IsAntipodalReps.exists_isFullFacet_combEquiv_two_two`). -/
theorem CentralAt.seven_section_gap_of_noFullPyramid [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h14 : (extremePoints ℝ X).ncard = 14)
    (hpyr : ∀ G : Face X, IsFullFacet G → ∀ (R : Set E) (a : E), ¬ IsPyramid (G : Set E) R a)
    {F : Face X} (hfF : IsFullFacet F)
    (heq : facetSurplus (F : Set E) = vertexSurplus (F : Set E) + toricG2 (F : Set E)) :
    22 ≤ (extremePoints ℝ (polar X)).ncard ∨
      ∃ G : Face (polar X), IsFullFacet G ∧
        CombEquiv (G : Set (Module.Dual ℝ E)) (simplexModel 2 ×ˢ simplexModel 2) := by
  obtain ⟨a, b, c, d1, d2, d3, d4, hl, hV, hO | hO⟩ :=
    CentralAt.exists_labels_omittedPairs_of_isFullFacet_of_noFullPyramid hX hfull hc h5 h14
      (hfF.1.trans h5) hpyr hfF heq
  · exact Or.inl (CentralAt.twenty_two_le_ncard_extremePoints_polar_of_omittedPairs_eq hX hc
      hfull h5 hfF heq hl hV hO)
  by_cases h21 : 21 ≤ (V (polar X)).ncard
  · obtain ⟨k, hk⟩ := even_ncard_extremePoints_polar hX hc hfull h5
    left
    omega
  right
  have hu := (CentralAt.vertexSurplus_le_charge_of_ncard_eq_fourteen_of_noFullPyramid hX hfull hc
    h5 h14 (hfF.1.trans h5) hpyr).2 hfF
  have hflips := CentralAt.exists_flips_of_omittedPairs_eq hX hc hfull h5 hfF heq hu hl hV hO
    (by omega)
  obtain ⟨φ, hφ, -, -⟩ := CentralAt.exists_polarFace_eq_singleton hX hc hfull hfF.1
  have hl' := hl
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hl'
  obtain ⟨⟨hab, hac, had₁, had₂, had₃, had₄⟩, ⟨hbc, hbd₁, hbd₂, hbd₃, hbd₄⟩,
    ⟨hcd₁, hcd₂, hcd₃, hcd₄⟩, ⟨h₁₂, h₁₃, h₁₄⟩, ⟨h₂₃, h₂₄⟩, h₃₄⟩ := hl'
  -- the section model (vii) for `v = ![a, b, c, d₁, d₂, d₃, d₄]`
  set v : Fin 7 → E := ![a, b, c, d1, d2, d3, d4] with hv_def
  have hv : Function.Injective v := injective_labels hl
  have hVv : V (F : Set E) = range v := by
    rw [hV, hv_def]
    simp only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union]
  have hrep := IsFullFacet.isAntipodalReps hX hc hfull hfF hv hVv
  have hφv : CubeSection.evalMap v φ = 1 := by
    funext i
    have hφF : φ ∈ polarFace X (F : Set E) := by
      rw [hφ]
      exact mem_singleton φ
    exact hφF.2 _ (extremePoints_subset (hVv ▸ mem_range_self i))
  have hmem : ∀ {D : Set E}, D ∈ ({{a, c}, {b, c}, {d1, d3}, {d2, d3}} : Set (Set E)) →
      D ∈ omittedPairs (F : Set E) := fun hD ↦ hO ▸ hD
  obtain ⟨ψ₁, hψ₁, hψ₁'⟩ := hflips _ (hmem (D := {a, c}) (by simp))
  obtain ⟨ψ₂, hψ₂, hψ₂'⟩ := hflips _ (hmem (D := {b, c}) (by simp))
  obtain ⟨ψ₃, hψ₃, hψ₃'⟩ := hflips _ (hmem (D := {d1, d3}) (by simp))
  obtain ⟨ψ₄, hψ₄, hψ₄'⟩ := hflips _ (hmem (D := {d2, d3}) (by simp))
  rw [hV] at hψ₁' hψ₂' hψ₃' hψ₄'
  have e₁ : CubeSection.evalMap v ψ₁ = ![-1, 1, -1, 1, 1, 1, 1] := by
    funext i
    fin_cases i <;>
      simp only [CubeSection.evalMap_apply, hv_def, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Fin.reduceFinMk, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      first
      | exact hψ₁ _ (by simp)
      | exact hψ₁' _ (by simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; grind)
  have e₂ : CubeSection.evalMap v ψ₂ = ![1, -1, -1, 1, 1, 1, 1] := by
    funext i
    fin_cases i <;>
      simp only [CubeSection.evalMap_apply, hv_def, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Fin.reduceFinMk, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      first
      | exact hψ₂ _ (by simp)
      | exact hψ₂' _ (by simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; grind)
  have e₃ : CubeSection.evalMap v ψ₃ = ![1, 1, 1, -1, 1, -1, 1] := by
    funext i
    fin_cases i <;>
      simp only [CubeSection.evalMap_apply, hv_def, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Fin.reduceFinMk, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      first
      | exact hψ₃ _ (by simp)
      | exact hψ₃' _ (by simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; grind)
  have e₄ : CubeSection.evalMap v ψ₄ = ![1, 1, 1, 1, -1, -1, 1] := by
    funext i
    fin_cases i <;>
      simp only [CubeSection.evalMap_apply, hv_def, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Fin.reduceFinMk, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      first
      | exact hψ₄ _ (by simp)
      | exact hψ₄' _ (by simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; grind)
  obtain ⟨G, -, hG, hT⟩ := hrep.exists_isFullFacet_combEquiv_two_two hX hc hfull h5
    (CubeSection.coe_rowSpace_eq_of_flips (hrep.span_eq_top hX hfull) h5 hφv e₁ e₂ e₃ e₄)
  exact ⟨G, hG, hT⟩

/-- **Seven section gap** (the equality incidence gap): let `X` be a full-dimensional polytope
centred at `0` in a `5`-dimensional space, with `f₀(X) = 14` and `s(X) ≤ 239`, and `F` a full facet
of `X` with `e_F = v_F + g_F`. Then `f₀(X°) ≥ 22`, or `X°` has a full facet `G` combinatorially
equivalent to `Δ₂ × Δ₂`. Derived from the sibling `CentralAt.seven_section_gap_of_noFullPyramid`:
`s(X) ≤ 239` rules out a full pyramid facet (`CentralAt.noFullPyramid_of_faceCount_le_239`). -/
theorem CentralAt.seven_section_gap [FiniteDimensional ℝ E] (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (h14 : (extremePoints ℝ X).ncard = 14) (h239 : faceCount X ≤ 239) {F : Face X}
    (hfF : IsFullFacet F)
    (heq : facetSurplus (F : Set E) = vertexSurplus (F : Set E) + toricG2 (F : Set E)) :
    22 ≤ (extremePoints ℝ (polar X)).ncard ∨
      ∃ G : Face (polar X), IsFullFacet G ∧
        CombEquiv (G : Set (Module.Dual ℝ E)) (simplexModel 2 ×ˢ simplexModel 2) :=
  CentralAt.seven_section_gap_of_noFullPyramid hX hfull hc h5 h14
    (CentralAt.noFullPyramid_of_faceCount_le_239 hX hfull hc h5 h239) hfF heq

namespace CentralAt

/-- **Seven section gap strict**, equality form (the strict incidence gap at twenty facets or
fewer, without `s(X) ≤ 239`): let `X` be a full-dimensional polytope centred at `0` in a
`5`-dimensional space, with `f₀(X) = 14`, `f₄(X) ≤ 20`, `s(X) ≤ 266`, and no full facet a pyramid.
Then every full facet `F` of `X` has `e_F - v_F - g_F ≥ 1`. Sibling of
`CentralAt.vertexSurplus_add_toricG2_add_one_le_facetSurplus_of_ncard_eq_fourteen`, with `s(X) ≤
239`
replaced by `hpyr` and `s(X) ≤ 266`. By seven local gap (c) (sibling form),
`e_F - v_F - g_F ≥ 0`; at equality, `CentralAt.seven_section_gap_of_noFullPyramid` applies. Its
first
alternative fails as `f₀(X°) = f₄(X) ≤ 20` (`natCard_rank_polar` at `(j, k) = (5, 1)`), and its
second as `s(X°) = s(X) ≤ 266 < 267`, by
`CentralAt.two_hundred_sixty_seven_le_faceCount_of_combEquiv_two_two` and `faceCount_polar`. -/
theorem vertexSurplus_add_toricG2_add_one_le_facetSurplus_of_ncard_eq_fourteen_of_noFullPyramid
    [FiniteDimensional ℝ E] (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h14 : (extremePoints ℝ X).ncard = 14)
    (hpyr : ∀ G : Face X, IsFullFacet G → ∀ (R : Set E) (a : E), ¬ IsPyramid (G : Set E) R a)
    (h266 : faceCount X ≤ 266) (h20 : Nat.card {G : Face X // G.rank = 5} ≤ 20) {F : Face X}
    (hfF : IsFullFacet F) :
    vertexSurplus (F : Set E) + toricG2 (F : Set E) + 1 ≤ facetSurplus (F : Set E) := by
  have hle := vertexSurplus_add_toricG2_le_facetSurplus_of_ncard_eq_fourteen_of_noFullPyramid
    hX hfull hc h5 h14 (hfF.1.trans h5) hpyr
  by_contra hlt
  have h0 := hc.core_zero hX hfull
  rcases CentralAt.seven_section_gap_of_noFullPyramid hX hfull hc h5 h14 hpyr hfF (by omega) with
    h22 | ⟨G, hG, hT⟩
  · have h1 := natCard_rank_polar hX h0 (j := 5) (k := 1) (by omega)
    rw [(hX.polytopeSet_polar h0).natCard_rank_eq_one] at h1
    omega
  · have h267 := CentralAt.two_hundred_sixty_seven_le_faceCount_of_combEquiv_two_two
      (hX.polytopeSet_polar h0) hX.fullDim_polar (centralAt_polar hc) hG hT
    rw [faceCount_polar hX hfull hc] at h267
    omega

end CentralAt

/-- **Seven section gap strict** (the strict incidence gap at twenty facets or fewer): if
moreover `f₄(X) ≤ 20`, every full facet `F` of `X` has `e_F - v_F - g_F ≥ 1`. By
seven local gap (c), `e_F - v_F - g_F ≥ 0`; at equality, `CentralAt.seven_section_gap`
applies. Its first alternative fails as `f₀(X°) = f₄(X) ≤ 20` (`natCard_rank_polar` at
`(j, k) = (5, 1)`), and its second as `s(X°) = s(X) ≤ 239 < 267` (rec full products (b),
`faceCount_polar`). The double polar is not used. -/
theorem CentralAt.vertexSurplus_add_toricG2_add_one_le_facetSurplus_of_ncard_eq_fourteen
    [FiniteDimensional ℝ E] (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h5 : finrank ℝ E = 5) (h14 : (extremePoints ℝ X).ncard = 14) (h239 : faceCount X ≤ 239)
    (h20 : Nat.card {G : Face X // G.rank = 5} ≤ 20) {F : Face X} (hfF : IsFullFacet F) :
    vertexSurplus (F : Set E) + toricG2 (F : Set E) + 1 ≤ facetSurplus (F : Set E) :=
  CentralAt.vertexSurplus_add_toricG2_add_one_le_facetSurplus_of_ncard_eq_fourteen_of_noFullPyramid
    hX hfull hc h5 h14 (CentralAt.noFullPyramid_of_faceCount_le_239 hX hfull hc h5 h239)
    (by omega) h20 hfF

end KalaiD5
