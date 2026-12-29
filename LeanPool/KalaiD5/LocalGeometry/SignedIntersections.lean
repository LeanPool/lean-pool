/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.Geometry.CentralFaces
public import LeanPool.KalaiD5.Geometry.FaceCovers
public import LeanPool.KalaiD5.LocalGeometry.PolarCubeSection

/-!
# Unsigned labels, signed intersections and ridge neighbours

Let `X` be a centred centrally symmetric polytope and `v : ι → E` a choice of antipodal
representatives (`IsAntipodalReps`). The *unsigned labels* of `K` are the `i` with `v i ∈ K` or
`-v i ∈ K` (`unsignedLabels`). For faces `F, G ≠ X`:
* (a) `|L(F)| = f_0(F)` (`IsAntipodalReps.card_unsignedLabels`): a proper face contains at most one
  of `±v i` (`CentralAt.eq_of_mem_of_neg_mem`);
* (b) `F ∩ -G` is a face (`CentralAt.isFaceOf_inter_neg`; `F ∩ G` is `IsFaceOf.inter`), and the
  signed intersections `F ∩ G`, `F ∩ -G` are disjoint (`CentralAt.disjoint_inter_inter_neg`);
* (c) `L(F) ∩ L(G) = L(F ∩ G) ⊔ L(F ∩ -G)` (`IsAntipodalReps.unsignedLabels_inter_eq`,
  `IsAntipodalReps.disjoint_unsignedLabels_inter`), hence
  `f_0(F ∩ G) + f_0(F ∩ -G) = |L(F) ∩ L(G)|` and `f_0(F ∩ G) + f_0(F ∩ -G) + |ι| ≥ f_0(F) + f_0(G)`
  (`IsAntipodalReps.ncard_inter_add_ncard_inter_neg_eq`,
  `IsAntipodalReps.ncard_inter_add_ncard_inter_neg`).

For a full-dimensional `X` with `finrank E ≥ 2`, a facet `F` (rank `finrank E`) and a ridge `R ≤ F`
(rank `finrank E - 1`):
* (a) `R` lies in exactly one facet `G ≠ F` (`CentralAt.existsUnique_ridge_neighbour`, from
  `PolytopeSet.natCard_facets_ge_ridge`), its neighbour across `R`; `F ∩ G = R` is
  `Face.coe_inter_eq_of_rank_eq_add_one`, and `G ≠ -F` (`CentralAt.ridge_neighbour_ne_neg`);
* (b) distinct meeting ridges of `F` have neighbours that are neither equal nor opposite
  (`CentralAt.ridge_neighbour_ne`);
* (c) a facet `G ≠ F` with `F ∩ G = R` is the neighbour across `R`
  (`CentralAt.eq_ridge_neighbour_of_inter_eq`), and a facet `G ≠ -F` with `F ∩ -G = R` is its
  negative (`CentralAt.eq_neg_ridge_neighbour_of_inter_neg_eq`).

The steps are those of the proof of `CentralAt.two_mul_card_add_one_le_natCard_facets`
(`KalaiD5.LocalGeometry.FullFacetBounds`), restated here as lemmas about the neighbours themselves.
Declarations assume only what they use. Everything here is general: no reference to the
dimension-five ambient space.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {ι : Type*}

section Labels

variable [Fintype ι]

open scoped Classical in
/-- The *unsigned labels* `L(K)` of a set `K` for a family `v : ι → E`: the indices `i` with `v i ∈
K` or `-v i ∈ K`. -/
noncomputable def unsignedLabels (v : ι → E) (K : Set E) : Finset ι :=
  Finset.univ.filter fun i ↦ v i ∈ K ∨ -v i ∈ K

omit [Module ℝ E] in
@[simp]
theorem mem_unsignedLabels {v : ι → E} {K : Set E} {i : ι} :
    i ∈ unsignedLabels v K ↔ v i ∈ K ∨ -v i ∈ K := by
  classical
  simp [unsignedLabels]

/-- The vertices of a proper face `K` of `X` correspond to its unsigned labels. -/
private theorem IsAntipodalReps.card_unsignedLabels_of_isFaceOf {v : ι → E}
    (h : IsAntipodalReps X v) (hc : CentralAt 0 X) {K : Set E} (hK : IsFaceOf K X) (hKX : K ≠ X) :
    (unsignedLabels v K).card = (extremePoints ℝ K).ncard := by
  classical
  -- the point of `±v i` lying in `K`
  let f : ι → E := fun i ↦ if v i ∈ K then v i else -v i
  have hboth : ∀ i, v i ∈ K → -v i ∈ K → False := fun i h₁ h₂ ↦
    hKX (hc.eq_of_mem_of_neg_mem hK h₁ h₂)
  have hvv : ∀ i j, v i ≠ -v j := fun i j e ↦
    Set.disjoint_left.1 h.disjoint (mem_range_self i) (by rw [e]; simp)
  have hmemX : ∀ i, f i ∈ extremePoints ℝ X := fun i ↦ by
    rw [h.extremePoints_eq]
    by_cases hi : v i ∈ K
    · simp [f, hi]
    · simp [f, hi]
  have himage : extremePoints ℝ K = f '' (unsignedLabels v K : Set ι) := by
    rw [hK.extremePoints_eq]
    ext x
    simp only [mem_inter_iff, Finset.mem_coe, mem_unsignedLabels, mem_image]
    constructor
    · rintro ⟨hxK, hxX⟩
      rw [h.extremePoints_eq] at hxX
      rcases hxX with ⟨i, rfl⟩ | ⟨i, hi⟩
      · exact ⟨i, Or.inl hxK, by simp [f, hxK]⟩
      · have hx : x = -v i := by rw [hi, neg_neg]
        subst hx
        have hv : v i ∉ K := fun h' ↦ hboth i h' hxK
        exact ⟨i, Or.inr hxK, by simp [f, hv]⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, hmemX i⟩
      by_cases hv : v i ∈ K
      · simp [f, hv]
      · simpa [f, hv] using hi
  have hinj : InjOn f (unsignedLabels v K : Set ι) := by
    intro i _ j _ e
    by_cases hi : v i ∈ K <;> by_cases hj : v j ∈ K <;> simp only [f, hi, hj, ite_true,
      ite_false, neg_inj] at e
    · exact h.injective e
    · exact absurd e (hvv i j)
    · exact absurd e.symm (hvv j i)
    · exact h.injective e
  rw [himage, hinj.ncard_image, ncard_coe_finset]

/-- A face `F ≠ X` has `|L(F)| = f_0(F)` unsigned labels. -/
theorem IsAntipodalReps.card_unsignedLabels {v : ι → E} (h : IsAntipodalReps X v)
    (hc : CentralAt 0 X) {F : Face X} (hFX : (F : Set E) ≠ X) :
    (unsignedLabels v F).card = (extremePoints ℝ (F : Set E)).ncard :=
  h.card_unsignedLabels_of_isFaceOf hc F.isFaceOf hFX

end Labels

/-- The signed intersection `F ∩ -G` of two faces is a face. -/
theorem CentralAt.isFaceOf_inter_neg (hc : CentralAt 0 X) (F G : Face X) :
    IsFaceOf ((F : Set E) ∩ -(G : Set E)) X :=
  F.isFaceOf.inter (hc.isFaceOf_neg G.isFaceOf)

/-- The two signed intersections `F ∩ G` and `F ∩ -G` are disjoint
for a face `G ≠ X`. -/
theorem CentralAt.disjoint_inter_inter_neg (hc : CentralAt 0 X) (F : Face X) {G : Face X}
    (hGX : (G : Set E) ≠ X) : Disjoint ((F : Set E) ∩ G) ((F : Set E) ∩ -(G : Set E)) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← subset_empty_iff,
    ← hc.inter_neg_eq_empty G.isFaceOf hGX]
  exact inter_subset_inter inter_subset_right inter_subset_right

section Labels

variable [Fintype ι] [DecidableEq ι]

omit [Module ℝ E] in
/-- The common unsigned labels of `F` and `G` are those of the two
signed intersections. -/
theorem IsAntipodalReps.unsignedLabels_inter_eq (v : ι → E) (F G : Set E) :
    unsignedLabels v F ∩ unsignedLabels v G =
      unsignedLabels v (F ∩ G) ∪ unsignedLabels v (F ∩ -G) := by
  ext i
  simp only [Finset.mem_inter, Finset.mem_union, mem_unsignedLabels, mem_inter_iff, mem_neg,
    neg_neg]
  tauto

omit [DecidableEq ι] in
/-- For faces `F, G ≠ X`, the unsigned labels of the two signed
intersections are disjoint. -/
theorem IsAntipodalReps.disjoint_unsignedLabels_inter (v : ι → E) (hc : CentralAt 0 X)
    {F G : Face X} (hFX : (F : Set E) ≠ X) (hGX : (G : Set E) ≠ X) :
    Disjoint (unsignedLabels v ((F : Set E) ∩ G))
      (unsignedLabels v ((F : Set E) ∩ -(G : Set E))) := by
  rw [Finset.disjoint_left]
  intro i h₁ h₂
  have hF : ¬ (v i ∈ (F : Set E) ∧ -v i ∈ (F : Set E)) := fun hh ↦
    hFX (hc.eq_of_mem_of_neg_mem F.isFaceOf hh.1 hh.2)
  have hG : ¬ (v i ∈ (G : Set E) ∧ -v i ∈ (G : Set E)) := fun hh ↦
    hGX (hc.eq_of_mem_of_neg_mem G.isFaceOf hh.1 hh.2)
  simp only [mem_unsignedLabels, mem_inter_iff, mem_neg, neg_neg] at h₁ h₂
  tauto

/-- A face meeting a proper face `F` in all of `X` is impossible: `F ∩ K ≠ X`. -/
private theorem inter_ne_of_ne {F : Face X} (hFX : (F : Set E) ≠ X) (K : Set E) :
    (F : Set E) ∩ K ≠ X := fun e ↦
  hFX (Subset.antisymm F.isFaceOf.isExtreme.subset (e.symm.subset.trans inter_subset_left))

/-- `f_0(F ∩ G) + f_0(F ∩ -G) = |L(F) ∩ L(G)|` for faces
`F, G ≠ X`. -/
theorem IsAntipodalReps.ncard_inter_add_ncard_inter_neg_eq {v : ι → E} (h : IsAntipodalReps X v)
    (hc : CentralAt 0 X) {F G : Face X} (hFX : (F : Set E) ≠ X) (hGX : (G : Set E) ≠ X) :
    (extremePoints ℝ ((F : Set E) ∩ G)).ncard +
        (extremePoints ℝ ((F : Set E) ∩ -(G : Set E))).ncard =
      (unsignedLabels v F ∩ unsignedLabels v G).card := by
  rw [IsAntipodalReps.unsignedLabels_inter_eq,
    Finset.card_union_of_disjoint (IsAntipodalReps.disjoint_unsignedLabels_inter v hc hFX hGX),
    h.card_unsignedLabels_of_isFaceOf hc (K := (F : Set E) ∩ G) (F.isFaceOf.inter G.isFaceOf)
      (inter_ne_of_ne hFX _),
    h.card_unsignedLabels_of_isFaceOf hc (K := (F : Set E) ∩ -(G : Set E))
      (hc.isFaceOf_inter_neg F G) (inter_ne_of_ne hFX _)]

omit [DecidableEq ι] in
/-- `f_0(F ∩ G) + f_0(F ∩ -G) + |ι| ≥ f_0(F) + f_0(G)` for faces
`F, G ≠ X`, in `ℕ` without subtraction. -/
theorem IsAntipodalReps.ncard_inter_add_ncard_inter_neg {v : ι → E} (h : IsAntipodalReps X v)
    (hc : CentralAt 0 X) {F G : Face X} (hFX : (F : Set E) ≠ X) (hGX : (G : Set E) ≠ X) :
    (extremePoints ℝ ((F : Set E) ∩ G)).ncard +
        (extremePoints ℝ ((F : Set E) ∩ -(G : Set E))).ncard + Fintype.card ι ≥
      (extremePoints ℝ (F : Set E)).ncard + (extremePoints ℝ (G : Set E)).ncard := by
  classical
  rw [h.ncard_inter_add_ncard_inter_neg_eq hc hFX hGX, ← h.card_unsignedLabels hc hFX,
    ← h.card_unsignedLabels hc hGX, ← Finset.card_union_add_card_inter]
  have := Finset.card_le_univ (unsignedLabels v F ∪ unsignedLabels v G)
  omega

end Labels

/-! ### Ridge neighbours -/

/-- A face of rank `finrank E` of a full-dimensional set is nonempty and proper (as in
`KalaiD5.LocalGeometry.FullFacetBounds`). -/
private theorem nonempty_and_ne_of_rank_eq' (hfull : FullDim X) (hd : 1 ≤ finrank ℝ E)
    {G : Face X} (hG : G.rank = finrank ℝ E) : (G : Set E).Nonempty ∧ (G : Set E) ≠ X := by
  have hne : (G : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff, hG]
    omega
  refine ⟨hne, fun h ↦ ?_⟩
  have := Face.rank_eq_finrank_vectorSpan_add_one G hne
  rw [hG, h, ← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top] at this
  omega

/-- A ridge (rank `finrank E - 1 ≥ 1`) is nonempty. -/
private theorem nonempty_of_ridge {R : Face X} (hd : 2 ≤ finrank ℝ E)
    (hR : R.rank + 1 = finrank ℝ E) : (R : Set E).Nonempty := by
  rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff]
  omega

/-- Pigeonhole for the facets through a ridge: of any three, two are equal. -/
private theorem facets_through_ridge (hX : PolytopeSet X) (hfull : FullDim X)
    {R : Face X} (hR : R.rank + 1 = finrank ℝ E) (hd : 2 ≤ finrank ℝ E) {A B C : Face X}
    (hA : A.rank = finrank ℝ E ∧ R ≤ A) (hB : B.rank = finrank ℝ E ∧ R ≤ B)
    (hC : C.rank = finrank ℝ E ∧ R ≤ C) : A = B ∨ A = C ∨ B = C := by
  have hdX : finrank ℝ (vectorSpan ℝ X) = (finrank ℝ E - 2) + 2 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top]
    omega
  obtain ⟨x, y, -, hxy⟩ := Nat.card_eq_two_iff.1
    (hX.natCard_facets_ge_ridge hdX R (by omega))
  have hmem : ∀ K : Face X, K.rank = finrank ℝ E ∧ R ≤ K → K = x.val ∨ K = y.val := by
    intro K hK
    have : (⟨K, hK.2, by omega⟩ : {F : Face X // R ≤ F ∧ F.rank = finrank ℝ E - 2 + 2}) ∈
        ({x, y} : Set _) := by
      rw [hxy]
      trivial
    rcases this with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  rcases hmem A hA with rfl | rfl <;> rcases hmem B hB with h₁ | h₁ <;>
    rcases hmem C hC with h₂ | h₂ <;> subst h₁ h₂ <;> simp

/-- A ridge `R` of a facet `F` of a full-dimensional polytope lies in
exactly one other facet, the *neighbour* of `F` across `R`. By
`Face.coe_inter_eq_of_rank_eq_add_one` it meets `F` exactly in `R`. -/
theorem CentralAt.existsUnique_ridge_neighbour (hX : PolytopeSet X) (hfull : FullDim X)
    (hd : 2 ≤ finrank ℝ E) {F R : Face X} (hF : F.rank = finrank ℝ E)
    (hR : R.rank + 1 = finrank ℝ E) (hRF : R ≤ F) :
    ∃! G : Face X, G.rank = finrank ℝ E ∧ R ≤ G ∧ G ≠ F := by
  have hdX : finrank ℝ (vectorSpan ℝ X) = (finrank ℝ E - 2) + 2 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top]
    omega
  obtain ⟨x, y, hxy, -⟩ := Nat.card_eq_two_iff.1
    (hX.natCard_facets_ge_ridge hdX R (by omega))
  obtain ⟨G, hG⟩ : ∃ G : Face X, G.rank = finrank ℝ E ∧ R ≤ G ∧ G ≠ F := by
    by_cases hx : x.val = F
    · exact ⟨y.val, by omega, y.property.1, fun hy ↦ hxy (Subtype.ext (hx.trans hy.symm))⟩
    · exact ⟨x.val, by omega, x.property.1, hx⟩
  refine ⟨G, hG, fun G' hG' ↦ ?_⟩
  rcases facets_through_ridge hX hfull hR hd ⟨hG'.1, hG'.2.1⟩ ⟨hG.1, hG.2.1⟩ ⟨hF, hRF⟩ with
    h | h | h
  exacts [h, absurd h hG'.2.2, absurd h hG.2.2]

/-- A facet `G` through a ridge `R` of the facet `F` is not `-F`, since
`R ≠ ∅` while `F ∩ -F = ∅`. -/
theorem CentralAt.ridge_neighbour_ne_neg (hc : CentralAt 0 X) (hfull : FullDim X)
    (hd : 2 ≤ finrank ℝ E) {F R G : Face X} (hF : F.rank = finrank ℝ E)
    (hR : R.rank + 1 = finrank ℝ E) (hRF : R ≤ F) (hRG : R ≤ G) :
    (G : Set E) ≠ -(F : Set E) := by
  intro h
  obtain ⟨x, hx⟩ := nonempty_of_ridge hd hR
  have hempty : (F : Set E) ∩ -(F : Set E) = ∅ :=
    hc.inter_neg_eq_empty F.isFaceOf (nonempty_and_ne_of_rank_eq' hfull (by omega) hF).2
  have : x ∈ (F : Set E) ∩ -(F : Set E) := ⟨hRF hx, h ▸ hRG hx⟩
  rw [hempty] at this
  exact this

/-- If `R ≠ R'` are meeting ridges of the facet `F`, with neighbours
`G` and `G'` across them, then `G ≠ G'` and `G ≠ -G'`. -/
theorem CentralAt.ridge_neighbour_ne (hX : PolytopeSet X) (hc : CentralAt 0 X)
    (hfull : FullDim X) {F G G' R R' : Face X} (hF : F.rank = finrank ℝ E)
    (hG : G.rank = finrank ℝ E) (hG' : G'.rank = finrank ℝ E) (hR : R.rank + 1 = finrank ℝ E)
    (hR' : R'.rank + 1 = finrank ℝ E) (hRR' : R ≠ R') (hmeet : ((R : Set E) ∩ R').Nonempty)
    (hRF : R ≤ F) (hR'F : R' ≤ F) (hRG : R ≤ G) (hR'G' : R' ≤ G') (hGF : G ≠ F)
    (hG'F : G' ≠ F) : (G : Set E) ≠ G' ∧ (G : Set E) ≠ -(G' : Set E) := by
  constructor
  · intro h
    obtain rfl := SetLike.coe_set_eq.1 h
    refine hRR' (SetLike.coe_set_eq.1 ?_)
    rw [← Face.coe_inter_eq_of_rank_eq_add_one hX hRF hRG (by omega) (by omega) hGF.symm,
      ← Face.coe_inter_eq_of_rank_eq_add_one hX hR'F hR'G' (by omega) (by omega) hG'F.symm]
  · intro h
    have hempty : (G : Set E) ∩ -(G : Set E) = ∅ := hc.inter_neg_eq_empty G.isFaceOf
      (nonempty_and_ne_of_rank_eq' hfull (by omega) hG).2
    obtain ⟨x, hxR, hxR'⟩ := hmeet
    have hx : x ∈ (G : Set E) ∩ -(G : Set E) := by
      refine ⟨hRG hxR, ?_⟩
      have : x ∈ (G' : Set E) := hR'G' hxR'
      rwa [← neg_neg (G' : Set E), ← h] at this
    rw [hempty] at hx
    exact hx

/-- A facet `G ≠ F` with `F ∩ G = R` is the neighbour `N` of `F`
across the ridge `R`. -/
theorem CentralAt.eq_ridge_neighbour_of_inter_eq (hX : PolytopeSet X) (hfull : FullDim X)
    (hd : 2 ≤ finrank ℝ E) {F R G N : Face X} (hF : F.rank = finrank ℝ E)
    (hR : R.rank + 1 = finrank ℝ E) (hRF : R ≤ F) (hG : G.rank = finrank ℝ E)
    (hN : N.rank = finrank ℝ E) (hRN : R ≤ N) (hNF : N ≠ F) (hGF : G ≠ F)
    (hFG : (F : Set E) ∩ G = R) : G = N := by
  have hRG : R ≤ G := fun x hx ↦ (hFG ▸ hx : x ∈ (F : Set E) ∩ G).2
  rcases facets_through_ridge hX hfull hR hd ⟨hG, hRG⟩ ⟨hN, hRN⟩ ⟨hF, hRF⟩ with h | h | h
  exacts [h, absurd h hGF, absurd h hNF]

/-- A facet `G ≠ -F` with `F ∩ -G = R` is the negative of the neighbour
`N` of `F` across the ridge `R`. -/
theorem CentralAt.eq_neg_ridge_neighbour_of_inter_neg_eq (hX : PolytopeSet X)
    (hc : CentralAt 0 X) (hfull : FullDim X) (hd : 2 ≤ finrank ℝ E) {F R G N : Face X}
    (hF : F.rank = finrank ℝ E) (hR : R.rank + 1 = finrank ℝ E) (hRF : R ≤ F)
    (hG : G.rank = finrank ℝ E) (hN : N.rank = finrank ℝ E) (hRN : R ≤ N) (hNF : N ≠ F)
    (hGF : (G : Set E) ≠ -(F : Set E)) (hFG : (F : Set E) ∩ -(G : Set E) = R) :
    (G : Set E) = -(N : Set E) := by
  let G' : Face X := ⟨-(G : Set E), hc.isFaceOf_neg G.isFaceOf⟩
  have hG' : G'.rank = finrank ℝ E := (Face.rank_eq_of_coe_eq_neg (F := G) rfl).trans hG
  have hG'F : G' ≠ F := fun e ↦ hGF (by
    have : -(G : Set E) = F := congrArg (fun K : Face X ↦ (K : Set E)) e
    rw [← this, neg_neg])
  have := CentralAt.eq_ridge_neighbour_of_inter_eq hX hfull hd hF hR hRF hG' hN hRN hNF hG'F hFG
  have h' : -(G : Set E) = N := congrArg (fun K : Face X ↦ (K : Set E)) this
  rw [← h', neg_neg]

end KalaiD5
