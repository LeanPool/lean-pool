/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Rigidity.Induced
public import LeanPool.KalaiD5.Rigidity.LowDimStress
public import LeanPool.KalaiD5.Rigidity.NegativeSector
public import LeanPool.KalaiD5.Rigidity.PairwiseSum

/-!
# Facet-stress injection and several facet pairs

Throughout, `P` is a polytope centred at `0` with `d = dim P ≥ 3` and an antipodal apex choice `a`,
so `B_P` is antipodal (`ApexChoice.IsAntipodal.isAntipodal_twoSkeleton`). For a face `F`, the map
`ι_F` is the signed extension `IsAntipodal.signedExt` along `B_F ⊆ B_P`
(`twoSkeleton_restrict_subset`).

* `filter_mem_stressSpace` (generic): if every bar of the support of a stress `ω` of `B` lies in
  `H` or shares no endpoint with a bar of `H`, the part of `ω` on `H` is a stress of `B`.
* `PolytopeSet.disjoint_map_signedExt_stressSpace`: for facets `F, G` with `G ∉ {F, -F}` and
  `d ≤ 5`, `ι_F S(B_F) ∩ ι_G S(B_G) = 0`. The support of a common element lies in the union of
  the `B_X`, `X = εF ∩ ε'G`; these faces are pairwise vertex-disjoint and have rank `≤ d - 1 ≤ 4`,
  so each restriction is a stress of `B_X` and vanishes.
* `PolytopeSet.finrank_stressSpace_add_finrank_stressSpace_le`,
  `PolytopeSet.finrank_stressSpace_le_finrank_negStressSpace`, `PolytopeSet.toricG2_add_toricG2_le`,
  `PolytopeSet.two_mul_toricG2_add_toricG2_le_toricTau`: the dimension consequences.
* `PolytopeSet.two_mul_sum_toricG2_le`, from
  `two_mul_sum_le_of_pairwise_add_le`.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `B_F ⊆ B_P` for the induced apex choice on a face `F`. -/
theorem twoSkeleton_restrict_subset {P : Set E} (hP : PolytopeSet P) (a : ApexChoice P)
    (F : Face P) : twoSkeleton (F : Set E) (a.restrict F) ⊆ twoSkeleton P a := by
  rw [twoSkeleton_restrict hP a F]
  exact inter_subset_left

/-- `δ_B ω` vanishes at a point which is an endpoint of no bar in the support of `ω`. -/
theorem equilibriumMap_apply_eq_zero {B : Set (Sym2 E)} {ω : B →₀ ℝ} {x : E}
    (h : ∀ e ∈ ω.support, x ∉ (e : Sym2 E)) : equilibriumMap B ω x = 0 := by
  rw [equilibriumMap, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [Finsupp.smul_apply, barRow_apply_of_notMem (h e he), smul_zero]

open Classical in
/-- **Splitting a stress along vertex-disjoint pieces**:
if every bar in the support of a stress `ω` of `B` either lies in `H` or shares no endpoint with
any bar of `H`, then the part of `ω` on `H` is again a stress of `B`. At a vertex of `H` only bars
of `H` contribute; at any other point no bar of `H` contributes. -/
theorem filter_mem_stressSpace {B H : Set (Sym2 E)} {ω : B →₀ ℝ} (hω : ω ∈ stressSpace B)
    (hsep : ∀ e : B, ω e ≠ 0 → (e : Sym2 E) ∉ H → ∀ z ∈ (e : Sym2 E), ∀ e' ∈ H, z ∉ e') :
    ω.filter (fun e : B => (e : Sym2 E) ∈ H) ∈ stressSpace B := by
  classical
  rw [stressSpace, LinearMap.mem_ker] at hω ⊢
  have h0 : equilibriumMap B (ω.filter fun e : B => (e : Sym2 E) ∈ H) =
      -equilibriumMap B (ω.filter fun e : B => (e : Sym2 E) ∉ H) := by
    rw [eq_neg_iff_add_eq_zero, ← map_add, Finsupp.filter_add_filter_not, hω]
  ext x
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hx : ∃ e' ∈ H, x ∈ e'
  · obtain ⟨e', he', hxe'⟩ := hx
    rw [h0, Finsupp.neg_apply, neg_eq_zero]
    refine equilibriumMap_apply_eq_zero fun e he hxe ↦ ?_
    rw [Finsupp.support_filter, Finset.mem_filter, Finsupp.mem_support_iff] at he
    exact hsep e he.1 he.2 x hxe e' he' hxe'
  · refine equilibriumMap_apply_eq_zero fun e he hxe ↦ hx ⟨e, ?_, hxe⟩
    rw [Finsupp.support_filter, Finset.mem_filter] at he
    exact he.2

/-- A face of rank `dim P` (a facet) of a set `P` with `dim P ≥ 1` is proper. -/
theorem Face.coe_ne_of_rank_eq_finrank {P : Set E} (F : Face P)
    (hF : F.rank = finrank ℝ (vectorSpan ℝ P)) (hd : 1 ≤ finrank ℝ (vectorSpan ℝ P)) :
    (F : Set E) ≠ P := by
  intro h
  rcases (F : Set E).eq_empty_or_nonempty with he | hne
  · rw [(Face.rank_eq_zero_iff F).2 he] at hF
    omega
  · have := Face.rank_eq_finrank_vectorSpan_add_one F hne
    rw [h] at this
    omega

/-- Support of a signed extension from a proper face `F` of `P` centred at `0`: every bar on which
`ι_F ω` is nonzero has both endpoints in `F` or both in `-F`. -/
theorem CentralAt.endpoints_of_signedExt_ne_zero {P : Set E} (hc : CentralAt 0 P)
    (hP : PolytopeSet P) {a : ApexChoice P} (hB : IsAntipodal (twoSkeleton P a)) {F : Face P}
    (hFP : (F : Set E) ≠ P) (ω : twoSkeleton (F : Set E) (a.restrict F) →₀ ℝ)
    (e : twoSkeleton P a) (he : hB.signedExt (twoSkeleton_restrict_subset hP a F) ω e ≠ 0) :
    (∀ z ∈ (e : Sym2 E), z ∈ (F : Set E)) ∨ ∀ z ∈ (e : Sym2 E), z ∈ -(F : Set E) := by
  classical
  obtain ⟨e, heB⟩ := e
  rw [hB.signedExt_apply _ (hc.map_neg_notMem_twoSkeleton_restrict a hFP)] at he
  split_ifs at he with h1 h2
  · exact Or.inl fun z hz ↦ (mem_extremePoints_of_mem_twoSkeleton h1 hz).1
  · refine Or.inr fun z hz ↦ Set.mem_neg.2 ?_
    exact (mem_extremePoints_of_mem_twoSkeleton h2 (Sym2.mem_map.2 ⟨z, hz, rfl⟩)).1
  · exact absurd rfl he

namespace PolytopeSet

variable {P : Set E}

/-- Core of the facet stress injection proposition: let `S, T` be distinct facets of `P` centred at
`0`, `dim P ≤ 5`, and `ω` a stress of `B_P` each of whose support bars has both endpoints in `S` or
both in `-S`, and both in `T` or both in `-T`. Then `ω` vanishes on every bar of `B_{S ∩ T}`: the
restriction of `ω` to `B_{S ∩ T}` is a stress (`filter_mem_stressSpace`, since the faces
`±S ∩ ±T` are pairwise vertex-disjoint), and `S ∩ T` has rank `≤ 4`. -/
theorem apply_eq_zero_of_facets (hP : PolytopeSet P) (hc : CentralAt 0 P)
    (hd : 3 ≤ finrank ℝ (vectorSpan ℝ P)) (hd5 : finrank ℝ (vectorSpan ℝ P) ≤ 5)
    (a : ApexChoice P) {ω : twoSkeleton P a →₀ ℝ} (hω : ω ∈ stressSpace (twoSkeleton P a))
    {S T : Face P} (hS : S.rank = finrank ℝ (vectorSpan ℝ P))
    (hT : T.rank = finrank ℝ (vectorSpan ℝ P)) (hST : (S : Set E) ≠ T)
    (hsS : ∀ e : twoSkeleton P a, ω e ≠ 0 →
      (∀ z ∈ (e : Sym2 E), z ∈ (S : Set E)) ∨ ∀ z ∈ (e : Sym2 E), z ∈ -(S : Set E))
    (hsT : ∀ e : twoSkeleton P a, ω e ≠ 0 →
      (∀ z ∈ (e : Sym2 E), z ∈ (T : Set E)) ∨ ∀ z ∈ (e : Sym2 E), z ∈ -(T : Set E))
    (e₀ : twoSkeleton P a) (hS₀ : ∀ z ∈ (e₀ : Sym2 E), z ∈ (S : Set E))
    (hT₀ : ∀ z ∈ (e₀ : Sym2 E), z ∈ (T : Set E)) : ω e₀ = 0 := by
  classical
  let X : Face P := ⟨(S : Set E) ∩ T, S.isFaceOf.inter T.isFaceOf⟩
  -- `X = S ∩ T` is a proper face of the facet `S`, so `rank X ≤ d - 1 ≤ 4`
  have hX4 : X.rank ≤ 4 := by
    have hXS : X < S := by
      refine lt_of_le_of_ne (show (X : Set E) ⊆ S from inter_subset_left) fun h ↦ ?_
      have hST' : S < T := lt_of_le_of_ne
        (show (S : Set E) ⊆ T from fun z hz ↦ (h ▸ hz : z ∈ (X : Set E)).2)
        fun h' ↦ hST (congrArg _ h')
      have := Face.rank_strictMono hP hST'
      omega
    have := Face.rank_strictMono hP hXS
    omega
  have hX0 := Face.stressSpace_twoSkeleton_restrict_of_rank_le_four hP a X hX4
  have hsub := twoSkeleton_restrict_subset hP a X
  have hmemX : ∀ e : twoSkeleton P a, (e : Sym2 E) ∈ twoSkeleton (X : Set E) (a.restrict X) ↔
      ∀ z ∈ (e : Sym2 E), z ∈ (S : Set E) ∧ z ∈ (T : Set E) := fun e ↦ by
    rw [twoSkeleton_restrict hP a X]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨e.2, h⟩⟩
  have hdisj : ∀ (U : Face P), U.rank = finrank ℝ (vectorSpan ℝ P) →
      ∀ z, z ∈ (U : Set E) → z ∈ -(U : Set E) → False := fun U hU z hz hz' ↦ by
    have := hc.inter_neg_eq_empty U.isFaceOf (U.coe_ne_of_rank_eq_finrank hU (by omega))
    exact (this ▸ (⟨hz, hz'⟩ : z ∈ (U : Set E) ∩ -(U : Set E)) : z ∈ (∅ : Set E))
  -- the part of `ω` on `B_X` is a stress of `B_P`
  have hfilt := filter_mem_stressSpace (H := twoSkeleton (X : Set E) (a.restrict X)) hω
    fun e he heX z hz e' he' hze' ↦ heX <| (hmemX e).2 fun w hw ↦ by
      rw [twoSkeleton_restrict hP a X] at he'
      have hzX : z ∈ (S : Set E) ∧ z ∈ (T : Set E) := he'.2 z hze'
      exact ⟨(hsS e he).elim (fun h ↦ h w hw) fun h ↦ (hdisj S hS z hzX.1 (h z hz)).elim,
        (hsT e he).elim (fun h ↦ h w hw) fun h ↦ (hdisj T hT z hzX.2 (h z hz)).elim⟩
  have hsupp : ω.filter (fun e : twoSkeleton P a => (e : Sym2 E) ∈
      twoSkeleton (X : Set E) (a.restrict X)) ∈
      Finsupp.supported ℝ ℝ (range (Set.inclusion hsub)) := by
    rw [Finsupp.mem_supported]
    intro e he
    rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at he
    exact ⟨⟨e, he.2⟩, rfl⟩
  have hzero : ω.filter (fun e : twoSkeleton P a => (e : Sym2 E) ∈
      twoSkeleton (X : Set E) (a.restrict X)) = 0 := by
    have hmem := (map_stressSpace_inclusion hsub).symm ▸ Submodule.mem_inf.2 ⟨hfilt, hsupp⟩
    rwa [hX0, Submodule.map_bot, Submodule.mem_bot] at hmem
  have h₀ : (e₀ : Sym2 E) ∈ twoSkeleton (X : Set E) (a.restrict X) :=
    (hmemX e₀).2 fun z hz ↦ ⟨hS₀ z hz, hT₀ z hz⟩
  rw [← Finsupp.filter_apply_pos (fun e : twoSkeleton P a => (e : Sym2 E) ∈
    twoSkeleton (X : Set E) (a.restrict X)) ω h₀, hzero, Finsupp.coe_zero, Pi.zero_apply]

omit [Module ℝ E] in
/-- Exchanging the roles of `U` and `-U` in "both endpoints in `U` or both in `-U`". -/
private theorem endpoints_neg {U : Set E} {e : Sym2 E}
    (h : (∀ z ∈ e, z ∈ U) ∨ ∀ z ∈ e, z ∈ -U) : (∀ z ∈ e, z ∈ -U) ∨ ∀ z ∈ e, z ∈ -(-U) := by
  rw [neg_neg]
  exact h.symm

/-- **Pairwise separation**: for a polytope `P` centred at `0`
with `3 ≤ dim P ≤ 5`, an antipodal apex choice, and facets `F, G` with `G ∉ {F, -F}`,
`ι_F S(B_F) ∩ ι_G S(B_G) = 0`, where `ι_F` is the signed extension along `B_F ⊆ B_P`. A common
element `ω` is a stress of `B_P` whose support bars have both endpoints in one of the four
pairwise disjoint faces `±F ∩ ±G`; it vanishes on each (`apply_eq_zero_of_facets`). -/
theorem disjoint_map_signedExt_stressSpace (hP : PolytopeSet P) (hc : CentralAt 0 P)
    (hd : 3 ≤ finrank ℝ (vectorSpan ℝ P)) (hd5 : finrank ℝ (vectorSpan ℝ P) ≤ 5)
    {a : ApexChoice P} (ha : a.IsAntipodal) {F G : Face P}
    (hF : F.rank = finrank ℝ (vectorSpan ℝ P)) (hG : G.rank = finrank ℝ (vectorSpan ℝ P))
    (hGF : (G : Set E) ≠ F) (hGnF : (G : Set E) ≠ -(F : Set E)) :
    Disjoint
      ((stressSpace (twoSkeleton (F : Set E) (a.restrict F))).map
        ((ha.isAntipodal_twoSkeleton hc hd).signedExt (twoSkeleton_restrict_subset hP a F)))
      ((stressSpace (twoSkeleton (G : Set E) (a.restrict G))).map
        ((ha.isAntipodal_twoSkeleton hc hd).signedExt (twoSkeleton_restrict_subset hP a G))) := by
  set hB := ha.isAntipodal_twoSkeleton hc hd
  rw [Submodule.disjoint_def]
  rintro ω ⟨ωF, hωF, rfl⟩ ⟨ωG, -, hFG⟩
  have hω := (Submodule.mem_inf.1 (hB.signedExt_mem_negStressSpace
    (twoSkeleton_restrict_subset hP a F) hωF)).1
  have hFP := F.coe_ne_of_rank_eq_finrank hF (by omega)
  have hGP := G.coe_ne_of_rank_eq_finrank hG (by omega)
  have hsF := hc.endpoints_of_signedExt_ne_zero hP hB hFP ωF
  have hsG : ∀ e, hB.signedExt (twoSkeleton_restrict_subset hP a F) ωF e ≠ 0 →
      (∀ z ∈ (e : Sym2 E), z ∈ (G : Set E)) ∨ ∀ z ∈ (e : Sym2 E), z ∈ -(G : Set E) :=
    fun e he ↦ hc.endpoints_of_signedExt_ne_zero hP hB hGP ωG e (hFG ▸ he)
  let nF : Face P := ⟨-(F : Set E), hc.isFaceOf_neg F.isFaceOf⟩
  let nG : Face P := ⟨-(G : Set E), hc.isFaceOf_neg G.isFaceOf⟩
  have hnF : nF.rank = finrank ℝ (vectorSpan ℝ P) := (Face.rank_eq_of_coe_eq_neg rfl).trans hF
  have hnG : nG.rank = finrank ℝ (vectorSpan ℝ P) := (Face.rank_eq_of_coe_eq_neg rfl).trans hG
  have hsnF := fun e he ↦ endpoints_neg (hsF e he)
  have hsnG := fun e he ↦ endpoints_neg (hsG e he)
  have hFnG : (F : Set E) ≠ -(G : Set E) := fun h ↦ hGnF (by rw [h, neg_neg])
  have hnFnG : -(F : Set E) ≠ -(G : Set E) := fun h ↦ hGF (neg_injective h).symm
  ext e
  by_contra hne
  rcases hsF e hne with h1 | h1 <;> rcases hsG e hne with h2 | h2
  · exact hne (apply_eq_zero_of_facets hP hc hd hd5 a hω hF hG (Ne.symm hGF) hsF hsG e h1 h2)
  · exact hne (apply_eq_zero_of_facets (T := nG) hP hc hd hd5 a hω hF hnG hFnG hsF hsnG e h1 h2)
  · exact hne (apply_eq_zero_of_facets (S := nF) hP hc hd hd5 a hω hnF hG (Ne.symm hGnF) hsnF hsG
      e h1 h2)
  · exact hne (apply_eq_zero_of_facets (S := nF) (T := nG) hP hc hd hd5 a hω hnF hnG hnFnG hsnF
      hsnG e h1 h2)

/-- The signed extension maps `S(B_F)` into `S^-(B_P)`. -/
theorem map_signedExt_stressSpace_le (hP : PolytopeSet P) (hc : CentralAt 0 P)
    (hd : 3 ≤ finrank ℝ (vectorSpan ℝ P)) {a : ApexChoice P} (ha : a.IsAntipodal) (F : Face P) :
    (stressSpace (twoSkeleton (F : Set E) (a.restrict F))).map
        ((ha.isAntipodal_twoSkeleton hc hd).signedExt (twoSkeleton_restrict_subset hP a F)) ≤
      negStressSpace (twoSkeleton P a) :=
  Submodule.map_le_iff_le_comap.2 fun _ hω ↦
    (ha.isAntipodal_twoSkeleton hc hd).signedExt_mem_negStressSpace _ hω

/-- For a proper face `F`, the signed extension is injective, so `ι_F S(B_F) ≅ S(B_F)`. -/
theorem finrank_map_signedExt_stressSpace (hP : PolytopeSet P) (hc : CentralAt 0 P)
    (hd : 3 ≤ finrank ℝ (vectorSpan ℝ P)) {a : ApexChoice P} (ha : a.IsAntipodal) (F : Face P)
    (hFP : (F : Set E) ≠ P) :
    finrank ℝ ((stressSpace (twoSkeleton (F : Set E) (a.restrict F))).map
        ((ha.isAntipodal_twoSkeleton hc hd).signedExt (twoSkeleton_restrict_subset hP a F))) =
      finrank ℝ (stressSpace (twoSkeleton (F : Set E) (a.restrict F))) :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
    ((ha.isAntipodal_twoSkeleton hc hd).signedExt_injective _
      (hc.map_neg_notMem_twoSkeleton_restrict a hFP)) _)).symm

/-- **Single face**: for every proper face `F` of `P` (in
particular every facet), `dim S(B_F) ≤ dim S^-(B_P)`. -/
theorem finrank_stressSpace_le_finrank_negStressSpace (hP : PolytopeSet P) (hc : CentralAt 0 P)
    (hd : 3 ≤ finrank ℝ (vectorSpan ℝ P)) {a : ApexChoice P} (ha : a.IsAntipodal) (F : Face P)
    (hFP : (F : Set E) ≠ P) :
    finrank ℝ (stressSpace (twoSkeleton (F : Set E) (a.restrict F))) ≤
      finrank ℝ (negStressSpace (twoSkeleton P a)) := by
  have := (hP.finite_twoSkeleton a).to_subtype
  rw [← finrank_map_signedExt_stressSpace hP hc hd ha F hFP]
  exact Submodule.finrank_mono (map_signedExt_stressSpace_le hP hc hd ha F)

/-- **Sum of two facets**: for facets `F, G` with `G ∉ {F, -F}`
and `3 ≤ dim P ≤ 5`, `dim S(B_F) + dim S(B_G) ≤ dim S^-(B_P)`: the two images are independent
subspaces of `S^-(B_P)` (`disjoint_map_signedExt_stressSpace`). -/
theorem finrank_stressSpace_add_finrank_stressSpace_le (hP : PolytopeSet P) (hc : CentralAt 0 P)
    (hd : 3 ≤ finrank ℝ (vectorSpan ℝ P)) (hd5 : finrank ℝ (vectorSpan ℝ P) ≤ 5)
    {a : ApexChoice P} (ha : a.IsAntipodal) {F G : Face P}
    (hF : F.rank = finrank ℝ (vectorSpan ℝ P)) (hG : G.rank = finrank ℝ (vectorSpan ℝ P))
    (hGF : (G : Set E) ≠ F) (hGnF : (G : Set E) ≠ -(F : Set E)) :
    finrank ℝ (stressSpace (twoSkeleton (F : Set E) (a.restrict F))) +
        finrank ℝ (stressSpace (twoSkeleton (G : Set E) (a.restrict G))) ≤
      finrank ℝ (negStressSpace (twoSkeleton P a)) := by
  have := (hP.finite_twoSkeleton a).to_subtype
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    ((stressSpace (twoSkeleton (F : Set E) (a.restrict F))).map
      ((ha.isAntipodal_twoSkeleton hc hd).signedExt (twoSkeleton_restrict_subset hP a F)))
    ((stressSpace (twoSkeleton (G : Set E) (a.restrict G))).map
      ((ha.isAntipodal_twoSkeleton hc hd).signedExt (twoSkeleton_restrict_subset hP a G)))
  rw [(disjoint_map_signedExt_stressSpace hP hc hd hd5 ha hF hG hGF hGnF).eq_bot, finrank_bot,
    add_zero, finrank_map_signedExt_stressSpace hP hc hd ha F
      (F.coe_ne_of_rank_eq_finrank hF (by omega)),
    finrank_map_signedExt_stressSpace hP hc hd ha G
      (G.coe_ne_of_rank_eq_finrank hG (by omega))] at hsum
  rw [← hsum]
  exact Submodule.finrank_mono
    (sup_le (map_signedExt_stressSpace_le hP hc hd ha F) (map_signedExt_stressSpace_le hP hc hd
      ha G))

/-- **Toric form**: for facets `F, G` with `G ∉ {F, -F}` and
`3 ≤ dim P ≤ 5`, `g₂^tor(F) + g₂^tor(G) ≤ dim S^-(B_P)`. -/
theorem toricG2_add_toricG2_le (hP : PolytopeSet P) (hc : CentralAt 0 P)
    (hd : 3 ≤ finrank ℝ (vectorSpan ℝ P)) (hd5 : finrank ℝ (vectorSpan ℝ P) ≤ 5)
    {a : ApexChoice P} (ha : a.IsAntipodal) {F G : Face P}
    (hF : F.rank = finrank ℝ (vectorSpan ℝ P)) (hG : G.rank = finrank ℝ (vectorSpan ℝ P))
    (hGF : (G : Set E) ≠ F) (hGnF : (G : Set E) ≠ -(F : Set E)) :
    toricG2 (F : Set E) + toricG2 (G : Set E) ≤
      (finrank ℝ (negStressSpace (twoSkeleton P a)) : ℤ) := by
  have h1 : toricG2 (F : Set E) ≤
      (finrank ℝ (stressSpace (twoSkeleton (F : Set E) (a.restrict F))) : ℤ) :=
    (F.isFaceOf.polytopeSet hP).toricG2_le_finrank_stressSpace (a.restrict F)
  have h2 : toricG2 (G : Set E) ≤
      (finrank ℝ (stressSpace (twoSkeleton (G : Set E) (a.restrict G))) : ℤ) :=
    (G.isFaceOf.polytopeSet hP).toricG2_le_finrank_stressSpace (a.restrict G)
  have h3 : ((finrank ℝ (stressSpace (twoSkeleton (F : Set E) (a.restrict F))) +
      finrank ℝ (stressSpace (twoSkeleton (G : Set E) (a.restrict G))) : ℕ) : ℤ) ≤
      (finrank ℝ (negStressSpace (twoSkeleton P a)) : ℤ) := by
    exact_mod_cast finrank_stressSpace_add_finrank_stressSpace_le hP hc hd hd5 ha hF hG hGF hGnF
  push_cast at h3
  linarith

/-- **Dimension five**: for `dim P = 5` and facets `F, G` with
`G ∉ {F, -F}`, `2 (g₂^tor(F) + g₂^tor(G)) ≤ τ(P)`, since `τ(P) = 2 dim S^-(B_P)`. -/
theorem two_mul_toricG2_add_toricG2_le_toricTau (hP : PolytopeSet P) (hc : CentralAt 0 P)
    (h5 : finrank ℝ (vectorSpan ℝ P) = 5) {a : ApexChoice P} (ha : a.IsAntipodal) {F G : Face P}
    (hF : F.rank = finrank ℝ (vectorSpan ℝ P)) (hG : G.rank = finrank ℝ (vectorSpan ℝ P))
    (hGF : (G : Set E) ≠ F) (hGnF : (G : Set E) ≠ -(F : Set E)) :
    2 * (toricG2 (F : Set E) + toricG2 (G : Set E)) ≤ toricTau P := by
  rw [toricTau_eq_two_mul_finrank_negStressSpace hP hc h5 ha]
  have := toricG2_add_toricG2_le hP hc (by omega) (by omega) ha hF hG hGF hGnF
  linarith

/-- For `3 ≤ dim P ≤ 5`, `k ≥ 2` facets `F_1, …, F_k` representing
distinct antipodal pairs, and `A = dim S^-(B_P)`: `2 ∑ g₂^tor(F_i) ≤ k A` if `A` is even and
`2 ∑ g₂^tor(F_i) ≤ k A - k + 2` if `A` is odd (the pairwise-sum bound applied to
`toricG2_add_toricG2_le`). -/
theorem two_mul_sum_toricG2_le (hP : PolytopeSet P) (hc : CentralAt 0 P)
    (hd : 3 ≤ finrank ℝ (vectorSpan ℝ P)) (hd5 : finrank ℝ (vectorSpan ℝ P) ≤ 5)
    {a : ApexChoice P} (ha : a.IsAntipodal) {k : ℕ} (hk : 2 ≤ k) (F : Fin k → Face P)
    (hF : ∀ i, (F i).rank = finrank ℝ (vectorSpan ℝ P))
    (hpair : ∀ i j, i ≠ j → (F j : Set E) ≠ F i ∧ (F j : Set E) ≠ -(F i : Set E)) :
    (Even (finrank ℝ (negStressSpace (twoSkeleton P a)) : ℤ) →
        2 * ∑ i, toricG2 (F i : Set E) ≤ k * (finrank ℝ (negStressSpace (twoSkeleton P a)) : ℤ)) ∧
      (Odd (finrank ℝ (negStressSpace (twoSkeleton P a)) : ℤ) →
        2 * ∑ i, toricG2 (F i : Set E) ≤
          k * (finrank ℝ (negStressSpace (twoSkeleton P a)) : ℤ) - k + 2) := by
  have := two_mul_sum_le_of_pairwise_add_le Finset.univ (fun i ↦ toricG2 (F i : Set E))
    (finrank ℝ (negStressSpace (twoSkeleton P a)) : ℤ)
    (by rwa [Finset.card_univ, Fintype.card_fin])
    fun i _ j _ hij ↦ toricG2_add_toricG2_le hP hc hd hd5 ha (hF i) (hF j) (hpair i j hij).1
      (hpair i j hij).2
  rwa [Finset.card_univ, Fintype.card_fin] at this

end PolytopeSet

end KalaiD5
