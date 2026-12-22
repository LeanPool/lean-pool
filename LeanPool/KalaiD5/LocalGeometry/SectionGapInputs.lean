/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Slack
public import LeanPool.KalaiD5.LocalGeometry.FullSign
public import LeanPool.KalaiD5.LocalGeometry.OmittedPairs

/-!
# General inputs of the equality incidence gap

No dimension is fixed. Write `V(Y)` for `extremePoints ℝ Y`.

* `PolytopeSet.rank_eq_three_of_coe_eq_inter`: the intersection of two distinct faces of rank `4`
  of a polytope with at least three vertices is a face of rank `3`.
* `PolytopeSet.exists_rank_eq_three_of_mem_omittedPairs`: two distinct omitted pairs that meet
  cut out a face of rank `3` with vertex set `V(X) \ (D₁ ∪ D₂)`.
* `PolytopeSet.two_le_twoFaceExcess`: two distinct faces of rank `3` with at least four vertices
  force `Δ₂ ≥ 2`.
* `IsFullFacet.isAntipodalReps`: the vertices of a full facet, indexed injectively, are a choice
  of antipodal representatives.
* `IsAntipodalReps.finrank_le_ncard_of_mem_extremePoints_polar`: a vertex of the polar, seen as a
  cube section, has at least `dim E` tight coordinates.
-/

@[expose] public section

open Set Module Filter Topology Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Rank-`3` intersections -/

namespace PolytopeSet

/-- A face of rank at most `2` of a polytope has at most two vertices. -/
private theorem ncard_extremePoints_le_two (hX : PolytopeSet X) (K : Face X) (hK : K.rank ≤ 2) :
    (extremePoints ℝ (K : Set E)).ncard ≤ 2 := by
  rcases (show K.rank = 0 ∨ K.rank = 1 ∨ K.rank = 2 by omega) with h | h | h
  · rw [(Face.rank_eq_zero_iff K).1 h, extremePoints_empty, ncard_empty]
    omega
  · obtain ⟨v, -, hv⟩ := (Face.rank_eq_one_iff hX K).1 h
    rw [hv, extremePoints_singleton, ncard_singleton]
    omega
  · obtain ⟨v, -, w, -, -, hvw⟩ := (Face.rank_eq_two_iff hX K).1 h
    rw [hvw, extremePoints_segment]
    exact (ncard_insert_le _ _).trans (by rw [ncard_singleton])

/-- Two faces of a polytope, one below the other, with the same rank are equal. -/
private theorem eq_of_le_of_rank_eq (hX : PolytopeSet X) {A B : Face X} (hAB : A ≤ B)
    (h : A.rank = B.rank) : A = B := by
  by_contra hne
  exact absurd h (Face.rank_strictMono hX (lt_of_le_of_ne hAB hne)).ne

/-- **(ii), (vi)**: the intersection `K` of two distinct faces of rank `4`
of a polytope, with at least three vertices, is a face of rank `3`. Its rank is below `4`, as
`K = R₁` would give `R₁ ≤ R₂` and so `R₁ = R₂`, and above `2`, since faces of rank at most `2`
have at most two vertices. -/
theorem rank_eq_three_of_coe_eq_inter (hX : PolytopeSet X) {R₁ R₂ K : Face X}
    (hR₁ : R₁.rank = 4) (hR₂ : R₂.rank = 4) (h12 : R₁ ≠ R₂)
    (hK : (K : Set E) = (R₁ : Set E) ∩ (R₂ : Set E))
    (h3 : 3 ≤ (extremePoints ℝ (K : Set E)).ncard) : K.rank = 3 := by
  have hK₁ : K ≤ R₁ := fun _ hx ↦ (hK ▸ hx : _ ∈ (R₁ : Set E) ∩ R₂).1
  have hK₂ : K ≤ R₂ := fun _ hx ↦ (hK ▸ hx : _ ∈ (R₁ : Set E) ∩ R₂).2
  have hne4 : K.rank ≠ 4 := fun h ↦ h12 <| by
    have hKR : K = R₁ := eq_of_le_of_rank_eq hX hK₁ (h.trans hR₁.symm)
    exact eq_of_le_of_rank_eq hX (hKR ▸ hK₂) (hR₁.trans hR₂.symm)
  have hle : K.rank ≤ R₁.rank := (Face.rank_strictMono hX).monotone hK₁
  have hge : ¬ K.rank ≤ 2 := fun h ↦ by
    have := ncard_extremePoints_le_two hX K h
    omega
  omega

/-- The omitted pair of a face with two vertices fewer than `X` has two elements. -/
private theorem ncard_diff_of_add_two (hX : PolytopeSet X) (G : Face X)
    (hG : (extremePoints ℝ (G : Set E)).ncard + 2 = (extremePoints ℝ X).ncard) :
    (extremePoints ℝ X \ extremePoints ℝ (G : Set E)).ncard = 2 := by
  have hsub : extremePoints ℝ (G : Set E) ⊆ extremePoints ℝ X :=
    G.isFaceOf.isExtreme.extremePoints_subset_extremePoints
  rw [ncard_sdiff hsub (G.isFaceOf.polytopeSet hX).extremePoints_finite]
  omega

/-- **(a), `2`-face clause**: two distinct omitted pairs of a polytope
with at least seven vertices that meet are the omitted pairs of two distinct faces of rank `4`;
their
intersection is a face of rank `3` whose vertices are those of `X` outside `D₁ ∪ D₂`. -/
theorem exists_rank_eq_three_of_mem_omittedPairs (hX : PolytopeSet X)
    (h7 : 7 ≤ (extremePoints ℝ X).ncard) {D₁ D₂ : Set E} (h₁ : D₁ ∈ omittedPairs X)
    (h₂ : D₂ ∈ omittedPairs X) (h12 : D₁ ≠ D₂) (hm : (D₁ ∩ D₂).Nonempty) :
    ∃ K : Face X, K.rank = 3 ∧ extremePoints ℝ (K : Set E) = extremePoints ℝ X \ (D₁ ∪ D₂) := by
  obtain ⟨G₁, hG₁, hc₁, rfl⟩ := h₁
  obtain ⟨G₂, hG₂, hc₂, rfl⟩ := h₂
  have hfin := hX.extremePoints_finite
  have hsub₁ : extremePoints ℝ (G₁ : Set E) ⊆ extremePoints ℝ X :=
    G₁.isFaceOf.isExtreme.extremePoints_subset_extremePoints
  have hG12 : G₁ ≠ G₂ := by
    rintro rfl
    exact h12 rfl
  let K : Face X := ⟨(G₁ : Set E) ∩ G₂, G₁.isFaceOf.inter G₂.isFaceOf⟩
  have hV : extremePoints ℝ (K : Set E) =
      extremePoints ℝ X \ ((extremePoints ℝ X \ extremePoints ℝ (G₁ : Set E)) ∪
        (extremePoints ℝ X \ extremePoints ℝ (G₂ : Set E))) := by
    change extremePoints ℝ (G₁.carrier ∩ G₂.carrier) = _
    rw [G₁.isFaceOf.extremePoints_inter G₂.isFaceOf]
    ext x
    simp only [mem_inter_iff, Set.mem_sdiff, Set.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hsub₁ h1, fun h ↦ h.elim (fun h ↦ h.2 h1) fun h ↦ h.2 h2⟩
    · rintro ⟨hx, h⟩
      exact ⟨not_not.1 fun h1 ↦ h (Or.inl ⟨hx, h1⟩), not_not.1 fun h2 ↦ h (Or.inr ⟨hx, h2⟩)⟩
  refine ⟨K, hX.rank_eq_three_of_coe_eq_inter hG₁ hG₂ hG12 rfl ?_, hV⟩
  rw [hV]
  have hD₁ := ncard_diff_of_add_two hX G₁ hc₁
  have hD₂ := ncard_diff_of_add_two hX G₂ hc₂
  have hu := ncard_union_add_ncard_inter (extremePoints ℝ X \ extremePoints ℝ (G₁ : Set E))
    (extremePoints ℝ X \ extremePoints ℝ (G₂ : Set E)) (hfin.subset sdiff_subset)
    (hfin.subset sdiff_subset)
  have hpos : 0 < ((extremePoints ℝ X \ extremePoints ℝ (G₁ : Set E)) ∩
      (extremePoints ℝ X \ extremePoints ℝ (G₂ : Set E))).ncard :=
    (ncard_pos (hfin.subset (inter_subset_left.trans sdiff_subset))).2 hm
  rw [ncard_sdiff (union_subset sdiff_subset sdiff_subset)
    ((hfin.subset sdiff_subset).union (hfin.subset sdiff_subset))]
  omega

/-- **Part (vi)**: two distinct faces of rank `3` with at least four vertices
each give `Δ₂ ≥ 2`; every term of `Δ₂ = ∑_C (f₀(C) - 3)` is nonnegative
(`three_le_ncard_extremePoints_twoFace`). -/
theorem two_le_twoFaceExcess (hX : PolytopeSet X) {K₁ K₂ : Face X} (hK₁ : K₁.rank = 3)
    (hK₂ : K₂.rank = 3) (h12 : K₁ ≠ K₂) (h₁ : 4 ≤ (extremePoints ℝ (K₁ : Set E)).ncard)
    (h₂ : 4 ≤ (extremePoints ℝ (K₂ : Set E)).ncard) : 2 ≤ twoFaceExcess X := by
  have := hX.finite_face
  have := Fintype.ofFinite {C : Face X // C.rank = 3}
  classical
  rw [twoFaceExcess, finsum_eq_sum_of_fintype]
  have hne : (⟨K₁, hK₁⟩ : {C : Face X // C.rank = 3}) ≠ ⟨K₂, hK₂⟩ := fun h ↦
    h12 (congrArg Subtype.val h)
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun C : {C : Face X // C.rank = 3} ↦ (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3))
    (Finset.subset_univ {⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩}) fun C _ _ ↦ by
      have := hX.three_le_ncard_extremePoints_twoFace C.1 C.2
      omega
  rw [Finset.sum_pair hne] at hsub
  simp only at hsub
  omega

end PolytopeSet

/-! ### Full facets and the tight coordinates of a polar vertex -/

section Polar

variable {ι : Type*}

/-- **(vii), indexing**: if `F` is a full facet of a centred centrally
symmetric full-dimensional polytope `Q`, and `v` enumerates the vertices of `F` injectively, then
`v` is a choice of antipodal representatives of `Q`. The vertices of `Q` lie in `F ∪ -F`; `F` is
proper (its rank is `finrank E`, not `finrank E + 1`), so it is disjoint from `-F`. -/
theorem IsFullFacet.isAntipodalReps [FiniteDimensional ℝ E] {Q : Set E} (_hQ : PolytopeSet Q)
    (hc : CentralAt 0 Q) (hfull : FullDim Q) {F : Face Q} (hF : IsFullFacet F) {v : ι → E}
    (hv : Function.Injective v) (hV : extremePoints ℝ (F : Set E) = range v) :
    IsAntipodalReps Q v := by
  have hFQ : (F : Set E) ≠ Q := by
    intro hFQ
    have hne : (F : Set E).Nonempty := by rw [hFQ]; exact hfull.nonempty
    have h := hF.1
    rw [Face.rank_eq_finrank_vectorSpan_add_one F hne, hFQ, ← direction_affineSpan, hfull,
      AffineSubspace.direction_top, finrank_top] at h
    omega
  have hdisj := hc.inter_neg_eq_empty F.isFaceOf hFQ
  have hext : extremePoints ℝ (F : Set E) = (F : Set E) ∩ extremePoints ℝ Q :=
    F.isFaceOf.extremePoints_eq
  refine ⟨hv, ?_, ?_⟩
  · refine Subset.antisymm (fun x hx ↦ ?_) ?_
    · rcases hF.2 hx with hxF | hxF
      · exact Or.inl (hV ▸ hext ▸ ⟨hxF, hx⟩)
      · refine Or.inr ?_
        have hx' : -x ∈ extremePoints ℝ (F : Set E) := by
          rw [hext]
          exact ⟨by simpa using hxF, by rw [← hc.neg_extremePoints]; simpa using hx⟩
        rw [hV] at hx'
        simpa using hx'
    · rintro x (hx | hx)
      · rw [← hV, hext] at hx
        exact hx.2
      · rw [← hV, hext] at hx
        have h2 : -x ∈ extremePoints ℝ Q := hx.2
        rw [← hc.neg_extremePoints]
        exact Set.mem_neg.2 h2
  · rw [disjoint_left]
    rintro x hx hx'
    have hxF : x ∈ (F : Set E) := by
      rw [← hV, hext] at hx
      exact hx.1
    have hnF : -x ∈ (F : Set E) := by
      rw [Set.mem_neg, ← hV, hext] at hx'
      exact hx'.1
    exact (eq_empty_iff_forall_notMem.1 hdisj) x ⟨hxF, Set.mem_neg.2 hnF⟩

/-- A small multiple of a functional `ξ` can be added to `χ` without leaving the slack of the
coordinates `i ∉ J`: for finitely many strictly positive slacks there is `ε > 0` with
`ε |ξ (v i)| ≤ 1 - |χ (v i)|` for all `i ∉ J`. -/
private theorem exists_pos_mul_abs_le [Finite ι] {v : ι → E} {χ ξ : Module.Dual ℝ E}
    (hχ : ∀ i, |χ (v i)| ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, |χ (v i)| ≠ 1 → ε * |ξ (v i)| ≤ 1 - |χ (v i)| := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, |χ (v i)| ≠ 1 → ε * |ξ (v i)| ≤ 1 - |χ (v i)| := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : |χ (v i)| = 1
    · simp [hi]
    · have hδ : 0 < 1 - |χ (v i)| := sub_pos.2 (lt_of_le_of_ne (hχ i) hi)
      have hlim : Tendsto (fun ε : ℝ ↦ ε * |ξ (v i)|) (𝓝 0) (𝓝 0) := by
        exact (by fun_prop : Continuous fun ε : ℝ ↦ ε * |ξ (v i)|).tendsto' 0 0 (by simp)
      exact Filter.Eventually.mono
        (nhdsWithin_le_nhds (hlim.eventually (ge_mem_nhds hδ))) fun ε hε _ ↦ hε
  obtain ⟨ε, hε, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨ε, hεpos, hε⟩

namespace IsAntipodalReps

/-- **(vii), rank argument**: a vertex `χ` of the polar of `Q`, a cube
section `{φ | |φ (v i)| ≤ 1 for all i}` (`IsAntipodalReps.polar_eq`), has at least `dim E` tight
coordinates `|χ (v i)| = 1`. Otherwise the map `ξ ↦ (ξ (v i))` on the tight coordinates has a
nonzero kernel vector `ξ` (rank–nullity, with `dim E^* = dim E`), and `χ ± ε ξ` stays in the
polar for a small `ε > 0`, which contradicts extremality of `χ`. -/
theorem finrank_le_ncard_of_mem_extremePoints_polar [FiniteDimensional ℝ E] [Finite ι]
    {Q : Set E} {v : ι → E} (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q)
    {χ : Module.Dual ℝ E} (hχ : χ ∈ extremePoints ℝ (polar Q)) :
    finrank ℝ E ≤ {i | |χ (v i)| = 1}.ncard := by
  classical
  have hpolar := h.polar_eq hQ
  have hle : ∀ i, |χ (v i)| ≤ 1 := by
    have := hχ.1
    rw [hpolar] at this
    exact this
  by_contra hlt
  have hlt := not_le.1 hlt
  set J : Set ι := {i | |χ (v i)| = 1} with hJ
  have : Fintype J := Fintype.ofFinite J
  let T : Module.Dual ℝ E →ₗ[ℝ] (J → ℝ) := LinearMap.pi fun j : J ↦ Module.Dual.eval ℝ E (v j)
  have hrank := LinearMap.finrank_range_add_finrank_ker T
  have hdual : finrank ℝ (Module.Dual ℝ E) = finrank ℝ E := Subspace.dual_finrank_eq
  have hrange : finrank ℝ (LinearMap.range T) ≤ J.ncard :=
    calc finrank ℝ (LinearMap.range T) ≤ finrank ℝ (J → ℝ) := Submodule.finrank_le _
      _ = Fintype.card J := Module.finrank_fintype_fun_eq_card ℝ
      _ = J.ncard := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hker : 0 < finrank ℝ (LinearMap.ker T) := by omega
  obtain ⟨⟨ξ, hξT⟩, hξ0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hker
  have hξ0' : ξ ≠ 0 := fun h0 ↦ hξ0 (Subtype.ext h0)
  have hξJ : ∀ i, |χ (v i)| = 1 → ξ (v i) = 0 := fun i hi ↦ by
    have := congrFun (LinearMap.mem_ker.1 hξT) ⟨i, hi⟩
    simpa [T] using this
  obtain ⟨ε, hε, hεle⟩ := exists_pos_mul_abs_le (ξ := ξ) hle
  have key : ∀ σ : ℝ, |σ| = ε → χ + σ • ξ ∈ polar Q := fun σ hσ ↦ by
    rw [hpolar]
    intro i
    by_cases hi : |χ (v i)| = 1
    · simp [hξJ i hi, hi]
    · have := hεle i hi
      calc |(χ + σ • ξ) (v i)| = |χ (v i) + σ * ξ (v i)| := by simp
        _ ≤ |χ (v i)| + |σ| * |ξ (v i)| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ 1 := by rw [hσ]; linarith
  have h1 := key ε (abs_of_pos hε)
  have h2 := key (-ε) (by rw [abs_neg, abs_of_pos hε])
  have hmem : χ ∈ openSegment ℝ (χ + ε • ξ) (χ + (-ε) • ξ) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have hεξ : ε • ξ = 0 := by simpa using hχ.2 h1 h2 hmem
  exact hξ0' ((smul_eq_zero.1 hεξ).resolve_left hε.ne')

end IsAntipodalReps

end Polar

end KalaiD5
