/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Hanner.Structure
public import LeanPool.KalaiD5.Recognition.TenPairs
public import LeanPool.KalaiD5.Recognition.TwelveTwelve
public import LeanPool.KalaiD5.Rigidity.Whiteley

/-!
# The bound and recognition in dimension four, and in dimensions at most four

For a full-dimensional polytope `X` centred at `0` in a four-dimensional space:
* `CentralAt.eighty_one_le_faceCount_of_finrank_eq_four`: `81 ≤ s(X)`;
* `CentralAt.hanner_of_faceCount_eq_eighty_one_of_finrank_eq_four`: `s(X) = 81` implies that `X`
  is a geometric Hanner polytope.

Both come from the dichotomy `Hanner X ∨ 81 < s(X)`. With `n` vertices and `m` facets, `n` and
`m` are even and at least `8`. If `n = 8` or `m = 8`, then `X` is a cross-polytope or a
parallelotope, hence Hanner. If `n = 10` or `m = 10`, the claims are the ten-vertex and ten-facet
results of `Recognition/TenPairs`. Otherwise `n, m ≥ 12` and `2 s(X) ≥ 7 n + 7 m - 6 ≥ 162`
(`CentralAt.le_two_mul_faceCount_of_finrank_eq_four`); equality `s(X) = 81` would force
`n = m = 12`, which the twelve-vertex, twelve-facet result excludes.

The consumer form for a polytope `A` centred at `0` in an arbitrary space, with
`k = finrank ℝ (vectorSpan ℝ A) ≤ 4`:
* `CentralAt.three_pow_finrank_le_faceCount_of_finrank_le_four`: `3 ^ k ≤ s(A)`;
* `CentralAt.hannerIn_of_faceCount_eq_three_pow_of_finrank_le_four`: `s(A) = 3 ^ k` implies that
  `A` is a Hanner polytope spanning `span ℝ A`.

`A` is pulled back along the inclusion of `V = vectorSpan ℝ A`, where it is full-dimensional; the
results in dimensions `≤ 3` or `4` apply there, and the conclusions are
transported back by `faceCount_image_of_injective` and `HannerIn.map`. The hypothesis `1 ≤ k` is
replaced by `A.Nonempty`: for `k = 0`, `A = {0}` and the case `d = 0` of the bound in dimension at
most three applies. -/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A set with core point `0` spans the whole space linearly. -/
private theorem span_eq_top_of_core' {X : Set E} (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) :
    Submodule.span ℝ X = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨t, ht, htx⟩ := h0 x
  have := Submodule.smul_mem _ t⁻¹ (Submodule.subset_span htx)
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this

/-- The dichotomy behind the bound in dimension four: a full-dimensional polytope centred at `0` in
a four-dimensional space is Hanner or has strictly more than `81` nonempty faces. -/
private theorem CentralAt.hanner_or_eighty_one_lt_faceCount [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h4 : finrank ℝ E = 4) :
    Hanner X ∨ 81 < faceCount X := by
  have h0 := hc.core_zero hX hfull
  have hvs : finrank ℝ (vectorSpan ℝ X) = 4 := by
    rw [vectorSpan_eq_top_of_core h0, finrank_top, h4]
  have hne : X.Nonempty := hfull.nonempty
  have hn8 := hc.two_mul_finrank_le_ncard_extremePoints hX hfull
  have hm8 := hc.two_mul_finrank_le_natCard_facets hX hfull
  rw [h4] at hn8 hm8
  obtain ⟨a, ha⟩ : Even (extremePoints ℝ X).ncard := by
    rw [← hX.natCard_rank_eq_one]; exact hc.even_natCard_rank le_rfl (by omega)
  obtain ⟨b, hb⟩ : Even (Nat.card {K : Face X // K.rank = 4}) :=
    hc.even_natCard_rank (by omega) (by omega)
  -- from `81 ≤ s` and recognition at `s = 81`
  have of_le (hle : 81 ≤ faceCount X) (heq : faceCount X = 81 → Hanner X) :
      Hanner X ∨ 81 < faceCount X := by
    rcases hle.eq_or_lt with h | h
    · exact Or.inl (heq h.symm)
    · exact Or.inr h
  by_cases hn : (extremePoints ℝ X).ncard = 8
  · left
    have := hc.hannerIn_of_ncard_extremePoints_eq hX hne (by rw [hvs, hn])
    rwa [Hanner, ← span_eq_top_of_core' h0]
  by_cases hm : Nat.card {K : Face X // K.rank = 4} = 8
  · exact Or.inl (hc.hanner_of_natCard_facets_eq hX hfull (by rw [h4, hm]))
  by_cases hn10 : (extremePoints ℝ X).ncard = 10
  · exact of_le (hc.eighty_one_le_faceCount_of_ncard_eq_ten hX hfull h4 hn10)
      (hc.hanner_of_faceCount_eq_eighty_one_of_ncard_eq_ten hX hfull h4 hn10)
  by_cases hm10 : Nat.card {K : Face X // K.rank = 4} = 10
  · exact of_le (hc.eighty_one_le_faceCount_of_natCard_facets_eq_ten hX hfull h4 hm10)
      (hc.hanner_of_faceCount_eq_eighty_one_of_natCard_facets_eq_ten hX hfull h4 hm10)
  right
  have hs := hc.le_two_mul_faceCount_of_finrank_eq_four hX hvs
  by_cases h12 : (extremePoints ℝ X).ncard = 12 ∧ Nat.card {K : Face X // K.rank = 4} = 12
  · exact hc.eighty_one_lt_faceCount_of_ncard_eq_twelve_of_natCard_facets_eq_twelve hX hfull h4
      h12.1 h12.2
  · omega

/-- **The bound in dimension four**: a full-dimensional polytope
centred at `0` in a four-dimensional space has at least `81` nonempty faces. -/
theorem CentralAt.eighty_one_le_faceCount_of_finrank_eq_four [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h4 : finrank ℝ E = 4) :
    81 ≤ faceCount X := by
  rcases hc.hanner_or_eighty_one_lt_faceCount hX hfull h4 with h | h
  · rw [h.faceCount_eq, h4]; norm_num
  · exact h.le

/-- **Recognition in dimension four**: a full-dimensional polytope
centred at `0` in a four-dimensional space with exactly `81` nonempty faces is a geometric Hanner
polytope. -/
theorem CentralAt.hanner_of_faceCount_eq_eighty_one_of_finrank_eq_four [FiniteDimensional ℝ E]
    {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h4 : finrank ℝ E = 4) (hs : faceCount X = 81) : Hanner X := by
  rcases hc.hanner_or_eighty_one_lt_faceCount hX hfull h4 with h | h
  · exact h
  · omega

/-! ### The consumer form in dimensions at most four -/

/-- The pullback of a polytope `A` centred at `0` to `V = vectorSpan ℝ A` along the inclusion:
it is a full-dimensional centred polytope in `V` whose image is `A`. -/
private theorem CentralAt.pullback_vectorSpan {A : Set E} (hA : PolytopeSet A)
    (hc : CentralAt 0 A) (hne : A.Nonempty) :
    let V := vectorSpan ℝ A
    PolytopeSet (V.subtype ⁻¹' A) ∧ FullDim (V.subtype ⁻¹' A) ∧ CentralAt 0 (V.subtype ⁻¹' A) ∧
      V.subtype '' (V.subtype ⁻¹' A) = A := by
  intro V
  have h0 : (0 : E) ∈ A := hc.center_mem hA.convex hne
  have hrange : A ⊆ range V.subtype := fun x hx ↦
    ⟨⟨x, by simpa using vsub_mem_vectorSpan ℝ hx h0⟩, rfl⟩
  have himage : V.subtype '' (V.subtype ⁻¹' A) = A := image_preimage_eq_of_subset hrange
  have hinj : Function.Injective V.subtype := V.injective_subtype
  refine ⟨hA.preimage_of_injective V.subtype.toAffineMap hinj hrange, ?_, ?_, himage⟩
  · have h0' : (V.subtype ⁻¹' A).Nonempty := ⟨0, by simpa using h0⟩
    rw [FullDim, AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ h0']
    apply Submodule.map_injective_of_injective hinj
    have h := AffineMap.map_vectorSpan V.subtype.toAffineMap (s := V.subtype ⁻¹' A)
    rw [LinearMap.coe_toAffineMap, himage] at h
    rw [Submodule.map_subtype_top]
    exact h
  · intro y hy
    have hy' : -(y : E) ∈ A := by simpa [Equiv.pointReflection_apply] using hc _ hy
    rw [mem_preimage]
    convert hy' using 1
    simp [Equiv.pointReflection_apply]

/-- The dichotomy behind the bound in dimension at most four: a nonempty polytope centred at `0` of
dimension at most four is a Hanner polytope spanning `vectorSpan ℝ A`, or has more than `3 ^ dim A`
nonempty faces. -/
private theorem CentralAt.hannerIn_or_three_pow_lt_faceCount {A : Set E} (hA : PolytopeSet A)
    (hc : CentralAt 0 A) (hne : A.Nonempty) (h4 : finrank ℝ (vectorSpan ℝ A) ≤ 4) :
    HannerIn (vectorSpan ℝ A) A ∨ 3 ^ finrank ℝ (vectorSpan ℝ A) < faceCount A := by
  have : FiniteDimensional ℝ (vectorSpan ℝ A) := hA.finiteDimensional_vectorSpan
  obtain ⟨hA', hfull', hc', himage⟩ := hc.pullback_vectorSpan hA hne
  generalize vectorSpan ℝ A = V at *
  have hcount : faceCount A = faceCount (V.subtype ⁻¹' A) := by
    conv_lhs => rw [← himage]
    exact faceCount_image_of_injective V.subtype.toAffineMap V.injective_subtype _
  have hdich : Hanner (V.subtype ⁻¹' A) ∨ 3 ^ finrank ℝ V < faceCount (V.subtype ⁻¹' A) := by
    rcases Nat.lt_or_eq_of_le h4 with h3 | h4'
    · rcases (hc'.three_pow_finrank_le_faceCount_of_finrank_le_three hA' hfull' (by omega)).lt_or_eq
        with h | h
      · exact Or.inr h
      · exact Or.inl
          (hc'.hanner_of_faceCount_eq_three_pow_of_finrank_le_three hA' hfull' (by omega) h.symm)
    · rw [h4']
      exact hc'.hanner_or_eighty_one_lt_faceCount hA' hfull' h4'
  rw [hcount]
  refine hdich.imp (fun h ↦ ?_) id
  have := h.map V.subtype V.injective_subtype
  rwa [Submodule.map_subtype_top, himage] at this

/-- **The bound in dimensions at most four**: a nonempty polytope
`A` centred at `0`, in an arbitrary space, with `k = finrank ℝ (vectorSpan ℝ A) ≤ 4` has at least
`3 ^ k` nonempty faces. -/
theorem CentralAt.three_pow_finrank_le_faceCount_of_finrank_le_four {A : Set E}
    (hA : PolytopeSet A) (hc : CentralAt 0 A) (hne : A.Nonempty)
    (h4 : finrank ℝ (vectorSpan ℝ A) ≤ 4) : 3 ^ finrank ℝ (vectorSpan ℝ A) ≤ faceCount A := by
  rcases hc.hannerIn_or_three_pow_lt_faceCount hA hne h4 with h | h
  · exact h.faceCount_eq.ge
  · exact h.le

/-- **Recognition in dimensions at most four**: a nonempty polytope
`A` centred at `0`, in an arbitrary space, with `k = finrank ℝ (vectorSpan ℝ A) ≤ 4` and exactly
`3 ^ k` nonempty faces is a geometric Hanner polytope spanning `span ℝ A`. -/
theorem CentralAt.hannerIn_of_faceCount_eq_three_pow_of_finrank_le_four {A : Set E}
    (hA : PolytopeSet A) (hc : CentralAt 0 A) (hne : A.Nonempty)
    (h4 : finrank ℝ (vectorSpan ℝ A) ≤ 4) (hs : faceCount A = 3 ^ finrank ℝ (vectorSpan ℝ A)) :
    HannerIn (Submodule.span ℝ A) A := by
  rcases hc.hannerIn_or_three_pow_lt_faceCount hA hne h4 with h | h
  · exact hannerIn_span_iff.1 ⟨_, h⟩
  · omega

end KalaiD5
