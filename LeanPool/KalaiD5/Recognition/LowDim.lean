/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Antipodes
public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.Geometry.SupportFunctionals
public import LeanPool.KalaiD5.Hanner.Count
public import LeanPool.KalaiD5.Hanner.Parallelotope
public import LeanPool.KalaiD5.Hanner.Segments

/-!
# The bound and recognition in dimensions at most three

For a full-dimensional polytope `X` centred at `0` in a space `E` of dimension `d ≤ 3`:
* `CentralAt.three_pow_finrank_le_faceCount_of_finrank_le_three`: `3 ^ d ≤ s(X)`;
* `CentralAt.hanner_of_faceCount_eq_three_pow_of_finrank_le_three`: `s(X) = 3 ^ d` implies that
  `X` is a geometric Hanner polytope.

Both come from one dichotomy (`CentralAt.hanner_or_three_pow_lt_faceCount`): either `X` is Hanner,
so `s(X) = 3 ^ d` (`Hanner.faceCount_eq`), or `3 ^ d < s(X)`. With `n` vertices and `m` facets,
`n, m ≥ 2d` and both are even. If `n = 2d` or `m = 2d`, then `X` is Hanner
(`CentralAt.hannerIn_of_ncard_extremePoints_eq`, `CentralAt.hanner_of_natCard_facets_eq`).
Otherwise `n, m ≥ 2d + 2`, and `s(X)` is `n + 1` for `d = 1`, `2n + 1` for `d = 2`
(`PolytopeSet.natCard_polygon_edges`) and `2 f_1 + 3` with `f_1 = n + m - 2` for `d = 3`
(`PolytopeSet.euler_three`).

The case `d = 0` needs no hypothesis `1 ≤ d`: then `X = {0}`, which is Hanner by `HannerIn.zero`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- The nonempty faces of a `d`-polytope are those of rank `1` to `d + 1`. -/
private theorem faceCount_eq_sum_natCard_rank_Icc (hX : PolytopeSet X) {d : ℕ}
    (h : finrank ℝ (vectorSpan ℝ X) = d) :
    faceCount X = ∑ k ∈ Finset.Icc 1 (d + 1), Nat.card {K : Face X // K.rank = k} := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite (Face X)
  have hcard : ∀ k, Nat.card {K : Face X // K.rank = k} =
      (Finset.univ.filter fun K : Face X ↦ K.rank = k).card := fun k ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hne : ∀ K : Face X, (K : Set E).Nonempty ↔ K.rank ≠ 0 := fun K ↦ by
    rw [Ne, Face.rank_eq_zero_iff, ← Ne, ← ne_empty_iff_nonempty]
  have h1 : faceCount X = (Finset.univ.filter fun K : Face X ↦ K.rank ≠ 0).card := by
    rw [faceCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [hne]
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := Face.rank) (t := Finset.Icc 1 (d + 1))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hcard, Finset.filter_filter]
    congr 1
    ext K
    have := (Finset.mem_Icc.1 hk).1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro K hK
    have := Face.rank_le hX K
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hK ⊢
    rw [Finset.mem_Icc]
    omega

/-- A full-dimensional polytope centred at `0` in a zero-dimensional space is `{0}`. -/
private theorem CentralAt.eq_singleton_of_finrank_eq_zero [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h0 : finrank ℝ E = 0) :
    X = {0} := by
  have : Subsingleton E := Module.finrank_zero_iff.1 h0
  exact Set.eq_singleton_iff_unique_mem.2
    ⟨hc.center_mem hX.convex hfull.nonempty, fun x _ ↦ Subsingleton.elim _ _⟩

/-- A set with core point `0` spans the whole space linearly. -/
private theorem span_eq_top_of_core (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) :
    Submodule.span ℝ X = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨t, ht, htx⟩ := h0 x
  have := Submodule.smul_mem _ t⁻¹ (Submodule.subset_span htx)
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this

/-- The dichotomy behind the bound in dimension at most three: a full-dimensional polytope centred
at `0` in a space of dimension at most `3` is Hanner or has strictly more than `3 ^ d` nonempty
faces. -/
private theorem CentralAt.hanner_or_three_pow_lt_faceCount [FiniteDimensional ℝ E]
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h3 : finrank ℝ E ≤ 3) :
    Hanner X ∨ 3 ^ finrank ℝ E < faceCount X := by
  classical
  by_cases hd0 : finrank ℝ E = 0
  · left
    rw [hc.eq_singleton_of_finrank_eq_zero hX hfull hd0]
    have : Subsingleton E := Module.finrank_zero_iff.1 hd0
    rw [Hanner, Subsingleton.elim (⊤ : Submodule ℝ E) ⊥]
    exact HannerIn.zero
  have h0 := hc.core_zero hX hfull
  have hvs : finrank ℝ (vectorSpan ℝ X) = finrank ℝ E := by
    rw [vectorSpan_eq_top_of_core h0, finrank_top]
  have hne : X.Nonempty := hfull.nonempty
  have hn2 := hc.two_mul_finrank_le_ncard_extremePoints hX hfull
  have hm2 := hc.two_mul_finrank_le_natCard_facets hX hfull
  have hn1 : (extremePoints ℝ X).ncard = Nat.card {K : Face X // K.rank = 1} :=
    hX.natCard_rank_eq_one.symm
  obtain ⟨a, ha⟩ : Even (extremePoints ℝ X).ncard := by
    rw [hn1]; exact hc.even_natCard_rank le_rfl (by omega)
  obtain ⟨b, hb⟩ : Even (Nat.card {K : Face X // K.rank = finrank ℝ E}) :=
    hc.even_natCard_rank (by omega) (by omega)
  by_cases hn : (extremePoints ℝ X).ncard = 2 * finrank ℝ E
  · left
    have := hc.hannerIn_of_ncard_extremePoints_eq hX hne (by rw [hvs, hn])
    rwa [Hanner, ← span_eq_top_of_core h0]
  by_cases hm : Nat.card {K : Face X // K.rank = finrank ℝ E} = 2 * finrank ℝ E
  · exact Or.inl (hc.hanner_of_natCard_facets_eq hX hfull hm)
  right
  have hs := faceCount_eq_sum_natCard_rank_Icc hX hvs
  have htop : Nat.card {K : Face X // K.rank = finrank ℝ E + 1} = 1 :=
    PolytopeSet.natCard_rank_eq_finrank_add_one hX hne hvs
  rw [hn1] at ha
  obtain hd | hd | hd : finrank ℝ E = 1 ∨ finrank ℝ E = 2 ∨ finrank ℝ E = 3 := by omega
  · rw [hd] at hs hn hn2 hm2 hm htop hb ⊢
    rw [show Finset.Icc 1 (1 + 1) = {1, 2} by decide] at hs
    simp [Finset.sum_insert] at hs htop
    omega
  · have hedge := hX.natCard_polygon_edges (by rw [hvs, hd])
    rw [hd] at hs hn hn2 hm2 hm htop hb ⊢
    rw [show Finset.Icc 1 (2 + 1) = {1, 2, 3} by decide] at hs
    simp [Finset.sum_insert] at hs htop
    omega
  · have heul := hX.euler_three (by rw [hvs, hd])
    rw [hd] at hs hn hn2 hm2 hm htop hb ⊢
    rw [show Finset.Icc 1 (3 + 1) = {1, 2, 3, 4} by decide] at hs
    simp [Finset.sum_insert] at hs htop
    omega

/-- **The bound in dimensions at most three**: a full-dimensional
polytope centred at `0` in a space of dimension at most `3` has at least `3 ^ finrank ℝ E`
nonempty faces. -/
theorem CentralAt.three_pow_finrank_le_faceCount_of_finrank_le_three [FiniteDimensional ℝ E]
    {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h3 : finrank ℝ E ≤ 3) : 3 ^ finrank ℝ E ≤ faceCount X := by
  rcases hc.hanner_or_three_pow_lt_faceCount hX hfull h3 with h | h
  · exact h.faceCount_eq.ge
  · exact h.le

/-- **Recognition in dimensions at most three**: a
full-dimensional polytope centred at `0` in a space of dimension at most `3` with exactly
`3 ^ finrank ℝ E` nonempty faces is a geometric Hanner polytope. -/
theorem CentralAt.hanner_of_faceCount_eq_three_pow_of_finrank_le_three [FiniteDimensional ℝ E]
    {X : Set E} (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X)
    (h3 : finrank ℝ E ≤ 3) (hs : faceCount X = 3 ^ finrank ℝ E) : Hanner X := by
  rcases hc.hanner_or_three_pow_lt_faceCount hX hfull h3 with h | h
  · exact h
  · omega

end KalaiD5
