/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Dean, Haley Havard, Elizabeth
   Hawkins, Patch Heard, Andrew Lott, Alex Rice, "Notes and computations on forbidden
   differences", arXiv:2508.03650, https://arxiv.org/abs/2508.03650. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See the Lean Pool project card for the upstream source.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Int.Interval
public import LeanPool.ForbiddenDifferences.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Ruzsa's Limit and Realization Theorem for Forbidden Differences

Formalizes Ruzsa's limit and realization theorem relating the asymptotic density of the finitary
extremal counting function `D(X, N)` (`forbidDiffMax X N`) to the intersectivity measure `μ(X)`
(`intersectivityMeasure X`) for every subset `X ⊆ ℤ`.

## Main declarations

- `forbidDensityLimsup`, `forbidDensityLimsup_def`, `forbidDensityLimsup_nonneg`,
  `forbidDensityLimsup_le_one`: the upper limit `limsup_{N → ∞} D(X, N) / N` and its `[0, 1]`
  bounds.
- `prefixCardIcc_le_forbidDiffMax`, `upperNaturalDensity_le_forbidDensityLimsup`,
  `intersectivityMeasure_le_limsup_forbidDiffMax_div`: upper bound `μ(X) ≤ forbidDensityLimsup X`.
- `limsup_mul_le_forbidDiffMax`, `tendsto_forbidDiffMax_div_limsup`: finitary density-threshold
  estimate `δ N ≤ D(X, N)` and convergence of `D(X, N) / N` to `forbidDensityLimsup X`.
- `goodDyadic`, `goodDyadic_def`, `mem_goodDyadic_iff`, `goodDyadic_nonempty`,
  `goodDyadic_split`, `ExtendsTo`, `extendsTo_def`, `extendsTo_singleton_of_mem_goodDyadic`,
  `exists_dyadic_tower`, `exists_natDiffFree_pair_max_density_ge`,
  `forbidDensityLimsup_le_intersectivityMeasure`: dyadic block extension and infinite-pigeonhole
  construction of an integer `X`-set realizing upper density at least `δ`.
- `tendsto_forbidDiffMax_div`, `exists_natDiffFree_upperNaturalDensity_eq`,
  `isIntersective_iff_tendsto_zero`: limit convergence `D(X, N) / N → μ(X)`, existence of an
  `X`-set `A ⊆ ℕ` with `upperNaturalDensity A = μ(X)`, and intersectivity characterization.

## Source correspondence

Corresponds to `arXiv:2508.03650` (`ForbiddenDifferencesPaper4.tex`), Section 2 (Preliminaries,
Ruzsa's limit and realization theorem and its dyadic-block pigeonhole proof).

## Formalization Notes

None.
-/

public section

namespace ForbiddenDifferences

section LimsupUpperBound

/-- Upper limit of the finitary extremal ratios $D(X, N) / N$ as $N \to \infty$. -/
noncomputable def forbidDensityLimsup (X : Set ℤ) : ℝ :=
  Filter.limsup (fun N : ℕ ↦ (forbidDiffMax X N : ℝ) / (N : ℝ)) Filter.atTop

/-- Definitional unfolding of `forbidDensityLimsup`. -/
theorem forbidDensityLimsup_def (X : Set ℤ) :
    forbidDensityLimsup X =
      Filter.limsup (fun N : ℕ ↦ (forbidDiffMax X N : ℝ) / (N : ℝ)) Filter.atTop := by
  rfl

private lemma forbidDiffMax_div_nonneg (X : Set ℤ) (N : ℕ) :
    0 ≤ (forbidDiffMax X N : ℝ) / (N : ℝ) := by
  positivity

private lemma forbidDiffMax_div_le_one (X : Set ℤ) (N : ℕ) :
    (forbidDiffMax X N : ℝ) / (N : ℝ) ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [← div_self hpos.ne']
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (forbidDiffMax_le_self X N)) hpos.le

private lemma isBoundedUnder_forbidDiffMax_div (X : Set ℤ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ ↦ (forbidDiffMax X N : ℝ) / (N : ℝ)) :=
  Filter.isBoundedUnder_of ⟨1, forbidDiffMax_div_le_one X⟩

private lemma isCoboundedUnder_forbidDiffMax_div (X : Set ℤ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ ↦ (forbidDiffMax X N : ℝ) / (N : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (forbidDiffMax_div_nonneg X)

/-- The upper limit `forbidDensityLimsup X` is always nonnegative. -/
theorem forbidDensityLimsup_nonneg (X : Set ℤ) : 0 ≤ forbidDensityLimsup X :=
  Filter.le_limsup_of_frequently_le
    (Filter.Frequently.of_forall (forbidDiffMax_div_nonneg X))
    (isBoundedUnder_forbidDiffMax_div X)

/-- The upper limit `forbidDensityLimsup X` is always at most `1`. -/
theorem forbidDensityLimsup_le_one (X : Set ℤ) : forbidDensityLimsup X ≤ 1 :=
  Filter.limsup_le_of_le (isCoboundedUnder_forbidDiffMax_div X)
    (Filter.Eventually.of_forall (forbidDiffMax_div_le_one X))

/-- Every positive-integer `X`-set has prefix count on `{1, ..., N}` bounded above by
`forbidDiffMax X N`. -/
theorem prefixCardIcc_le_forbidDiffMax {X : Set ℤ} {A : Set ℕ} (hA : IsNatDiffFree X A)
    (N : ℕ) :
    Dynamics.prefixCardIcc A N ≤ forbidDiffMax X N := by
  classical
  rw [Dynamics.prefixCardIcc_eq_card_filter]
  refine card_le_forbidDiffMax (Finset.filter_subset _ _) ?_
  refine (isDiffFreeFinset_iff_natDiffFree X _ fun n hn ↦ ?_).mpr ?_
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  · exact hA.mono_set fun n hn ↦ (Finset.mem_filter.mp hn).2

/-- Every positive-integer `X`-set has upper natural density at most `forbidDensityLimsup X`. -/
theorem upperNaturalDensity_le_forbidDensityLimsup {X : Set ℤ} {A : Set ℕ}
    (hA : IsNatDiffFree X A) :
    Dynamics.upperNaturalDensity A ≤ forbidDensityLimsup X := by
  refine Dynamics.upperNaturalDensity_le_of_eventually_le_limsup
    (isBoundedUnder_forbidDiffMax_div X) (by rw [forbidDensityLimsup_def]) ?_
  refine Filter.Eventually.of_forall fun N ↦ ?_
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (prefixCardIcc_le_forbidDiffMax hA N)) (Nat.cast_nonneg N)

/-- Upper bound for Ruzsa's intersectivity measure: `μ(X) ≤ limsup_{N → ∞} D(X, N) / N`. -/
theorem intersectivityMeasure_le_limsup_forbidDiffMax_div (X : Set ℤ) :
    intersectivityMeasure X ≤ forbidDensityLimsup X :=
  intersectivityMeasure_le_of_forall fun _ hA ↦ upperNaturalDensity_le_forbidDensityLimsup hA

end LimsupUpperBound

section FinitaryDensityThreshold

private lemma lt_forbidDiffMax_of_eps (X : Set ℤ) {N : ℕ} (hN : 0 < N) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hεδ : ε < 2 * forbidDensityLimsup X) :
    (forbidDensityLimsup X - ε) * (N : ℝ) < (forbidDiffMax X N : ℝ) := by
  let δ : ℝ := forbidDensityLimsup X
  have hfreq : ∃ᶠ N' : ℕ in Filter.atTop, δ - ε / 4 < (forbidDiffMax X N' : ℝ) / (N' : ℝ) := by
    refine Filter.frequently_lt_of_lt_limsup (isCoboundedUnder_forbidDiffMax_div X) ?_
    rw [← forbidDensityLimsup_def]
    linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * (N : ℝ) / ε)
  obtain ⟨N', hN'K, hN'⟩ := Filter.frequently_atTop.mp hfreq K
  have hN'_gt : 4 * (N : ℝ) / ε < (N' : ℝ) := lt_of_lt_of_le hK (Nat.cast_le.mpr hN'K)
  have h4N_lt : 4 * (N : ℝ) < (N' : ℝ) := by
    have hmul : 4 * (N : ℝ) < (N' : ℝ) * ε := (div_lt_iff₀ hε0).mp hN'_gt
    have hN'_pos : (0 : ℝ) < (N' : ℝ) := by
      have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      nlinarith
    nlinarith
  have hN_le_N' : N ≤ N' := by
    have hlt_real : (N : ℝ) < (N' : ℝ) := by
      have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      linarith
    exact le_of_lt (Nat.cast_lt.mp hlt_real)
  have hN'_pos : 0 < N' := lt_of_lt_of_le hN hN_le_N'
  have hN'_pos_real : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr hN'_pos
  obtain ⟨A', hA'sub, hA'free, hA'card⟩ := exists_forbidDiffMax X N'
  have hA'_gt : (δ - ε / 4) * (N' : ℝ) < (A'.card : ℝ) := by
    rw [hA'card]
    exact (lt_div_iff₀ hN'_pos_real).mp hN'
  let m : ℕ := N' / N
  have hm_pos : 0 < m := Nat.div_pos hN_le_N' hN
  have hmN_le : m * N ≤ N' := Nat.div_mul_le_self N' N
  have hN'_lt : N' < m * N + N := by
    have hdiv : m * N + N' % N = N' := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod N' N
    have hmod := Nat.mod_lt N' hN
    omega
  let A'' : Finset ℕ := A'.filter (· ≤ m * N)
  have hA'_sub_union : A' ⊆ A'' ∪ Finset.Icc (m * N + 1) N' := by
    intro x hx
    by_cases hxm : x ≤ m * N
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hxm⟩)
    · refine Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, ?_⟩)
      exact (Finset.mem_Icc.mp (hA'sub hx)).2
  have htail_card : (Finset.Icc (m * N + 1) N').card ≤ N := by
    rw [Nat.card_Icc]
    omega
  have hcard_le : A'.card ≤ A''.card + N := by
    calc A'.card ≤ (A'' ∪ Finset.Icc (m * N + 1) N').card := Finset.card_le_card hA'_sub_union
      _ ≤ A''.card + (Finset.Icc (m * N + 1) N').card := Finset.card_union_le _ _
      _ ≤ A''.card + N := Nat.add_le_add_left htail_card _
  have hA''_gt : (m : ℝ) * ((δ - ε / 2) * (N : ℝ)) < (A''.card : ℝ) := by
    have hN_lt_eps : (N : ℝ) < (ε / 4) * (N' : ℝ) := by
      have hmul : 4 * (N : ℝ) < (N' : ℝ) * ε := (div_lt_iff₀ hε0).mp hN'_gt
      linarith
    have h1 : (δ - ε / 2) * (N' : ℝ) < (A'.card : ℝ) - (N : ℝ) := by linarith
    have h2 : (A'.card : ℝ) - (N : ℝ) ≤ (A''.card : ℝ) := by
      have hcast : (A'.card : ℝ) ≤ (A''.card : ℝ) + (N : ℝ) := by exact_mod_cast hcard_le
      linarith
    have hδε2_pos : 0 < δ - ε / 2 := by linarith
    have hmN_real : ((m * N : ℕ) : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hmN_le
    have h3 : (m : ℝ) * ((δ - ε / 2) * (N : ℝ)) ≤ (δ - ε / 2) * (N' : ℝ) := by
      calc (m : ℝ) * ((δ - ε / 2) * (N : ℝ))
          = (δ - ε / 2) * ((m * N : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (δ - ε / 2) * (N' : ℝ) := mul_le_mul_of_nonneg_left hmN_real hδε2_pos.le
    linarith
  let f : ℕ → ℕ := fun x ↦ (x - 1) / N
  have hmaps : (A'' : Set ℕ).MapsTo f (Finset.range m) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hA'sub hx.1)).1
    have hlt : x - 1 < N * m := by
      rw [Nat.mul_comm]
      omega
    exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hlt)
  have hsum_eq : A''.card = ∑ r ∈ Finset.range m, (A''.filter (fun x ↦ f x = r)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hex : ∃ r ∈ Finset.range m,
      (δ - ε / 2) * (N : ℝ) < ((A''.filter (fun x ↦ f x = r)).card : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hsum_le : (A''.card : ℝ) ≤ (m : ℝ) * ((δ - ε / 2) * (N : ℝ)) := by
      rw [hsum_eq, Nat.cast_sum]
      calc ∑ r ∈ Finset.range m, ((A''.filter (fun x ↦ f x = r)).card : ℝ)
          ≤ ∑ _r ∈ Finset.range m, (δ - ε / 2) * (N : ℝ) :=
            Finset.sum_le_sum fun r hr ↦ hnot r hr
        _ = (m : ℝ) * ((δ - ε / 2) * (N : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  obtain ⟨r, _, hr_gt⟩ := hex
  let R : Finset ℕ := A''.filter (fun x ↦ f x = r)
  let B : Finset ℕ := R.image (· - r * N)
  have hR_bounds : ∀ x ∈ R, r * N + 1 ≤ x ∧ x ≤ r * N + N := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_filter] at hx
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hA'sub hx.1.1)).1
    have hfx : (x - 1) / N = r := hx.2
    have hdiv : r * N + (x - 1) % N = x - 1 := by
      rw [Nat.mul_comm, ← hfx]
      exact Nat.div_add_mod (x - 1) N
    have hmod := Nat.mod_lt (x - 1) hN
    omega
  have hB_sub : B ⊆ Finset.Icc 1 N := by
    intro y hy
    obtain ⟨x, hxR, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h1, h2⟩ := hR_bounds x hxR
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hB_free : IsDiffFreeFinset X B := by
    have hR_free : IsDiffFreeFinset X R :=
      hA'free.subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    exact hR_free.shift_sub (r * N) fun x hx ↦ by
      have hrx := (hR_bounds x hx).1
      omega
  have hInj : Set.InjOn (· - r * N) (R : Set ℕ) := by
    intro a ha b hb heq
    have ha1 := (hR_bounds a ha).1
    have hb1 := (hR_bounds b hb).1
    dsimp only at heq
    omega
  have hB_card : B.card = R.card := Finset.card_image_of_injOn hInj
  have hR_le_D : (R.card : ℝ) ≤ (forbidDiffMax X N : ℝ) := by
    rw [← hB_card]
    exact_mod_cast card_le_forbidDiffMax hB_sub hB_free
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlt_eps : (δ - ε) * (N : ℝ) < (δ - ε / 2) * (N : ℝ) := by
    nlinarith
  linarith

/-- Finitary density-threshold estimate: for every `N > 0`, `forbidDensityLimsup X * N ≤ D(X, N)`.
-/
theorem limsup_mul_le_forbidDiffMax (X : Set ℤ) (N : ℕ) (hN : 0 < N) :
    forbidDensityLimsup X * (N : ℝ) ≤ (forbidDiffMax X N : ℝ) := by
  rcases eq_or_lt_of_le (forbidDensityLimsup_nonneg X) with h0 | hpos
  · rw [← h0, zero_mul]
    exact Nat.cast_nonneg _
  · by_contra hlt
    push Not at hlt
    let d : ℝ := forbidDensityLimsup X * (N : ℝ) - (forbidDiffMax X N : ℝ)
    have hd : 0 < d := sub_pos.mpr hlt
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let ε : ℝ := min (d / (2 * (N : ℝ))) (min (1 / 2) (forbidDensityLimsup X))
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 :=
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
    have hεδ : ε < 2 * forbidDensityLimsup X := by
      have h1 : ε ≤ forbidDensityLimsup X :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hbound := lt_forbidDiffMax_of_eps X hN hε0 hε1 hεδ
    have hεN : ε * (N : ℝ) ≤ d / 2 := by
      have hle : ε ≤ d / (2 * (N : ℝ)) := min_le_left _ _
      calc ε * (N : ℝ) ≤ (d / (2 * (N : ℝ))) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hle hN_pos.le
        _ = d / 2 := by field_simp
    linarith

/-- Convergence of the finitary ratios `D(X, N) / N` to `forbidDensityLimsup X` as `N → ∞`. -/
theorem tendsto_forbidDiffMax_div_limsup (X : Set ℤ) :
    Filter.Tendsto (fun N : ℕ ↦ (forbidDiffMax X N : ℝ) / (N : ℝ)) Filter.atTop
      (nhds (forbidDensityLimsup X)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hupp : ∀ᶠ N : ℕ in Filter.atTop,
      (forbidDiffMax X N : ℝ) / (N : ℝ) < forbidDensityLimsup X + ε := by
    refine Filter.eventually_lt_of_limsup_lt ?_ (isBoundedUnder_forbidDiffMax_div X)
    rw [← forbidDensityLimsup_def]
    linarith
  have hlow : ∀ᶠ N : ℕ in Filter.atTop,
      forbidDensityLimsup X ≤ (forbidDiffMax X N : ℝ) / (N : ℝ) := by
    refine (Filter.eventually_ge_atTop 1).mono fun N hN ↦ ?_
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    exact (le_div_iff₀ hN_pos).mpr (limsup_mul_le_forbidDiffMax X N hN)
  refine (hupp.and hlow).mono fun N ⟨h1, h2⟩ ↦ ?_
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end FinitaryDensityThreshold

section DyadicExtension

/-- The finite collection of `X`-sets `B ⊆ {1, ..., 2^j}` of cardinality at least `δ * 2^j`. -/
noncomputable def goodDyadic (X : Set ℤ) (δ : ℝ) (j : ℕ) : Finset (Finset ℕ) :=
  @Finset.filter (Finset ℕ)
    (fun B ↦ IsDiffFreeFinset X B ∧ δ * (2 ^ j : ℝ) ≤ (B.card : ℝ))
    (Classical.decPred _) (Finset.Icc 1 (2 ^ j)).powerset

/-- Definitional unfolding of `goodDyadic`. -/
theorem goodDyadic_def (X : Set ℤ) (δ : ℝ) (j : ℕ) :
    goodDyadic X δ j =
      @Finset.filter (Finset ℕ)
        (fun B ↦ IsDiffFreeFinset X B ∧ δ * (2 ^ j : ℝ) ≤ (B.card : ℝ))
        (Classical.decPred _) (Finset.Icc 1 (2 ^ j)).powerset := by
  rfl

/-- Membership characterization for `goodDyadic`. -/
@[simp, grind =]
theorem mem_goodDyadic_iff (X : Set ℤ) (δ : ℝ) (j : ℕ) (B : Finset ℕ) :
    B ∈ goodDyadic X δ j ↔
      B ⊆ Finset.Icc 1 (2 ^ j) ∧ IsDiffFreeFinset X B ∧ δ * (2 ^ j : ℝ) ≤ (B.card : ℝ) := by
  classical
  rw [goodDyadic_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset]

/-- Whenever `δ ≤ forbidDensityLimsup X`, `goodDyadic X δ j` is nonempty at every dyadic scale `j`.
-/
theorem goodDyadic_nonempty {X : Set ℤ} {δ : ℝ} (hδ : δ ≤ forbidDensityLimsup X) (j : ℕ) :
    (goodDyadic X δ j).Nonempty := by
  obtain ⟨B, hsub, hfree, hcard⟩ := exists_forbidDiffMax X (2 ^ j)
  refine ⟨B, (mem_goodDyadic_iff X δ j B).mpr ⟨hsub, hfree, ?_⟩⟩
  have hpow_pos : 0 < 2 ^ j := by positivity
  have hmul := limsup_mul_le_forbidDiffMax X (2 ^ j) hpow_pos
  have hδpow : δ * ((2 ^ j : ℕ) : ℝ) ≤ forbidDensityLimsup X * ((2 ^ j : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)
  have hle : δ * ((2 ^ j : ℕ) : ℝ) ≤ (B.card : ℝ) := by
    rw [hcard]
    exact hδpow.trans hmul
  simpa using hle

/-- Splitting property on dyadic scales: every `B ∈ goodDyadic X δ (j + 1)` has either its lower
half `B.filter (· ≤ 2 ^ j)` or its shifted upper half `(B.filter (2 ^ j < ·)).image (· - 2 ^ j)`
in `goodDyadic X δ j`. -/
theorem goodDyadic_split {X : Set ℤ} {δ : ℝ} {j : ℕ} {B : Finset ℕ}
    (hB : B ∈ goodDyadic X δ (j + 1)) :
    B.filter (· ≤ 2 ^ j) ∈ goodDyadic X δ j ∨
      (B.filter (2 ^ j < ·)).image (· - 2 ^ j) ∈ goodDyadic X δ j := by
  rw [mem_goodDyadic_iff] at hB
  rcases hB with ⟨hsub, hfree, hcard⟩
  let L : Finset ℕ := B.filter (· ≤ 2 ^ j)
  let R₀ : Finset ℕ := B.filter (2 ^ j < ·)
  let R : Finset ℕ := R₀.image (· - 2 ^ j)
  have hL_sub : L ⊆ Finset.Icc 1 (2 ^ j) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hsub hx.1)).1, hx.2⟩
  have hL_free : IsDiffFreeFinset X L := hfree.subset (Finset.filter_subset _ _)
  have hR_sub : R ⊆ Finset.Icc 1 (2 ^ j) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_filter] at hx
    have hx_le : x ≤ 2 ^ (j + 1) := (Finset.mem_Icc.mp (hsub hx.1)).2
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hR_free : IsDiffFreeFinset X R :=
    (hfree.subset (Finset.filter_subset _ _)).shift_sub (2 ^ j) fun x hx ↦
      le_of_lt (Finset.mem_filter.mp hx).2
  have hR_inj : Set.InjOn (· - 2 ^ j) (R₀ : Set ℕ) := by
    intro a ha b hb heq
    have ha_gt : 2 ^ j < a := (Finset.mem_filter.mp ha).2
    have hb_gt : 2 ^ j < b := (Finset.mem_filter.mp hb).2
    dsimp only at heq
    omega
  have hR_card : R.card = R₀.card := Finset.card_image_of_injOn hR_inj
  have hdisj : Disjoint L R₀ := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rw [Finset.mem_filter] at hxL hxR
    omega
  have hunion : B = L ∪ R₀ := by
    ext x
    simp only [L, R₀, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hx ↦ (le_or_gt x (2 ^ j)).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hsum_card : B.card = L.card + R.card := by
    rw [hR_card, hunion, Finset.card_union_of_disjoint hdisj]
  by_contra hnot
  rw [not_or, mem_goodDyadic_iff, mem_goodDyadic_iff] at hnot
  have hL_lt : (L.card : ℝ) < δ * (2 ^ j : ℝ) := by
    by_contra hge
    exact hnot.1 ⟨hL_sub, hL_free, not_lt.mp hge⟩
  have hR_lt : (R.card : ℝ) < δ * (2 ^ j : ℝ) := by
    by_contra hge
    exact hnot.2 ⟨hR_sub, hR_free, not_lt.mp hge⟩
  have hB_lt : (B.card : ℝ) < δ * (2 ^ (j + 1) : ℝ) := by
    have hcast : (B.card : ℝ) = (L.card : ℝ) + (R.card : ℝ) := by exact_mod_cast hsum_card
    have hpow_real : δ * (2 ^ (j + 1) : ℝ) = δ * (2 ^ j : ℝ) + δ * (2 ^ j : ℝ) := by ring
    linarith
  linarith

/-- `ExtendsTo X δ j k B` means `j ≤ k` and there is a sequence of dyadic-block `X`-sets
`chain m ∈ goodDyadic X δ m` for `j ≤ m ≤ k` starting at `chain j = B`, where each `chain m` is
either the lower half or the shifted upper half of `chain (m + 1)`. -/
def ExtendsTo (X : Set ℤ) (δ : ℝ) (j k : ℕ) (B : Finset ℕ) : Prop :=
  j ≤ k ∧ ∃ chain : ℕ → Finset ℕ, chain j = B ∧
    (∀ m, j ≤ m → m ≤ k → chain m ∈ goodDyadic X δ m) ∧
    (∀ m, j ≤ m → m < k →
      chain m = (chain (m + 1)).filter (· ≤ 2 ^ m) ∨
        chain m = ((chain (m + 1)).filter (2 ^ m < ·)).image (· - 2 ^ m))

/-- Definitional unfolding of `ExtendsTo`. -/
theorem extendsTo_def (X : Set ℤ) (δ : ℝ) (j k : ℕ) (B : Finset ℕ) :
    ExtendsTo X δ j k B =
      (j ≤ k ∧ ∃ chain : ℕ → Finset ℕ, chain j = B ∧
        (∀ m, j ≤ m → m ≤ k → chain m ∈ goodDyadic X δ m) ∧
        (∀ m, j ≤ m → m < k →
          chain m = (chain (m + 1)).filter (· ≤ 2 ^ m) ∨
            chain m = ((chain (m + 1)).filter (2 ^ m < ·)).image (· - 2 ^ m))) := by
  rfl

private lemma ExtendsTo.mono_right {X : Set ℤ} {δ : ℝ} {j m k : ℕ} {B : Finset ℕ}
    (h : ExtendsTo X δ j k B) (hjm : j ≤ m) (hmk : m ≤ k) :
    ExtendsTo X δ j m B := by
  rw [extendsTo_def] at h ⊢
  obtain ⟨_, chain, h0, hmem, hstep⟩ := h
  exact ⟨hjm, chain, h0, fun r hjr hrm ↦ hmem r hjr (hrm.trans hmk),
    fun r hjr hrm ↦ hstep r hjr (lt_of_lt_of_le hrm hmk)⟩

private lemma ExtendsTo.step {X : Set ℤ} {δ : ℝ} {j k : ℕ} {B : Finset ℕ}
    (h : ExtendsTo X δ j k B) (hjk : j + 1 ≤ k) :
    ∃ C ∈ goodDyadic X δ (j + 1),
      (B = C.filter (· ≤ 2 ^ j) ∨ B = (C.filter (2 ^ j < ·)).image (· - 2 ^ j)) ∧
      ExtendsTo X δ (j + 1) k C := by
  rw [extendsTo_def] at h
  obtain ⟨_, chain, h0, hmem, hstep⟩ := h
  refine ⟨chain (j + 1), hmem (j + 1) (Nat.le_succ j) hjk, ?_, ?_⟩
  · rw [← h0]
    exact hstep j le_rfl (Nat.lt_of_succ_le hjk)
  · rw [extendsTo_def]
    exact ⟨hjk, chain, rfl, fun m hm1 hmk ↦ hmem m (Nat.le_of_succ_le hm1) hmk,
      fun m hm1 hmk ↦ hstep m (Nat.le_of_succ_le hm1) hmk⟩

private lemma exists_dyadic_chain_down {X : Set ℤ} {δ : ℝ} :
    ∀ (k : ℕ) (B : Finset ℕ), B ∈ goodDyadic X δ k →
      ∃ chain : ℕ → Finset ℕ, chain k = B ∧
        (∀ m ≤ k, chain m ∈ goodDyadic X δ m) ∧
        (∀ m < k,
          chain m = (chain (m + 1)).filter (· ≤ 2 ^ m) ∨
            chain m = ((chain (m + 1)).filter (2 ^ m < ·)).image (· - 2 ^ m))
  | 0, B, hB => by
    refine ⟨fun _ ↦ B, rfl, fun m hm ↦ ?_, fun m hm ↦ (Nat.not_lt_zero m hm).elim⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    exact hB
  | k + 1, B, hB => by
    have hsplit := goodDyadic_split hB
    have hex : ∃ B' ∈ goodDyadic X δ k,
        B' = B.filter (· ≤ 2 ^ k) ∨ B' = (B.filter (2 ^ k < ·)).image (· - 2 ^ k) := by
      rcases hsplit with hL | hR
      · exact ⟨_, hL, Or.inl rfl⟩
      · exact ⟨_, hR, Or.inr rfl⟩
    obtain ⟨B', hB', hhalf⟩ := hex
    obtain ⟨chain', hchain'k, hmem', hstep'⟩ := exists_dyadic_chain_down k B' hB'
    refine ⟨fun m ↦ if m ≤ k then chain' m else B, ?_, ?_, ?_⟩
    · simp
    · intro m hm
      by_cases hmk : m ≤ k
      · simp [hmk, hmem' m hmk]
      · have hm_eq : m = k + 1 := by omega
        subst hm_eq
        simpa [hmk] using hB
    · intro m hm
      have hmk : m ≤ k := Nat.lt_succ_iff.mp hm
      by_cases hlt : m < k
      · have hmk1 : m + 1 ≤ k := hlt
        simpa [hmk, hmk1] using hstep' m hlt
      · have hm_eq : m = k := by omega
        subst hm_eq
        simpa [hchain'k] using hhalf

/-- For `0 < δ`, any `B ∈ goodDyadic X δ k` produces an extension chain from `{1}` at level `0` to
level `k`. -/
theorem extendsTo_singleton_of_mem_goodDyadic {X : Set ℤ} {δ : ℝ} (hδ : 0 < δ) {k : ℕ}
    {B : Finset ℕ} (hB : B ∈ goodDyadic X δ k) :
    ExtendsTo X δ 0 k {1} := by
  obtain ⟨chain, _, hmem, hstep⟩ := exists_dyadic_chain_down k B hB
  have h0 : chain 0 = {1} := by
    have h0_mem := (mem_goodDyadic_iff X δ 0 (chain 0)).mp (hmem 0 (Nat.zero_le k))
    have hsub1 : chain 0 ⊆ {1} := by
      intro x hx
      have hIcc := Finset.mem_Icc.mp (h0_mem.1 hx)
      rw [pow_zero] at hIcc
      exact Finset.mem_singleton.mpr (by omega)
    have hcard_pos : 0 < (chain 0).card := by
      have hreal : (0 : ℝ) < ((chain 0).card : ℝ) := by
        have h1 : δ * (2 ^ 0 : ℝ) ≤ ((chain 0).card : ℝ) := h0_mem.2.2
        linarith
      exact Nat.cast_pos.mp hreal
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard_pos
    have hx1 : x = 1 := Finset.mem_singleton.mp (hsub1 hx)
    subst hx1
    exact Finset.Subset.antisymm hsub1 (Finset.singleton_subset_iff.mpr hx)
  rw [extendsTo_def]
  exact ⟨Nat.zero_le k, chain, h0, fun m _ hmk ↦ hmem m hmk, fun m _ hmk ↦ hstep m hmk⟩

private lemma extendsTo_succ_of_forall {X : Set ℤ} {δ : ℝ} {j : ℕ} {B : Finset ℕ}
    (hB : ∀ k, j ≤ k → ExtendsTo X δ j k B) :
    ∃ C ∈ goodDyadic X δ (j + 1),
      (B = C.filter (· ≤ 2 ^ j) ∨ B = (C.filter (2 ^ j < ·)).image (· - 2 ^ j)) ∧
      (∀ k, j + 1 ≤ k → ExtendsTo X δ (j + 1) k C) := by
  let S := ↥(goodDyadic X δ (j + 1))
  have hstep : ∀ n : ℕ, ∃ C : S,
      (B = C.val.filter (· ≤ 2 ^ j) ∨ B = (C.val.filter (2 ^ j < ·)).image (· - 2 ^ j)) ∧
      ExtendsTo X δ (j + 1) (j + 1 + n) C.val := fun n ↦ by
    obtain ⟨C, hCmem, hhalf, hext⟩ := (hB (j + 1 + n) (by omega)).step (by omega)
    exact ⟨⟨C, hCmem⟩, hhalf, hext⟩
  let f : ℕ → S := fun n ↦ Classical.choose (hstep n)
  obtain ⟨C₀, hinf⟩ := Finite.exists_infinite_fiber f
  have hset_inf : (f ⁻¹' {C₀}).Infinite := Set.infinite_coe_iff.mp hinf
  obtain ⟨n₀, hn₀⟩ := hset_inf.nonempty
  have hspec₀ := Classical.choose_spec (hstep n₀)
  have hf₀ : f n₀ = C₀ := hn₀
  refine ⟨C₀.val, C₀.property, ?_, ?_⟩
  · rw [← hf₀]
    exact hspec₀.1
  · intro k hk
    obtain ⟨n, hn, hn_gt⟩ := hset_inf.exists_gt (k - (j + 1))
    have hspecn := Classical.choose_spec (hstep n)
    have hfn : f n = C₀ := hn
    have hext_n : ExtendsTo X δ (j + 1) (j + 1 + n) C₀.val := by
      rw [← hfn]
      exact hspecn.2
    exact hext_n.mono_right hk (by omega)

/-- König-pigeonhole tower construction: for `0 < δ ≤ forbidDensityLimsup X`, there exists a
sequence of dyadic-scale sets `B j ∈ goodDyadic X δ j` and shifts `t j : ℤ` such that the integer
translates `A_j = (B j).image (fun x ↦ (x : ℤ) + t j)` satisfy `1 ∈ A_j`, `A_j ⊆ A_{j+1}`,
`A_j ⊆ Finset.Icc (t j + 1) (t j + 2 ^ j)` with `t j + 1 ≤ 1 ≤ t j + 2 ^ j`, and each `A_j` is
an `X`-set in `ℤ`. -/
theorem exists_dyadic_tower {X : Set ℤ} {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ forbidDensityLimsup X) :
    ∃ (B : ℕ → Finset ℕ) (t : ℕ → ℤ),
      (∀ j, B j ∈ goodDyadic X δ j) ∧
      (∀ j, (1 : ℤ) ∈ (B j).image (fun x : ℕ ↦ (x : ℤ) + t j)) ∧
      (∀ j, (B j).image (fun x : ℕ ↦ (x : ℤ) + t j) ⊆
        (B (j + 1)).image (fun x : ℕ ↦ (x : ℤ) + t (j + 1))) ∧
      (∀ j, (B j).image (fun x : ℕ ↦ (x : ℤ) + t j) ⊆
        Finset.Icc (t j + 1) (t j + (2 ^ j : ℤ))) ∧
      (∀ j, t j + 1 ≤ 1 ∧ 1 ≤ t j + (2 ^ j : ℤ)) ∧
      (∀ j, IsDiffFreeSet X (((B j).image (fun x : ℕ ↦ (x : ℤ) + t j) : Finset ℤ) : Set ℤ)) := by
  classical
  let ExtAll (j : ℕ) : Type := {B : Finset ℕ // ∀ k, j ≤ k → ExtendsTo X δ j k B}
  have h0 : ∀ k, 0 ≤ k → ExtendsTo X δ 0 k {1} := fun k _ ↦ by
    obtain ⟨C, hC⟩ := goodDyadic_nonempty hδ_le k
    exact extendsTo_singleton_of_mem_goodDyadic hδ_pos hC
  let stepPair : ∀ j, ExtAll j × ℤ → ExtAll (j + 1) × ℤ := fun j ⟨⟨B, hB⟩, t⟩ ↦
    let hex := extendsTo_succ_of_forall hB
    let C := Classical.choose hex
    let hCspec := Classical.choose_spec hex
    let t' : ℤ := if B = C.filter (· ≤ 2 ^ j) then t else t - (2 ^ j : ℤ)
    (⟨C, hCspec.2.2⟩, t')
  let tower : ∀ j, ExtAll j × ℤ :=
    Nat.rec (⟨{1}, h0⟩, 0) (fun j prev ↦ stepPair j prev)
  let B : ℕ → Finset ℕ := fun j ↦ (tower j).1.val
  let t : ℕ → ℤ := fun j ↦ (tower j).2
  have hB_mem : ∀ j, B j ∈ goodDyadic X δ j := fun j ↦ by
    have hext := (tower j).1.property j le_rfl
    rw [extendsTo_def] at hext
    obtain ⟨_, chain, hchain_j, hchain_mem, _⟩ := hext
    change (tower j).1.val ∈ goodDyadic X δ j
    rw [← hchain_j]
    exact hchain_mem j le_rfl le_rfl
  have hA_step : ∀ j, (B j).image (fun x : ℕ ↦ (x : ℤ) + t j) ⊆
      (B (j + 1)).image (fun x : ℕ ↦ (x : ℤ) + t (j + 1)) := by
    intro j z hz
    obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hz
    let prev := tower j
    have hspec := Classical.choose_spec (extendsTo_succ_of_forall prev.1.property)
    have hB1_eq : B (j + 1) = Classical.choose (extendsTo_succ_of_forall prev.1.property) := rfl
    have ht1_eq : t (j + 1) =
        if B j = (B (j + 1)).filter (· ≤ 2 ^ j) then t j else t j - (2 ^ j : ℤ) := rfl
    rw [ht1_eq]
    split_ifs with hL
    · refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
      have hx' : x ∈ (B (j + 1)).filter (· ≤ 2 ^ j) := by
        simpa [hL] using hxB
      exact (Finset.mem_filter.mp hx').1
    · have hhalf : B j = (B (j + 1)).filter (· ≤ 2 ^ j) ∨
          B j = ((B (j + 1)).filter (2 ^ j < ·)).image (· - 2 ^ j) := by
        simpa [B, hB1_eq] using hspec.2.1
      have hR : B j = ((B (j + 1)).filter (2 ^ j < ·)).image (· - 2 ^ j) :=
        hhalf.resolve_left hL
      have hx' : x ∈ ((B (j + 1)).filter (2 ^ j < ·)).image (· - 2 ^ j) := by
        simpa [hR] using hxB
      obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hx'
      rw [Finset.mem_filter] at hy
      refine Finset.mem_image.mpr ⟨y, hy.1, ?_⟩
      have hy_gt : 2 ^ j < y := hy.2
      have hx_add : y = x + 2 ^ j := by omega
      rw [hx_add]
      push_cast
      ring
  have h1_mem : ∀ j, (1 : ℤ) ∈ (B j).image (fun x : ℕ ↦ (x : ℤ) + t j) := by
    intro j
    induction j with
    | zero =>
      refine Finset.mem_image.mpr ⟨1, ?_, ?_⟩
      · simp [B, tower]
      · simp [t, tower]
    | succ j ih =>
      exact hA_step j ih
  have hA_Icc : ∀ j, (B j).image (fun x : ℕ ↦ (x : ℤ) + t j) ⊆
      Finset.Icc (t j + 1) (t j + (2 ^ j : ℤ)) := by
    intro j z hz
    obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hz
    have hx_Icc : x ∈ Finset.Icc 1 (2 ^ j) :=
      ((mem_goodDyadic_iff X δ j (B j)).mp (hB_mem j)).1 hxB
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx_Icc
    have hx1z : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx1
    have hx2z : (x : ℤ) ≤ (2 ^ j : ℤ) := by exact_mod_cast hx2
    exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
  have ht_bounds : ∀ j, t j + 1 ≤ 1 ∧ 1 ≤ t j + (2 ^ j : ℤ) := fun j ↦
    Finset.mem_Icc.mp (hA_Icc j (h1_mem j))
  have hA_free : ∀ j,
      IsDiffFreeSet X (((B j).image (fun x : ℕ ↦ (x : ℤ) + t j) : Finset ℤ) : Set ℤ) := by
    intro j
    have hB_free : IsDiffFreeFinset X (B j) :=
      ((mem_goodDyadic_iff X δ j (B j)).mp (hB_mem j)).2.1
    have hset_free : IsDiffFreeSet X (Nat.cast '' ((B j : Finset ℕ) : Set ℕ)) :=
      (isDiffFreeFinset_iff_set X (B j)).mp hB_free
    have himg : (((B j).image (fun x : ℕ ↦ (x : ℤ) + t j) : Finset ℤ) : Set ℤ) =
        (· + t j) '' (Nat.cast '' ((B j : Finset ℕ) : Set ℕ)) := by
      ext z
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(x : ℤ), ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [himg]
    exact hset_free.vadd_int (t j)
  exact ⟨B, t, hB_mem, h1_mem, hA_step, hA_Icc, ht_bounds, hA_free⟩

private lemma dyadic_tower_union_diffFree {X : Set ℤ} {A : ℕ → Finset ℤ}
    (hstep : ∀ j, A j ⊆ A (j + 1)) (hfree : ∀ j, IsDiffFreeSet X (A j : Set ℤ)) :
    IsDiffFreeSet X (⋃ j, (A j : Set ℤ)) := by
  have hmono : ∀ ⦃i j⦄, i ≤ j → A i ⊆ A j := by
    intro i j hij
    induction hij with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact ih.trans (hstep _)
  rw [isDiffFreeSet_iff]
  rintro a ha b hb hab hx
  rw [Set.mem_iUnion] at ha hb
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  let k : ℕ := max i j
  have hak : a ∈ (A k : Set ℤ) := hmono (le_max_left i j) hi
  have hbk : b ∈ (A k : Set ℤ) := hmono (le_max_right i j) hj
  exact (isDiffFreeSet_iff X (A k : Set ℤ)).mp (hfree k) a hak b hbk hab hx

/-- Realization of density lower bound on positive or negative side: for
`0 < δ ≤ forbidDensityLimsup X`, there exist positive-integer `X`-sets `Apos, Aneg ⊆ ℕ` with
`δ ≤ max (upperNaturalDensity Apos) (upperNaturalDensity Aneg)`. -/
theorem exists_natDiffFree_pair_max_density_ge {X : Set ℤ} {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ forbidDensityLimsup X) :
    ∃ Apos Aneg : Set ℕ,
      IsNatDiffFree X Apos ∧ IsNatDiffFree X Aneg ∧
        δ ≤ max (Dynamics.upperNaturalDensity Apos) (Dynamics.upperNaturalDensity Aneg) := by
  classical
  obtain ⟨B, t, hB_mem, _, hA_step, hA_Icc, ht_bounds, hA_free⟩ :=
    exists_dyadic_tower hδ_pos hδ_le
  let A_fin : ℕ → Finset ℤ := fun j ↦ (B j).image (fun x : ℕ ↦ (x : ℤ) + t j)
  let A : Set ℤ := ⋃ j, (A_fin j : Set ℤ)
  have hA_diffFree : IsDiffFreeSet X A := dyadic_tower_union_diffFree hA_step hA_free
  let Apos : Set ℕ := {n : ℕ | 0 < n ∧ (n : ℤ) ∈ A}
  let Aneg : Set ℕ := {n : ℕ | 0 < n ∧ -(n : ℤ) ∈ A}
  have hpos_free : IsNatDiffFree X Apos := by
    rw [isNatDiffFree_def]
    refine ⟨fun _ hn ↦ hn.1, hA_diffFree.mono_set ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact hn.2
  have hneg_free : IsNatDiffFree X Aneg := by
    rw [isNatDiffFree_def]
    refine ⟨fun _ hn ↦ hn.1, hA_diffFree.neg_set.mono_set ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨-(n : ℤ), hn.2, neg_neg (n : ℤ)⟩
  refine ⟨Apos, Aneg, hpos_free, hneg_free, ?_⟩
  by_contra hlt
  push Not at hlt
  let m : ℝ := max (Dynamics.upperNaturalDensity Apos) (Dynamics.upperNaturalDensity Aneg)
  have hm_nonneg : 0 ≤ m := le_max_of_le_left (Dynamics.upperNaturalDensity_nonneg Apos)
  have hm_lt : m < δ := hlt
  let ε : ℝ := (δ - m) / 3
  have hε_eq : ε = (δ - m) / 3 := rfl
  have hε_pos : 0 < ε := by
    rw [hε_eq]
    linarith
  have hδε_pos : 0 < δ - 2 * ε := by
    rw [hε_eq]
    linarith
  have hApos_lt : Dynamics.upperNaturalDensity Apos < δ - 2 * ε := by
    have hle : Dynamics.upperNaturalDensity Apos ≤ m := le_max_left _ _
    rw [hε_eq]
    linarith
  have hAneg_lt : Dynamics.upperNaturalDensity Aneg < δ - 2 * ε := by
    have hle : Dynamics.upperNaturalDensity Aneg ≤ m := le_max_right _ _
    rw [hε_eq]
    linarith
  have hbound_of_lt : ∀ C : Set ℕ, Dynamics.upperNaturalDensity C < δ - 2 * ε →
      ∃ N₀ : ℕ, ∀ n : ℕ,
        (Dynamics.prefixCardIcc C n : ℝ) ≤ (δ - 2 * ε) * (n : ℝ) + (N₀ : ℝ) := by
    intro C hC_lt
    rw [Dynamics.upperNaturalDensity_def] at hC_lt
    have hev := Filter.eventually_lt_of_limsup_lt hC_lt
      (Dynamics.isBoundedUnder_prefixCardIcc_div C)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨N + 1, fun n ↦ ?_⟩
    by_cases hn : N + 1 ≤ n
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv := hN n (by omega)
      have hmul : (Dynamics.prefixCardIcc C n : ℝ) < (δ - 2 * ε) * (n : ℝ) :=
        (div_lt_iff₀ hn_pos).mp hdiv
      have hN1 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · have hle_n : (Dynamics.prefixCardIcc C n : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (Dynamics.prefixCardIcc_le C n)
      have hle_N : (n : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ N + 1)
      have hmul_nonneg : 0 ≤ (δ - 2 * ε) * (n : ℝ) :=
        mul_nonneg hδε_pos.le (Nat.cast_nonneg n)
      linarith
  obtain ⟨N₁, hN₁⟩ := hbound_of_lt Apos hApos_lt
  obtain ⟨N₂, hN₂⟩ := hbound_of_lt Aneg hAneg_lt
  have h_all_j : ∀ j : ℕ, 2 * ε * (2 ^ j : ℝ) ≤ (N₁ : ℝ) + (N₂ : ℝ) + 1 := by
    intro j
    let p : ℕ := (t j + (2 ^ j : ℤ)).toNat
    let q : ℕ := (1 - (t j + 1)).toNat
    have hp_eq : (p : ℤ) = t j + (2 ^ j : ℤ) := by
      have ht2 := (ht_bounds j).2
      exact Int.toNat_of_nonneg (by linarith)
    have hq_eq : (q : ℤ) = 1 - (t j + 1) := by
      have ht1 := (ht_bounds j).1
      exact Int.toNat_of_nonneg (by linarith)
    have hpq : p + q = 2 ^ j := by
      have hpq_int : ((p + q : ℕ) : ℤ) = ((2 ^ j : ℕ) : ℤ) := by
        rw [Nat.cast_add, hp_eq, hq_eq]
        push_cast
        ring
      exact Int.ofNat.inj hpq_int
    let AjPos : Finset ℤ := (A_fin j).filter (0 < ·)
    let AjNeg : Finset ℤ := (A_fin j).filter (· < 0)
    have hAj_sub : A_fin j ⊆ AjPos ∪ AjNeg ∪ {0} := by
      intro z hz
      rcases lt_trichotomy z 0 with hzneg | rfl | hzpos
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hzneg⟩))
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self 0)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hzpos⟩))
    have hAj_card_split : (A_fin j).card ≤ AjPos.card + AjNeg.card + 1 := by
      calc (A_fin j).card
          ≤ (AjPos ∪ AjNeg ∪ {0}).card := Finset.card_le_card hAj_sub
        _ ≤ (AjPos ∪ AjNeg).card + ({0} : Finset ℤ).card := Finset.card_union_le _ _
        _ ≤ (AjPos.card + AjNeg.card) + 1 := by
            rw [Finset.card_singleton]
            exact Nat.add_le_add_right (Finset.card_union_le _ _) 1
    have hInjPos : Set.InjOn Int.toNat (AjPos : Set ℤ) := by
      intro a ha b hb heq
      have ha_pos : 0 < a := (Finset.mem_filter.mp ha).2
      have hb_pos : 0 < b := (Finset.mem_filter.mp hb).2
      omega
    have hSubPos : ((AjPos.image Int.toNat : Finset ℕ) : Set ℕ) ⊆ Apos ∩ Set.Icc 1 p := by
      intro n hn
      rw [Finset.mem_coe, Finset.mem_image] at hn
      obtain ⟨z, hz, rfl⟩ := hn
      rw [Finset.mem_filter] at hz
      have hz_pos : 0 < z := hz.2
      have hz_le : z ≤ (p : ℤ) := by
        rw [hp_eq]
        exact (Finset.mem_Icc.mp (hA_Icc j hz.1)).2
      have hzn : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz_pos.le
      refine ⟨⟨by omega, ?_⟩, ⟨by omega, by omega⟩⟩
      rw [hzn]
      exact Set.mem_iUnion.mpr ⟨j, hz.1⟩
    have hPos_le : AjPos.card ≤ Dynamics.prefixCardIcc Apos p := by
      calc AjPos.card
          = (AjPos.image Int.toNat).card := (Finset.card_image_of_injOn hInjPos).symm
        _ = ((AjPos.image Int.toNat : Finset ℕ) : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ (Apos ∩ Set.Icc 1 p).ncard :=
            Set.ncard_le_ncard hSubPos ((Set.finite_Icc 1 p).subset Set.inter_subset_right)
        _ = Dynamics.prefixCardIcc Apos p := (Dynamics.prefixCardIcc_def Apos p).symm
    have hInjNeg : Set.InjOn (fun z : ℤ ↦ (-z).toNat) (AjNeg : Set ℤ) := by
      intro a ha b hb heq
      have ha_neg : a < 0 := (Finset.mem_filter.mp ha).2
      have hb_neg : b < 0 := (Finset.mem_filter.mp hb).2
      dsimp only at heq
      omega
    have hSubNeg :
        ((AjNeg.image (fun z : ℤ ↦ (-z).toNat) : Finset ℕ) : Set ℕ) ⊆ Aneg ∩ Set.Icc 1 q := by
      intro n hn
      rw [Finset.mem_coe, Finset.mem_image] at hn
      obtain ⟨z, hz, rfl⟩ := hn
      rw [Finset.mem_filter] at hz
      have hz_neg : z < 0 := hz.2
      have hz_ge : t j + 1 ≤ z := (Finset.mem_Icc.mp (hA_Icc j hz.1)).1
      have hzn : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by linarith)
      refine ⟨⟨by omega, ?_⟩, ⟨by omega, by omega⟩⟩
      rw [hzn, neg_neg]
      exact Set.mem_iUnion.mpr ⟨j, hz.1⟩
    have hNeg_le : AjNeg.card ≤ Dynamics.prefixCardIcc Aneg q := by
      calc AjNeg.card
          = (AjNeg.image (fun z : ℤ ↦ (-z).toNat)).card :=
            (Finset.card_image_of_injOn hInjNeg).symm
        _ = ((AjNeg.image (fun z : ℤ ↦ (-z).toNat) : Finset ℕ) : Set ℕ).ncard :=
            (Set.ncard_coe_finset _).symm
        _ ≤ (Aneg ∩ Set.Icc 1 q).ncard :=
            Set.ncard_le_ncard hSubNeg ((Set.finite_Icc 1 q).subset Set.inter_subset_right)
        _ = Dynamics.prefixCardIcc Aneg q := (Dynamics.prefixCardIcc_def Aneg q).symm
    have hInjA : Set.InjOn (fun x : ℕ ↦ (x : ℤ) + t j) ((B j : Finset ℕ) : Set ℕ) := by
      intro a _ b _ heq
      dsimp only at heq
      omega
    have hA_card : (A_fin j).card = (B j).card := Finset.card_image_of_injOn hInjA
    have hB_card : δ * (2 ^ j : ℝ) ≤ ((A_fin j).card : ℝ) := by
      rw [hA_card]
      exact ((mem_goodDyadic_iff X δ j (B j)).mp (hB_mem j)).2.2
    have hcast_split : ((A_fin j).card : ℝ) ≤
        (Dynamics.prefixCardIcc Apos p : ℝ) + (Dynamics.prefixCardIcc Aneg q : ℝ) + 1 := by
      exact_mod_cast hAj_card_split.trans
        (Nat.add_le_add_right (Nat.add_le_add hPos_le hNeg_le) 1)
    have h_p := hN₁ p
    have h_q := hN₂ q
    have hpq_real : (p : ℝ) + (q : ℝ) = (2 ^ j : ℝ) := by exact_mod_cast hpq
    have hcomb :
        (δ - 2 * ε) * (p : ℝ) + (δ - 2 * ε) * (q : ℝ) = (δ - 2 * ε) * (2 ^ j : ℝ) := by
      rw [← mul_add, hpq_real]
    linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (((N₁ : ℝ) + (N₂ : ℝ) + 1) / (2 * ε))
  have hj_pow : (j : ℝ) < (2 ^ j : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
  have hcontra : (N₁ : ℝ) + (N₂ : ℝ) + 1 < 2 * ε * (2 ^ j : ℝ) := by
    have hj_mul : (N₁ : ℝ) + (N₂ : ℝ) + 1 < 2 * ε * (j : ℝ) := by
      have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hj
      linarith
    have hpow_mul : 2 * ε * (j : ℝ) < 2 * ε * (2 ^ j : ℝ) :=
      mul_lt_mul_of_pos_left hj_pow (by positivity)
    linarith
  linarith [h_all_j j]

/-- Lower bound for Ruzsa's intersectivity measure: `limsup_{N → ∞} D(X, N) / N ≤ μ(X)`. -/
theorem forbidDensityLimsup_le_intersectivityMeasure (X : Set ℤ) :
    forbidDensityLimsup X ≤ intersectivityMeasure X := by
  rcases eq_or_lt_of_le (forbidDensityLimsup_nonneg X) with h0 | hpos
  · rw [← h0]
    exact intersectivityMeasure_nonneg X
  · obtain ⟨Apos, Aneg, hpos_free, hneg_free, hmax⟩ :=
      exists_natDiffFree_pair_max_density_ge hpos le_rfl
    have h1 := upperNaturalDensity_le_intersectivityMeasure hpos_free
    have h2 := upperNaturalDensity_le_intersectivityMeasure hneg_free
    exact hmax.trans (max_le h1 h2)

/-- Equality between Ruzsa's intersectivity measure and the upper limit of `D(X, N) / N`. -/
theorem intersectivityMeasure_eq_forbidDensityLimsup (X : Set ℤ) :
    intersectivityMeasure X = forbidDensityLimsup X :=
  le_antisymm (intersectivityMeasure_le_limsup_forbidDiffMax_div X)
    (forbidDensityLimsup_le_intersectivityMeasure X)

end DyadicExtension

section MainTheorem

/-- Ruzsa's limit theorem: for every `X ⊆ ℤ`, the normalized extremal count `D(X, N) / N`
converges to the intersectivity measure `μ(X)` as `N → ∞`. -/
theorem tendsto_forbidDiffMax_div (X : Set ℤ) :
    Filter.Tendsto (fun N : ℕ ↦ (forbidDiffMax X N : ℝ) / (N : ℝ)) Filter.atTop
      (nhds (intersectivityMeasure X)) := by
  rw [intersectivityMeasure_eq_forbidDensityLimsup X]
  exact tendsto_forbidDiffMax_div_limsup X

/-- Ruzsa's realization theorem: for every `X ⊆ ℤ`, there exists a positive-integer `X`-set
`A ⊆ ℕ` whose upper natural density equals `μ(X)`. -/
theorem exists_natDiffFree_upperNaturalDensity_eq (X : Set ℤ) :
    ∃ A : Set ℕ, IsNatDiffFree X A ∧ Dynamics.upperNaturalDensity A = intersectivityMeasure X := by
  rcases eq_or_lt_of_le (forbidDensityLimsup_nonneg X) with h0 | hpos
  · refine ⟨∅, isNatDiffFree_empty X, ?_⟩
    rw [Dynamics.upperNaturalDensity_empty, intersectivityMeasure_eq_forbidDensityLimsup X, ← h0]
  · obtain ⟨Apos, Aneg, hpos_free, hneg_free, hmax⟩ :=
      exists_natDiffFree_pair_max_density_ge hpos le_rfl
    rw [← intersectivityMeasure_eq_forbidDensityLimsup X] at hmax
    rcases le_max_iff.mp hmax with h1 | h2
    · refine ⟨Apos, hpos_free, ?_⟩
      exact le_antisymm (upperNaturalDensity_le_intersectivityMeasure hpos_free) h1
    · refine ⟨Aneg, hneg_free, ?_⟩
      exact le_antisymm (upperNaturalDensity_le_intersectivityMeasure hneg_free) h2

/-- Characterization of intersective sets: `X ⊆ ℤ` is intersective (`μ(X) = 0`) if and only if
`D(X, N) / N → 0` as `N → ∞`. -/
theorem isIntersective_iff_tendsto_zero (X : Set ℤ) :
    IsIntersective X ↔
      Filter.Tendsto (fun N : ℕ ↦ (forbidDiffMax X N : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
  rw [isIntersective_def]
  constructor
  · intro h
    rw [← h]
    exact tendsto_forbidDiffMax_div X
  · intro h
    by_contra hne
    have hμ : 0 < intersectivityMeasure X :=
      lt_of_le_of_ne (intersectivityMeasure_nonneg X) (Ne.symm hne)
    have hev := (Metric.tendsto_nhds.mp (tendsto_forbidDiffMax_div X)
      (intersectivityMeasure X / 2) (by linarith)).and
      (Metric.tendsto_nhds.mp h (intersectivityMeasure X / 2) (by linarith))
    obtain ⟨N, h1, h2⟩ := hev.exists
    rw [Real.dist_eq] at h1
    rw [Real.dist_eq, sub_zero] at h2
    have h1' := abs_lt.mp h1
    have h2' := abs_lt.mp h2
    linarith

end MainTheorem

end ForbiddenDifferences
