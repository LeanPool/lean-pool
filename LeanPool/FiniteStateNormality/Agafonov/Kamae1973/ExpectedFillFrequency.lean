/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.ExpectedFillDecomposition
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.EmpiricalObservables
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SelectedPairProduct
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.LocalCorrectionMean

/-!
# Expected frequencies for independent filling

The finite anchor correction is averaged on the selected clock.  Every limit
profile of the selected-letter and capped-gap pair splits as the Bernoulli law
times an actual capped-gap profile, so each local correction has mean zero.
The selected clock is no faster than physical time, and the decomposition has
only a uniformly bounded remainder.  These are the finite-profile and boundary
steps in Kamae (1973), statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

/-- Every fixed local correction has zero empirical mean on the selected-pair
sequence.  The product-profile reduction and the local mean identity are the
finite-observable step in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem localCorrectionObservable_tendsto
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hgrowth : HasLinearGrowth τ) (hcd : ConditionFour τ)
    (y : ℕ → Fin b) (hy : IsWeightedNormal P y)
    (hq : 0 < q) (w : Fin q → Fin b) (a : Fin q) :
    Filter.Tendsto
      (fun N =>
        empiricalObservable (selectedPair τ q y) N q
          (localCorrection P hq w a))
      Filter.atTop (𝓝 0) := by
  apply empiricalObservable_tendsto_of_all_limitProfiles
  intro S ν hν
  obtain ⟨S', hS'subset, hS'infinite, μ, hμ, hμzero, hproduct⟩ :=
    selectedPair_limit_product P τ hτ hgrowth hcd hq y hy hν
  rw [hproduct q]
  exact localCorrection_product_mean_zero P τ hτ μ hμ hq w a

/-- The finite sum of all anchor-coordinate correction observables tends to
zero.  This is the finite-coordinate summation in Kamae (1973), statement
(4.9), pp. 142–147. -/
private theorem localCorrectionObservableSum_tendsto
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hgrowth : HasLinearGrowth τ) (hcd : ConditionFour τ)
    (y : ℕ → Fin b) (hy : IsWeightedNormal P y)
    (hq : 0 < q) (w : Fin q → Fin b) :
    Filter.Tendsto
      (fun N =>
        ∑ a : Fin q,
          empiricalObservable (selectedPair τ q y) N q
            (localCorrection P hq w a))
      Filter.atTop (𝓝 0) := by
  classical
  have hfinite :
      ∀ s : Finset (Fin q),
        Filter.Tendsto
          (fun N =>
            ∑ a ∈ s,
              empiricalObservable (selectedPair τ q y) N q
                (localCorrection P hq w a))
          Filter.atTop (𝓝 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp
    | @insert a s ha ih =>
        have haLimit :=
          localCorrectionObservable_tendsto
            P τ hτ hgrowth hcd y hy hq w a
        simpa [Finset.sum_insert, ha] using (haLimit.add ih)
  simpa using hfinite Finset.univ

/-- Reindexing the correction observables by the cofinal anchor length preserves
the zero limit.  This is the selector-clock passage in Kamae (1973), statement
(4.9), pp. 142–147. -/
private theorem anchorObservableSum_tendsto
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hgrowth : HasLinearGrowth τ) (hcd : ConditionFour τ)
    (y : ℕ → Fin b) (hy : IsWeightedNormal P y)
    (hq : 0 < q) (w : Fin q → Fin b) :
    Filter.Tendsto
      (fun N =>
        ∑ a : Fin q,
          empiricalObservable (selectedPair τ q y)
            (rangeOneCount τ N - 1) q
            (localCorrection P hq w a))
      Filter.atTop (𝓝 0) := by
  exact
    ((localCorrectionObservableSum_tendsto
        P τ hτ hgrowth hcd y hy hq w).comp
      (anchorLength_tendsto_atTop τ hτ))

/-- A finite sliding-window sum is its length times the corresponding empirical
observable, including the zero-length case.  This is the normalization identity
used in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem windowSum_eq_cast_mul_empiricalObservable
    {C : Type*} [Fintype C] [DecidableEq C]
    (x : ℕ → C) (N q : ℕ) (F : (Fin q → C) → ℝ) :
    (∑ i ∈ Finset.range N, F (fun r => x (i + r.val))) =
      (N : ℝ) * empiricalObservable x N q F := by
  rw [empiricalObservable_eq_windowAverage]
  by_cases hN : N = 0
  · simp [hN]
  · have hNcast : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [div_eq_mul_inv]
    calc
      (∑ i ∈ Finset.range N, F (fun r => x (i + r.val))) =
          (∑ i ∈ Finset.range N, F (fun r => x (i + r.val))) *
            ((N : ℝ) * (N : ℝ)⁻¹) := by
        rw [mul_inv_cancel₀ hNcast, mul_one]
      _ = (N : ℝ) *
          ((∑ i ∈ Finset.range N, F (fun r => x (i + r.val))) *
            (N : ℝ)⁻¹) := by
        ring

/-- The full anchor correction is the anchor length times the sum of its
empirical local observables.  This is the exact anchor reindexing in Kamae
(1973), statement (4.9), pp. 142–147. -/
private theorem anchorCorrectionSum_eq_cast_mul_observableSum
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (hq : 0 < q) (N : ℕ) (w : Fin q → Fin b) :
    anchorCorrectionSum P τ y hq N w =
      ((rangeOneCount τ N - 1 : ℕ) : ℝ) *
        ∑ a : Fin q,
          empiricalObservable (selectedPair τ q y)
            (rangeOneCount τ N - 1) q
            (localCorrection P hq w a) := by
  classical
  unfold anchorCorrectionSum
  calc
    (∑ j ∈ Finset.range (rangeOneCount τ N - 1),
        ∑ a : Fin q,
          localCorrection P hq w a
            (fun r => selectedPair τ q y (j + r.val))) =
      ∑ a : Fin q,
        ∑ j ∈ Finset.range (rangeOneCount τ N - 1),
          localCorrection P hq w a
            (fun r => selectedPair τ q y (j + r.val)) :=
      Finset.sum_comm
    _ = ∑ a : Fin q,
        ((rangeOneCount τ N - 1 : ℕ) : ℝ) *
          empiricalObservable (selectedPair τ q y)
            (rangeOneCount τ N - 1) q
            (localCorrection P hq w a) := by
      apply Finset.sum_congr rfl
      intro a _
      exact
        windowSum_eq_cast_mul_empiricalObservable
          (selectedPair τ q y) (rangeOneCount τ N - 1) q
          (localCorrection P hq w a)
    _ = ((rangeOneCount τ N - 1 : ℕ) : ℝ) *
        ∑ a : Fin q,
          empiricalObservable (selectedPair τ q y)
            (rangeOneCount τ N - 1) q
            (localCorrection P hq w a) := by
      rw [Finset.mul_sum]

/-- The normalized anchor correction tends to zero because the anchor clock is
bounded by physical time and its observable mean tends to zero.  This is the
clock comparison in Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem anchorCorrection_div_tendsto_zero
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hgrowth : HasLinearGrowth τ) (hcd : ConditionFour τ)
    (y : ℕ → Fin b) (hy : IsWeightedNormal P y)
    (hq : 0 < q) (w : Fin q → Fin b) :
    Filter.Tendsto
      (fun N => anchorCorrectionSum P τ y hq N w / (N : ℝ))
      Filter.atTop (𝓝 0) := by
  have hsum :=
    anchorObservableSum_tendsto
      P τ hτ hgrowth hcd y hy hq w
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall := Metric.tendsto_nhds.mp hsum ε hε
  filter_upwards [hsmall, eventually_ge_atTop 1] with N hsmallN hN
  have hNpos : 0 < N := Nat.zero_lt_one.trans_le hN
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hlengthNat : rangeOneCount τ N - 1 ≤ N :=
    (Nat.sub_le _ _).trans (rangeOneCount_le τ N)
  have hlengthReal :
      ((rangeOneCount τ N - 1 : ℕ) : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr hlengthNat
  have hlengthNonneg :
      (0 : ℝ) ≤ ((rangeOneCount τ N - 1 : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hratio :
      ((rangeOneCount τ N - 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
    (div_le_one hNreal).2 hlengthReal
  rw [Real.dist_eq, sub_zero] at hsmallN ⊢
  rw [anchorCorrectionSum_eq_cast_mul_observableSum P τ y hq N w,
    abs_div, abs_mul, abs_of_nonneg hlengthNonneg, abs_of_pos hNreal]
  calc
    (((rangeOneCount τ N - 1 : ℕ) : ℝ) *
        |∑ a : Fin q,
          empiricalObservable (selectedPair τ q y)
            (rangeOneCount τ N - 1) q
            (localCorrection P hq w a)|) / (N : ℝ) =
      (((rangeOneCount τ N - 1 : ℕ) : ℝ) / (N : ℝ)) *
        |∑ a : Fin q,
          empiricalObservable (selectedPair τ q y)
            (rangeOneCount τ N - 1) q
            (localCorrection P hq w a)| := by
      simp only [div_eq_mul_inv]
      ring
    _ ≤ 1 *
        |∑ a : Fin q,
          empiricalObservable (selectedPair τ q y)
            (rangeOneCount τ N - 1) q
            (localCorrection P hq w a)| :=
      mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
    _ < ε := by
      simpa using hsmallN

/-- The normalized decomposition remainder tends to zero because it is bounded
by a constant independent of the cutoff.  This is the boundary-error step in
Kamae (1973), statement (4.9), pp. 142–147. -/
private theorem expectedRemainder_div_tendsto_zero
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (y : ℕ → Fin b) (hq : 0 < q) (w : Fin q → Fin b) :
    Filter.Tendsto
      (fun N =>
        (expectedWordCount P τ y N w -
            (N : ℝ) * P.wordMass (List.ofFn w) -
            anchorCorrectionSum P τ y hq N w) /
          (N : ℝ))
      Filter.atTop (𝓝 0) := by
  have hboundary :
      Filter.Tendsto
        (fun N : ℕ => (anchorBoundary q : ℝ) / (N : ℝ))
        Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall := Metric.tendsto_nhds.mp hboundary ε hε
  filter_upwards [hsmall, eventually_ge_atTop 1] with N hsmallN hN
  have hNpos : 0 < N := Nat.zero_lt_one.trans_le hN
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hbound :=
    expectedWordCount_anchor_bound P τ hτ y hq N w
  have hboundaryNonneg : (0 : ℝ) ≤ (anchorBoundary q : ℝ) :=
    Nat.cast_nonneg _
  have hratioNonneg :
      (0 : ℝ) ≤ (anchorBoundary q : ℝ) / (N : ℝ) :=
    div_nonneg hboundaryNonneg hNreal.le
  rw [Real.dist_eq, sub_zero] at hsmallN ⊢
  rw [abs_div, abs_of_pos hNreal]
  calc
    |expectedWordCount P τ y N w -
        (N : ℝ) * P.wordMass (List.ofFn w) -
        anchorCorrectionSum P τ y hq N w| / (N : ℝ) ≤
      (anchorBoundary q : ℝ) / (N : ℝ) :=
        (div_le_div_iff_of_pos_right hNreal).2 hbound
    _ = |(anchorBoundary q : ℝ) / (N : ℝ)| :=
      (abs_of_nonneg hratioNonneg).symm
    _ < ε := hsmallN

/-- The expected frequency of every nonempty word converges to its Bernoulli
word mass.  This is the deterministic expectation conclusion in Kamae (1973),
statement (4.9), pp. 142–147. -/
theorem expectedWordFrequency_tendsto
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hgrowth : HasLinearGrowth τ) (hcd : ConditionFour τ)
    (y : ℕ → Fin b) (hy : IsWeightedNormal P y)
    (hq : 0 < q) (w : Fin q → Fin b) :
    Filter.Tendsto
      (fun N => expectedWordCount P τ y N w / (N : ℝ))
      Filter.atTop (𝓝 (P.wordMass (List.ofFn w))) := by
  have hanchor :=
    anchorCorrection_div_tendsto_zero
      P τ hτ hgrowth hcd y hy hq w
  have hremainder :=
    expectedRemainder_div_tendsto_zero P τ hτ y hq w
  have hsum :
      Filter.Tendsto
        (fun N =>
          P.wordMass (List.ofFn w) +
            anchorCorrectionSum P τ y hq N w / (N : ℝ) +
            (expectedWordCount P τ y N w -
                (N : ℝ) * P.wordMass (List.ofFn w) -
                anchorCorrectionSum P τ y hq N w) /
              (N : ℝ))
        Filter.atTop
        (𝓝 (P.wordMass (List.ofFn w) + 0 + 0)) :=
    (tendsto_const_nhds.add hanchor).add hremainder
  have heq :
      (fun N : ℕ =>
        P.wordMass (List.ofFn w) +
          anchorCorrectionSum P τ y hq N w / (N : ℝ) +
          (expectedWordCount P τ y N w -
              (N : ℝ) * P.wordMass (List.ofFn w) -
              anchorCorrectionSum P τ y hq N w) /
            (N : ℝ)) =ᶠ[Filter.atTop]
        (fun N => expectedWordCount P τ y N w / (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : 0 < N := Nat.zero_lt_one.trans_le hN
    have hNcast : (N : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hNpos.ne'
    let mass : ℝ := P.wordMass (List.ofFn w)
    let anchor : ℝ := anchorCorrectionSum P τ y hq N w
    let total : ℝ := expectedWordCount P τ y N w
    change
      mass + anchor / (N : ℝ) +
          (total - (N : ℝ) * mass - anchor) / (N : ℝ) =
        total / (N : ℝ)
    simp only [div_eq_mul_inv]
    calc
      mass + anchor * (N : ℝ)⁻¹ +
          (total - (N : ℝ) * mass - anchor) * (N : ℝ)⁻¹ =
        mass * ((N : ℝ) * (N : ℝ)⁻¹) +
          anchor * (N : ℝ)⁻¹ +
          (total - (N : ℝ) * mass - anchor) * (N : ℝ)⁻¹ := by
        rw [mul_inv_cancel₀ hNcast, mul_one]
      _ = total * (N : ℝ)⁻¹ := by
        ring
  simpa using hsum.congr' heq

end

end Agafonov.Kamae1973
