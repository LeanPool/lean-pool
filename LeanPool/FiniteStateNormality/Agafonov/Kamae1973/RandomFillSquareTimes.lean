/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.RandomFillDependence
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Analysis.PSeries

/-!
# Square-time concentration for the random fill

The centered finite-window count has a linear second-moment bound. Markov's
inequality at the square cutoffs gives a summable family of deviation events,
and first Borel--Cantelli yields almost-sure convergence along those cutoffs.
This is the square-time concentration step in Kamae (1973), statement (4.9),
pp. 142--147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

/-- The positive square cutoff used in the Borel--Cantelli argument for Kamae
(1973), statement (4.9), pp. 142--147. -/
def squareTime (m : ℕ) : ℕ :=
  (m + 1) ^ 2

/-- The event that the centered fill sum at a square cutoff exceeds the
reciprocal tolerance indexed by `r`. This is the deviation event in the
square-time argument for Kamae (1973), statement (4.9), pp. 142--147. -/
noncomputable def squareDeviationEvent {b q : ℕ}
    (P : LetterDistribution b) (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (w : Fin q → Fin b) (r m : ℕ) : Set (ℕ → Fin b) :=
  {z | |centeredFillSum P τ y (squareTime m) w z| >
    (squareTime m : ℝ) / ((r + 1 : ℕ) : ℝ)}

/-- Square cutoffs are strictly positive. This supplies the positive
denominators in the square-time argument for Kamae (1973), statement (4.9),
pp. 142--147. -/
private theorem squareTime_pos (m : ℕ) : 0 < squareTime m := by
  unfold squareTime
  positivity

/-- A centered one-window fill hit is measurable. This is the one-coordinate
measurability input in Kamae (1973), statement (4.9), pp. 142--147. -/
private theorem measurable_centeredFillHit
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b) (i : ℕ)
    (w : Fin q → Fin b) :
    Measurable (centeredFillHit P τ y i w) := by
  unfold centeredFillHit
  exact (measurable_randomFillHit τ y i w).sub measurable_const

/-- The finite centered fill sum is measurable. This is the finite-sum
measurability step in Kamae (1973), statement (4.9), pp. 142--147. -/
private theorem measurable_centeredFillSum
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b) (N : ℕ)
    (w : Fin q → Fin b) :
    Measurable (centeredFillSum P τ y N w) := by
  unfold centeredFillSum
  exact Finset.measurable_sum _ fun i _ =>
    measurable_centeredFillHit P τ y i w

/-- Each square-time deviation event is measurable. This is the event
measurability required for the Borel--Cantelli step in Kamae (1973), statement
(4.9), pp. 142--147. -/
theorem measurableSet_squareDeviationEvent
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (w : Fin q → Fin b) (r m : ℕ) :
    MeasurableSet (squareDeviationEvent P τ y w r m) := by
  unfold squareDeviationEvent
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_centeredFillSum P τ y (squareTime m) w))

/-- The absolute value of a centered fill sum is bounded by its number of
summands. This is the bounded-increment estimate used in Kamae (1973),
statement (4.9), pp. 142--147. -/
private theorem abs_centeredFillSum_le
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b) (N : ℕ)
    (w : Fin q → Fin b) (z : ℕ → Fin b) :
    |centeredFillSum P τ y N w z| ≤ (N : ℝ) := by
  unfold centeredFillSum
  calc
    |∑ i ∈ Finset.range N, centeredFillHit P τ y i w z| ≤
        ∑ i ∈ Finset.range N, |centeredFillHit P τ y i w z| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range N, (1 : ℝ) := by
      exact Finset.sum_le_sum fun i _ =>
        abs_centeredFillHit_le_one P τ y i w z
    _ = (N : ℝ) := by simp

/-- The square of a finite centered fill sum is integrable. Boundedness by the
square cutoff supplies the domination used in Kamae (1973), statement (4.9),
pp. 142--147. -/
private theorem integrable_centeredFillSum_sq
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b) (N : ℕ)
    (w : Fin q → Fin b) :
    Integrable
      (fun z => (centeredFillSum P τ y N w z) ^ 2)
      (randomFillMeasure P) := by
  refine Integrable.mono'
    (μ := randomFillMeasure P)
    (integrable_const ((N : ℝ) ^ 2))
    ((measurable_centeredFillSum P τ y N w).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  have hbound := abs_centeredFillSum_le P τ y N w z
  calc
    ‖(centeredFillSum P τ y N w z) ^ 2‖ =
        |centeredFillSum P τ y N w z| ^ 2 := by
      simp [Real.norm_eq_abs]
    _ ≤ (N : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hbound 2

/-- A deviation past a positive threshold forces the corresponding square to
cross the squared threshold. This is the set inclusion used in the Markov
bound for Kamae (1973), statement (4.9), pp. 142--147. -/
private theorem squareDeviationEvent_subset_sq
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (w : Fin q → Fin b) (r m : ℕ) :
    squareDeviationEvent P τ y w r m ⊆
      {z | ((squareTime m : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ 2 ≤
        (centeredFillSum P τ y (squareTime m) w z) ^ 2} := by
  intro z hz
  have htime : 0 < (squareTime m : ℝ) := by
    exact_mod_cast squareTime_pos m
  have hden : 0 < (((r + 1 : ℕ) : ℝ)) := by positivity
  have hthreshold :
      0 ≤ (squareTime m : ℝ) / ((r + 1 : ℕ) : ℝ) :=
    (div_pos htime hden).le
  change
    (squareTime m : ℝ) / ((r + 1 : ℕ) : ℝ) <
      |centeredFillSum P τ y (squareTime m) w z| at hz
  have hsq :
      ((squareTime m : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ 2 ≤
        |centeredFillSum P τ y (squareTime m) w z| ^ 2 :=
    pow_le_pow_left₀ hthreshold hz.le 2
  rw [Set.mem_ofPred_eq]
  simpa only [sq_abs] using hsq

/-- The algebraic quotient produced by Markov's inequality is the stated
square-time bound. This is the normalization calculation in Kamae (1973),
statement (4.9), pp. 142--147. -/
private theorem squareTime_ratio_identity (q r m : ℕ) :
    ((((2 * q - 1 : ℕ) : ℝ) * (squareTime m : ℝ)) /
        (((squareTime m : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ 2)) =
      (((2 * q - 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) ^ 2) /
        (squareTime m : ℝ)) := by
  have htime : (squareTime m : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (squareTime_pos m))
  have hden : (((r + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp [htime, hden]

/-- Chebyshev's inequality and the second-moment estimate bound one square-time
deviation event by a constant multiple of `1 / (m+1)^2`. This is the
square-time probability estimate in Kamae (1973), statement (4.9),
pp. 142--147. -/
theorem measure_squareDeviationEvent_le
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (hq : 0 < q) (w : Fin q → Fin b) (r m : ℕ) :
    randomFillMeasure P (squareDeviationEvent P τ y w r m) ≤
      ENNReal.ofReal
        ((((2 * q - 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) ^ 2) /
          (squareTime m : ℝ))) := by
  let threshold : ℝ :=
    (squareTime m : ℝ) / ((r + 1 : ℕ) : ℝ)
  let squareSet : Set (ℕ → Fin b) :=
    {z | threshold ^ 2 ≤
      (centeredFillSum P τ y (squareTime m) w z) ^ 2}
  have htime : 0 < (squareTime m : ℝ) := by
    exact_mod_cast squareTime_pos m
  have hden : 0 < (((r + 1 : ℕ) : ℝ)) := by positivity
  have hthreshold : 0 < threshold := by
    simpa only [threshold] using div_pos htime hden
  have hmarkov :
      threshold ^ 2 * (randomFillMeasure P).real squareSet ≤
        ∫ z, (centeredFillSum P τ y (squareTime m) w z) ^ 2
          ∂(randomFillMeasure P) := by
    simpa only [squareSet] using
      (mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun z =>
          sq_nonneg (centeredFillSum P τ y (squareTime m) w z))
        (integrable_centeredFillSum_sq P τ y (squareTime m) w)
        (threshold ^ 2))
  have hmoment :
      ∫ z, (centeredFillSum P τ y (squareTime m) w z) ^ 2
          ∂(randomFillMeasure P) ≤
        ((2 * q - 1 : ℕ) : ℝ) * (squareTime m : ℝ) := by
    simpa only [Nat.cast_mul] using
      centeredFillSum_sq_integral_le P τ y hq (squareTime m) w
  have hsubset : squareDeviationEvent P τ y w r m ⊆ squareSet := by
    simpa only [threshold, squareSet] using
      squareDeviationEvent_subset_sq P τ y w r m
  have hbadReal :
      (randomFillMeasure P).real (squareDeviationEvent P τ y w r m) ≤
        (((2 * q - 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) ^ 2) /
          (squareTime m : ℝ)) := by
    have hmono :
        (randomFillMeasure P).real (squareDeviationEvent P τ y w r m) ≤
          (randomFillMeasure P).real squareSet :=
      measureReal_mono hsubset
    have hmul :
        threshold ^ 2 *
            (randomFillMeasure P).real (squareDeviationEvent P τ y w r m) ≤
          ((2 * q - 1 : ℕ) : ℝ) * (squareTime m : ℝ) :=
      ((mul_le_mul_of_nonneg_left hmono (sq_nonneg threshold)).trans hmarkov).trans hmoment
    have hdiv :
        (randomFillMeasure P).real (squareDeviationEvent P τ y w r m) ≤
          (((2 * q - 1 : ℕ) : ℝ) * (squareTime m : ℝ)) /
            threshold ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hthreshold)]
      simpa [mul_comm] using hmul
    calc
      (randomFillMeasure P).real (squareDeviationEvent P τ y w r m) ≤
          (((2 * q - 1 : ℕ) : ℝ) * (squareTime m : ℝ)) /
            threshold ^ 2 := hdiv
      _ = (((2 * q - 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) ^ 2) /
            (squareTime m : ℝ)) := by
        simpa only [threshold] using squareTime_ratio_identity q r m
  have hneTop :
      randomFillMeasure P (squareDeviationEvent P τ y w r m) ≠ ∞ :=
    measure_ne_top _ _
  calc
    randomFillMeasure P (squareDeviationEvent P τ y w r m) =
        ENNReal.ofReal
          ((randomFillMeasure P).real (squareDeviationEvent P τ y w r m)) := by
      rw [measureReal_def, ENNReal.ofReal_toReal hneTop]
    _ ≤ ENNReal.ofReal
        ((((2 * q - 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) ^ 2) /
          (squareTime m : ℝ))) :=
      ENNReal.ofReal_le_ofReal hbadReal

/-- The real-valued square-time upper bounds form a summable series. This is
the shifted `p`-series calculation in Kamae (1973), statement (4.9),
pp. 142--147. -/
private theorem squareDeviationBound_summable (q r : ℕ) :
    Summable fun m : ℕ =>
      (((2 * q - 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) ^ 2) /
        (squareTime m : ℝ)) := by
  have hbase :
      Summable fun m : ℕ => 1 / ((((m + 1 : ℕ) : ℝ)) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff
        (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2
        (Real.summable_one_div_nat_pow.2
          (by norm_num : 1 < (2 : ℕ)))
  simpa [squareTime, div_eq_mul_inv] using
    hbase.mul_left
      (((2 * q - 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) ^ 2))

/-- The measures of the square-time deviation events have finite total sum.
This is the summability input to first Borel--Cantelli in Kamae (1973),
statement (4.9), pp. 142--147. -/
theorem tsum_squareDeviationEvent_lt_top
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (hq : 0 < q) (w : Fin q → Fin b) (r : ℕ) :
    (∑' m : ℕ,
      randomFillMeasure P (squareDeviationEvent P τ y w r m)) < ∞ := by
  refine lt_of_le_of_lt
    (tsum_le_tsum fun m => measure_squareDeviationEvent_le P τ y hq w r m)
    ?_
  exact (squareDeviationBound_summable q r).tsum_ofReal_lt_top

/-- Almost surely, the centered fill average converges to zero along square
cutoffs. First Borel--Cantelli is applied simultaneously to all reciprocal
integer tolerances. This is the square-time convergence step in Kamae (1973),
statement (4.9), pp. 142--147. -/
theorem ae_centeredFillAverage_square_tendsto
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (hq : 0 < q) (w : Fin q → Fin b) :
    ∀ᵐ z ∂(randomFillMeasure P),
      Filter.Tendsto
        (fun m => centeredFillSum P τ y (squareTime m) w z /
          (squareTime m : ℝ))
        Filter.atTop (𝓝 0) := by
  have heventually (r : ℕ) :
      ∀ᵐ z ∂(randomFillMeasure P),
        ∀ᶠ m : ℕ in Filter.atTop,
          z ∉ squareDeviationEvent P τ y w r m := by
    exact MeasureTheory.ae_eventually_notMem
      (tsum_squareDeviationEvent_lt_top P τ y hq w r).ne
  have hall :
      ∀ᵐ z ∂(randomFillMeasure P),
        ∀ r : ℕ, ∀ᶠ m : ℕ in Filter.atTop,
          z ∉ squareDeviationEvent P τ y w r m :=
    ae_all_iff.2 heventually
  filter_upwards [hall] with z hz
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hone :
      Filter.Tendsto (fun r : ℕ => 1 / ((r : ℝ) + 1))
        Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨r, hrAll⟩ := Metric.tendsto_atTop.1 hone ε hε
  have hr := hrAll r le_rfl
  have hrpos : 0 < 1 / ((r : ℝ) + 1) := by positivity
  have hrsmall : 1 / (((r + 1 : ℕ) : ℝ)) < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hrpos] at hr
    push_cast
    exact hr
  filter_upwards [hz r] with m hm
  have hdeviation :
      |centeredFillSum P τ y (squareTime m) w z| ≤
        (squareTime m : ℝ) / ((r + 1 : ℕ) : ℝ) := by
    change ¬
      (squareTime m : ℝ) / ((r + 1 : ℕ) : ℝ) <
        |centeredFillSum P τ y (squareTime m) w z| at hm
    exact le_of_not_gt hm
  have htime : 0 < (squareTime m : ℝ) := by
    exact_mod_cast squareTime_pos m
  have hden : 0 < (((r + 1 : ℕ) : ℝ)) := by positivity
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos htime]
  calc
    |centeredFillSum P τ y (squareTime m) w z| / (squareTime m : ℝ) ≤
        ((squareTime m : ℝ) / ((r + 1 : ℕ) : ℝ)) /
          (squareTime m : ℝ) :=
      (div_le_div_iff_of_pos_right htime).2 hdeviation
    _ = 1 / (((r + 1 : ℕ) : ℝ)) := by
      field_simp [htime.ne', hden.ne']
    _ < ε := hrsmall

end

end Agafonov.Kamae1973
