/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-!
# Dyadic cell events

The measurable strict adjacent-increment events used in dyadic cell chaining.
-/

@[expose] public section

namespace PathLaws

/-- The dyadic cell exceptional event is measurable when every strict adjacent-increment
threshold event is measurable (dyadic chaining step of `P:cross-prob`). -/
theorem measurableSet_dyadicCellEvent {Ω : Type*} [MeasurableSpace Ω]
    (F : ℝ → Ω → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (hmeas : ∀ (k : ℕ) (j : Fin (2 ^ k)) (r : ℝ), 0 ≤ r →
      MeasurableSet {ω | r < |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω -
        F ((j.val : ℝ) / 2 ^ k) ω|}) :
    MeasurableSet (⋃ (k : ℕ) (j : Fin (2 ^ k)),
      {ω | m * ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k <
        |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω - F ((j.val : ℝ) / 2 ^ k) ω|}) := by
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iUnion
  intro j
  exact hmeas k j _ (mul_nonneg hm (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _))

/-- Outside the dyadic cell exceptional event, every adjacent increment obeys its
threshold (dyadic chaining step of `P:cross-prob`). -/
theorem dyadic_increment_le_of_not_mem {Ω : Type*} (F : ℝ → Ω → ℝ) (m : ℝ)
    (ω : Ω)
    (hω : ω ∉ ⋃ (k : ℕ) (j : Fin (2 ^ k)),
      {ω | m * ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k <
        |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω - F ((j.val : ℝ) / 2 ^ k) ω|})
    (k : ℕ) (j : Fin (2 ^ k)) :
    |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω - F ((j.val : ℝ) / 2 ^ k) ω| ≤
      m * ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k := by
  apply le_of_not_gt
  intro h
  exact hω (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨j, h⟩⟩)

/-- A dyadic-level stretched-exponential series is summable (dyadic chaining step of
`P:cross-prob`). -/
theorem summable_pow_mul_exp_neg_pow {a c : ℝ} (ha : 1 < a) (hc : 0 < c) :
    Summable (fun k : ℕ => (2 : ℝ) ^ k * Real.exp (-c * a ^ k)) := by
  have hcoeff : 0 < c * (a - 1) := mul_pos hc (sub_pos.mpr ha)
  have hlim : Filter.Tendsto (fun k : ℕ =>
      2 * Real.exp (-(c * (a - 1)) * a ^ k)) Filter.atTop (nhds 0) := by
    have ht := tendsto_pow_atTop_atTop_of_one_lt ha
    have hn := Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hcoeff) ht
    simpa only [mul_zero, Function.comp_def] using (Real.tendsto_exp_atBot.comp hn).const_mul 2
  have hevent : ∀ᶠ k in Filter.atTop,
      2 * Real.exp (-(c * (a - 1)) * a ^ k) ≤ (1 / 2 : ℝ) :=
    hlim.eventually_le_const (by norm_num)
  apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
  filter_upwards [hevent] with k hk
  have hp : 0 ≤ (2 : ℝ) ^ k * Real.exp (-c * a ^ k) := by positivity
  have hp' : 0 ≤ (2 : ℝ) ^ (k + 1) * Real.exp (-c * a ^ (k + 1)) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hp', Real.norm_eq_abs, abs_of_nonneg hp]
  have hid : -c * a ^ (k + 1) = -c * a ^ k + (-(c * (a - 1)) * a ^ k) := by
    rw [pow_succ]
    ring
  rw [hid, Real.exp_add, pow_succ]
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hk)]

/-- Splitting a stretched-exponential exponent extracts the level-zero tail while
retaining a summable level factor (dyadic chaining step of `P:cross-prob`). -/
theorem exp_neg_mul_le_split {c M t : ℝ} (hc : 0 ≤ c) (hM : 1 ≤ M) (ht : 1 ≤ t) :
    Real.exp (-c * M * t) ≤ Real.exp (-(c / 2) * M) * Real.exp (-(c / 2) * t) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h₁ : 0 ≤ c * M * (t - 1) := by positivity
  have h₂ : 0 ≤ c * t * (M - 1) := by positivity
  nlinarith

/-- The substitution at each level matches the dyadic threshold exactly (dyadic
chaining step of `P:cross-prob`). -/
theorem dyadic_threshold_substitution (m : ℝ) (k : ℕ) :
    (m * (2 : ℝ) ^ ((k : ℝ) / 4)) * (2 : ℝ) ^ (-(k : ℝ) / 2) =
      m * ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k := by
  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2; ring

/-- The substituted stretched-exponential exponent has a geometric level factor
(dyadic chaining step of `P:cross-prob`). -/
theorem dyadic_substitution_rpow {m : ℝ} (hm : 0 ≤ m) (k : ℕ) :
    (m * (2 : ℝ) ^ ((k : ℝ) / 4)) ^ ((3 : ℝ) / 2) =
      m ^ ((3 : ℝ) / 2) * ((2 : ℝ) ^ ((3 : ℝ) / 8)) ^ k := by
  rw [Real.mul_rpow hm (Real.rpow_nonneg (by norm_num) _)]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2; ring

/-- The increment tail at the dyadic chaining threshold has the corresponding
stretched-exponential level factor (dyadic chaining step of `P:cross-prob`). -/
theorem dyadic_increment_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (F : ℝ → Ω → ℝ) (K c : ℝ)
    (htail : ∀ (k : ℕ) (j : Fin (2 ^ k)) (r : ℝ), 0 ≤ r →
      μ.real {ω | r * (2 : ℝ) ^ (-(k : ℝ) / 2) <
        |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω - F ((j.val : ℝ) / 2 ^ k) ω|} ≤
          K * Real.exp (-c * r ^ ((3 : ℝ) / 2)))
    {m : ℝ} (hm : 0 ≤ m) (k : ℕ) (j : Fin (2 ^ k)) :
    μ.real {ω | m * ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k <
      |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω - F ((j.val : ℝ) / 2 ^ k) ω|} ≤
      K * Real.exp (-c * m ^ ((3 : ℝ) / 2) * ((2 : ℝ) ^ ((3 : ℝ) / 8)) ^ k) := by
  have h := htail k j (m * (2 : ℝ) ^ ((k : ℝ) / 4))
    (mul_nonneg hm (Real.rpow_nonneg (by norm_num) _))
  rw [dyadic_threshold_substitution, dyadic_substitution_rpow hm] at h
  simpa only [mul_assoc] using h

/-- Countable subadditivity with a summable real majorant (dyadic chaining step of
`P:cross-prob`). -/
theorem measureReal_iUnion_le_tsum_majorant {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (s : ℕ → Set Ω) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hs : Summable a)
    (h : ∀ n, μ.real (s n) ≤ a n) : μ.real (⋃ n, s n) ≤ ∑' n, a n := by
  have hle : μ (⋃ n, s n) ≤ ENNReal.ofReal (∑' n, a n) := by
    calc
      μ (⋃ n, s n) ≤ ∑' n, μ (s n) := MeasureTheory.measure_iUnion_le s
      _ ≤ ∑' n, ENNReal.ofReal (a n) := by
        apply tsum_le_tsum
        intro n
        change μ (s n) ≤ ENNReal.ofReal (a n)
        calc
          μ (s n) = ENNReal.ofReal (μ.real (s n)) :=
            (ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top μ (s n))).symm
          _ ≤ ENNReal.ofReal (a n) := ENNReal.ofReal_le_ofReal (h n)
      _ = ENNReal.ofReal (∑' n, a n) :=
        (ENNReal.ofReal_tsum_of_nonneg ha hs).symm
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  simpa only [MeasureTheory.measureReal_def, ENNReal.toReal_ofReal (tsum_nonneg ha)] using ht

/-- The dyadic cell exceptional event has a uniform stretched-exponential tail
(dyadic chaining step of `P:cross-prob`). -/
theorem dyadicCellEvent_tail (K c : ℝ) (hK : 0 < K) (hc : 0 < c) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
      (F : ℝ → Ω → ℝ) (m : ℝ), 0 ≤ m →
      (∀ (k : ℕ) (j : Fin (2 ^ k)) (r : ℝ), 0 ≤ r →
        MeasurableSet {ω | r < |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω -
          F ((j.val : ℝ) / 2 ^ k) ω|}) →
      (∀ (k : ℕ) (j : Fin (2 ^ k)) (r : ℝ), 0 ≤ r →
        μ.real {ω | r * (2 : ℝ) ^ (-(k : ℝ) / 2) <
          |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω - F ((j.val : ℝ) / 2 ^ k) ω|} ≤
            K * Real.exp (-c * r ^ ((3 : ℝ) / 2))) →
      MeasurableSet (⋃ (k : ℕ) (j : Fin (2 ^ k)),
        {ω | m * ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k <
          |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω - F ((j.val : ℝ) / 2 ^ k) ω|}) ∧
      μ.real (⋃ (k : ℕ) (j : Fin (2 ^ k)),
        {ω | m * ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k <
          |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω - F ((j.val : ℝ) / 2 ^ k) ω|}) ≤
            A * Real.exp (-b * m ^ ((3 : ℝ) / 2)) := by
  -- Choose a summable geometric level majorant and constants independent of the process.
  let a : ℝ := (2 : ℝ) ^ ((3 : ℝ) / 8)
  let b : ℝ := c / 2
  let v : ℕ → ℝ := fun k => (2 : ℝ) ^ k * Real.exp (-b * a ^ k)
  have hb : 0 < b := by dsimp [b]; positivity
  have ha : 1 < a := by
    dsimp [a]
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  have hv : Summable v := summable_pow_mul_exp_neg_pow ha hb
  have hvnon : ∀ k, 0 ≤ v k := by intro k; dsimp [v]; positivity
  let A : ℝ := Real.exp b + K * ∑' k, v k
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, b, hA, hb, ?_⟩
  intro Ω _ μ _ F m hm hmeas htail
  constructor
  · exact measurableSet_dyadicCellEvent F hm hmeas
  · let s : ℕ → Set Ω := fun k => ⋃ j : Fin (2 ^ k),
      {ω | m * ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k <
        |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω - F ((j.val : ℝ) / 2 ^ k) ω|}
    change μ.real (⋃ k, s k) ≤ A * Real.exp (-b * m ^ ((3 : ℝ) / 2))
    -- Small thresholds use total probability; large thresholds use the level sum.
    by_cases hm1 : m ≤ 1
    · have hpow : m ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hm hm1 (by norm_num)
      have hexp : Real.exp (-b) ≤ Real.exp (-b * m ^ ((3 : ℝ) / 2)) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      have hbase : 1 ≤ A * Real.exp (-b) := by
        have hnon : 0 ≤ K * ∑' k, v k := mul_nonneg hK.le (tsum_nonneg hvnon)
        dsimp [A]
        have he : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (-b)]
      exact (MeasureTheory.measureReal_le_one).trans (hbase.trans (mul_le_mul_of_nonneg_left hexp
        hA.le))
    · have hm1' : 1 ≤ m := le_of_lt (lt_of_not_ge hm1)
      have hM : 1 ≤ m ^ ((3 : ℝ) / 2) := Real.one_le_rpow hm1' (by norm_num)
      let C : ℝ := K * Real.exp (-b * m ^ ((3 : ℝ) / 2))
      have hC : 0 ≤ C := by dsimp [C]; positivity
      -- Sum the adjacent-event estimates and split each exponential.
      have hlevel (k : ℕ) : μ.real (s k) ≤ C * v k := by
        calc
          μ.real (s k) ≤ ∑ j : Fin (2 ^ k), μ.real {ω | m * ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k <
              |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω - F ((j.val : ℝ) / 2 ^ k) ω|} :=
            MeasureTheory.measureReal_iUnion_fintype_le _
          _ ≤ ∑ _j : Fin (2 ^ k), K * Real.exp (-c * m ^ ((3 : ℝ) / 2) * a ^ k) := by
            apply Finset.sum_le_sum
            intro j hj
            exact dyadic_increment_tail μ F K c htail hm k j
          _ ≤ C * v k := by
            have ht : 1 ≤ a ^ k := one_le_pow₀ ha.le
            have he := exp_neg_mul_le_split hc.le hM ht
            dsimp [C, v, b] at *
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow,
              Nat.cast_ofNat]
            nlinarith [mul_nonneg (mul_nonneg hK.le (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k))
              (sub_nonneg.mpr he)]
      have hsum : Summable (fun k => C * v k) := hv.mul_left C
      have hu := measureReal_iUnion_le_tsum_majorant μ s (fun k => C * v k)
        (fun k => mul_nonneg hC (hvnon k)) hsum hlevel
      rw [tsum_mul_left] at hu
      have hCA : K * ∑' k, v k ≤ A := by dsimp [A]; linarith [Real.exp_pos b]
      calc
        μ.real (⋃ k, s k) ≤ C * ∑' k, v k := hu
        _ = (K * ∑' k, v k) * Real.exp (-b * m ^ ((3 : ℝ) / 2)) := by dsimp [C]; ring
        _ ≤ A * Real.exp (-b * m ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hCA (Real.exp_pos _).le

/-- Finite dyadic ancestors control each dyadic point by the geometric sum
(dyadic chaining step of `P:cross-prob`). -/
theorem dyadic_point_le_geometric {Ω : Type*} (F : ℝ → Ω → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (ω : Ω) (hω : ω ∉ ⋃ (k : ℕ) (j : Fin (2 ^ k)),
      {ω | m * ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k <
        |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω - F ((j.val : ℝ) / 2 ^ k) ω|})
    (k j : ℕ) (hj : j ≤ 2 ^ k) :
    |F ((j : ℝ) / 2 ^ k) ω - F 0 ω| ≤
      m * ∑ n ∈ Finset.range (k + 1), ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ n := by
  let q : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 4)
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  change |F ((j : ℝ) / 2 ^ k) ω - F 0 ω| ≤ m * ∑ n ∈ Finset.range (k + 1), q ^ n
  -- Pass from a point to its dyadic parent; an odd index adds one increment.
  induction k generalizing j with
  | zero =>
    have hj' : j = 0 ∨ j = 1 := by simp only [pow_zero] at hj; omega
    rcases hj' with rfl | rfl
    · simp only [Nat.cast_zero, pow_zero, zero_div, sub_self, abs_zero,
        ]
      exact mul_nonneg hm (Finset.sum_nonneg fun _ _ => pow_nonneg hq _)
    · have h := dyadic_increment_le_of_not_mem F m ω hω 0 ⟨0, by norm_num⟩
      simpa [q] using h
  | succ k ih =>
    have hp : j / 2 ≤ 2 ^ k := by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; omega
      omega
    have hi := ih (j / 2) hp
    have hdiv : j = 2 * (j / 2) + j % 2 := by omega
    have hmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
    have hsum : m * (∑ n ∈ Finset.range (k + 1 + 1), q ^ n) =
        m * (∑ n ∈ Finset.range (k + 1), q ^ n) + m * q ^ (k + 1) := by
      rw [Finset.sum_range_succ, mul_add]
    rw [hsum]
    rcases hmod with heven | hodd
    · have heq : (j : ℝ) / 2 ^ (k + 1) = ((j / 2 : ℕ) : ℝ) / 2 ^ k := by
        have hj2 : j = 2 * (j / 2) := by omega
        nth_rewrite 1 [hj2]
        rw [Nat.cast_mul, pow_succ]
        push_cast
        ring
      rw [heq]
      exact hi.trans (le_add_of_nonneg_right (mul_nonneg hm (pow_nonneg hq _)))
    · have hlt : j / 2 * 2 < 2 ^ (k + 1) := by omega
      let t : Fin (2 ^ (k + 1)) := ⟨2 * (j / 2), by omega⟩
      have hstep := dyadic_increment_le_of_not_mem F m ω hω (k + 1) t
      have hleft : ((t.val : ℕ) : ℝ) / 2 ^ (k + 1) = ((j / 2 : ℕ) : ℝ) / 2 ^ k := by
        dsimp [t]
        push_cast
        rw [pow_succ]
        ring
      have hright : (((t.val + 1 : ℕ) : ℝ) / 2 ^ (k + 1)) = (j : ℝ) / 2 ^ (k + 1) := by
        congr 2
        dsimp [t]
        omega
      rw [hleft, hright] at hstep
      change |F ((j : ℝ) / 2 ^ (k + 1)) ω - F (((j / 2 : ℕ) : ℝ) / 2 ^ k) ω| ≤
        m * q ^ (k + 1) at hstep
      have htri := abs_sub_le (F ((j : ℝ) / 2 ^ (k + 1)) ω)
        (F (((j / 2 : ℕ) : ℝ) / 2 ^ k) ω) (F 0 ω)
      linarith

/-- Outside the dyadic exceptional event, any two dyadic points in the cell differ
by at most the geometric chaining bound (dyadic chaining step of `P:cross-prob`). -/
theorem dyadic_points_le_of_not_mem {Ω : Type*} (F : ℝ → Ω → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (ω : Ω) (hω : ω ∉ ⋃ (k : ℕ) (j : Fin (2 ^ k)),
      {ω | m * ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k <
        |F (((j.val + 1 : ℕ) : ℝ) / 2 ^ k) ω - F ((j.val : ℝ) / 2 ^ k) ω|})
    (k j l i : ℕ) (hj : j ≤ 2 ^ k) (hi : i ≤ 2 ^ l) :
    |F ((j : ℝ) / 2 ^ k) ω - F ((i : ℝ) / 2 ^ l) ω| ≤
      (2 / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 4))) * m := by
  let q : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 4)
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  -- Bound both finite ancestor sums by the geometric series.
  have hsum (n : ℕ) : (∑ r ∈ Finset.range (n + 1), q ^ r) ≤ 1 / (1 - q) := by
    simpa only [Nat.Ico_zero_eq_range, pow_zero] using
      (geom_sum_Ico_le_of_lt_one (m := 0) (n := n + 1) hq hq1)
  have hx := dyadic_point_le_geometric F m hm ω hω k j hj
  have hy := dyadic_point_le_geometric F m hm ω hω l i hi
  change |F ((j : ℝ) / 2 ^ k) ω - F 0 ω| ≤ m * ∑ r ∈ Finset.range (k + 1), q ^ r at hx
  change |F ((i : ℝ) / 2 ^ l) ω - F 0 ω| ≤ m * ∑ r ∈ Finset.range (l + 1), q ^ r at hy
  have hx' := hx.trans (mul_le_mul_of_nonneg_left (hsum k) hm)
  have hy' := hy.trans (mul_le_mul_of_nonneg_left (hsum l) hm)
  have ht := abs_sub_le (F ((j : ℝ) / 2 ^ k) ω) (F 0 ω) (F ((i : ℝ) / 2 ^ l) ω)
  rw [abs_sub_comm (F 0 ω)] at ht
  change |F ((j : ℝ) / 2 ^ k) ω - F ((i : ℝ) / 2 ^ l) ω| ≤ (2 / (1 - q)) * m
  have heq : (2 / (1 - q)) * m = 2 * (m * (1 / (1 - q))) := by ring
  rw [heq]
  linarith

end PathLaws

end
