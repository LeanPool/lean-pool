/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeQuadraticWeightedLimit

/-! # The actual grid modulus on the original continuous martingale paths -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal MeasureTheory Topology

namespace C201.Levy

/-- Gives the indexed point of the uniform grid with the specified number plus one steps. -/
def gridDate (s t : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  s + (t - s) * k / (n + 1 : ℕ)
/-- Gives the real step width of the uniform time grid. -/
def dt (s t : ℝ≥0) (n : ℕ) : ℝ :=
  ((t : ℝ) - (s : ℝ)) / (n + 1 : ℕ)

theorem gridDate_start (s t : ℝ≥0) (n : ℕ) : gridDate s t n 0 = s := by simp [gridDate]

theorem gridDate_end {s t : ℝ≥0} (h : s ≤ t) (n : ℕ) : gridDate s t n (n + 1) = t := by
  simp [gridDate, add_comm s, tsub_add_cancel_of_le h]

theorem gridDate_mono (s t : ℝ≥0) (n : ℕ) : Monotone (gridDate s t n) := by
  intro k l h
  dsimp [gridDate]
  gcongr

theorem gridDate_lag {s t : ℝ≥0} (h : s ≤ t) (n k : ℕ) :
    (gridDate s t n (k + 1) : ℝ) - (gridDate s t n k : ℝ) = dt s t n := by
  simp only [gridDate, dt, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub h,
    NNReal.coe_natCast, Nat.cast_add, Nat.cast_one, NNReal.coe_one]
  ring

theorem dt_zero (s t : ℝ≥0) : Tendsto (dt s t) atTop (𝓝 0) := by
  exact
    (tendsto_const_div_atTop_nhds_zero_nat ((t : ℝ) - (s : ℝ))).comp (tendsto_add_atTop_nat 1)

/-- Takes the maximum of zero and the first specified number of terms. -/
def prefixMax (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (prefixMax f k) (f k)

theorem prefixMax_nonneg (f : ℕ → ℝ) (n : ℕ) : 0 ≤ prefixMax f n := by
  induction n with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (le_max_left _ _)

theorem le_prefixMax (f : ℕ → ℝ) {k n : ℕ} (hk : k < n) : f k ≤ prefixMax f n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · exact (ih h).trans (le_max_left _ _)
    · exact le_max_right _ _

theorem prefixMax_le (f : ℕ → ℝ) (n : ℕ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ k < n, f k ≤ c) :
    prefixMax f n ≤ c := by
  induction n with
  | zero => exact hc
  | succ m ih => exact max_le (ih fun k hk => h k (Nat.lt_succ_of_lt hk)) (h m m.lt_succ_self)

theorem prefixMax_measurable {Ω : Type*} [MeasurableSpace Ω] (f : ℕ → Ω → ℝ)
    (hf : ∀ k, Measurable (f k)) (n : ℕ) :
    Measurable (fun ω => prefixMax (fun k => f k ω) n) := by
  induction n with
  | zero => exact measurable_const
  | succ k ih => exact ih.max (hf k)

/-- Caps the largest absolute process increment on the grid at one. -/
def gridWeight {Ω : Type*} (s t : ℝ≥0) (U : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  min 1 (prefixMax (fun k => |U (gridDate s t n (k + 1)) ω - U (gridDate s t n k) ω|) (n + 1))

theorem gridWeight_mem {Ω : Type*} (s t : ℝ≥0) (U : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gridWeight s t U n ω ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (prefixMax_nonneg _ _), min_le_left _ _⟩

theorem gridWeight_measurable {Ω : Type*} [MeasurableSpace Ω] (s t : ℝ≥0) {U : ℝ≥0 → Ω → ℝ}
    (h : ∀ r, Measurable (U r)) (n : ℕ) : Measurable (gridWeight s t U n) :=
  measurable_const.min
    (prefixMax_measurable _ (fun _ => continuous_abs.measurable.comp ((h _).sub (h _))) _)

theorem gridWeight_tendsto {Ω : Type*} {s t : ℝ≥0} (h : s ≤ t) {U : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (fun r => U r ω)) : Tendsto (gridWeight s t U · ω) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨δ, dp, hd⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous
        (hc.continuousOn : ContinuousOn (fun r => U r ω) (Icc s t)))
      (ε / 2) (by positivity)
  filter_upwards [(dt_zero s t).eventually (Iio_mem_nhds dp)] with n hm
  have m := gridDate_mono s t n
  have inI (k : ℕ) (hk : k ≤ n + 1) : gridDate s t n k ∈ Icc s t :=
    ⟨(gridDate_start s t n).symm.le.trans (m (Nat.zero_le k)),
      (m hk).trans (gridDate_end h n).le⟩
  have ab (k : ℕ) (hk : k < n + 1) :
    |U (gridDate s t n (k + 1)) ω - U (gridDate s t n k) ω| ≤ ε / 2 := by
    have d : dist (gridDate s t n (k + 1)) (gridDate s t n k) < δ := by
      change dist (gridDate s t n (k + 1) : ℝ) (gridDate s t n k : ℝ) < δ
      rw [Real.dist_eq,
        abs_of_nonneg
          (sub_nonneg.mpr
            (show (gridDate s t n k : ℝ) ≤ (gridDate s t n (k + 1) : ℝ) from
              m (Nat.le_succ k))),
        gridDate_lag h]
      exact hm
    exact (hd _ (inI _ (Nat.succ_le_of_lt hk)) _ (inI _ hk.le) d).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gridWeight_mem s t U n ω).1]
  exact
    lt_of_le_of_lt ((min_le_right _ _).trans (prefixMax_le _ _ (by positivity) ab))
      (by linarith)

end C201.Levy
