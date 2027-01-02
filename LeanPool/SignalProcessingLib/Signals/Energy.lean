/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Positivity

/-!
# Energy and time-average power

The average uses the centered window `[-N,N]` (including both endpoints) in
discrete time and `[-T,T]` in continuous time. Total energy and power are
predicates, so neither a divergent sum nor an undefined integral counts as zero.
-/

@[expose] public section

namespace SignalProcessingLib

open Filter MeasureTheory
open scoped Topology

noncomputable section

variable {V : Type*} [Norm V]

/-- The `2N + 1` sites of a centered discrete observation. -/
def sites (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

@[simp] theorem card_sites (N : ℕ) : (sites N).card = 2 * N + 1 := by
  rw [sites, Int.card_Icc]
  omega

/-- Energy in the selected discrete observation. -/
def dtWindowEnergy (x : DTSignal V) (N : ℕ) : ℝ :=
  ∑ n ∈ sites N, ‖x n‖ ^ 2

/-- Total energy of a discrete-time signal, including convergence. -/
def HasDTEnergy (x : DTSignal V) (E : ℝ) : Prop :=
  HasSum (fun n => ‖x n‖ ^ 2) E

/-- Two-sided average power of a discrete-time signal. -/
def HasDTPower (x : DTSignal V) (P : ℝ) : Prop :=
  Tendsto (fun N : ℕ => dtWindowEnergy x N / (2 * (N : ℝ) + 1)) atTop (𝓝 P)

/-- Integrated energy on a centered interval of radius `T`. -/
def ctWindowEnergy (x : CTSignal V) (T : ℝ) : ℝ :=
  ∫ t in Set.Icc (-T) T, ‖x t‖ ^ 2

/-- Total energy with respect to Lebesgue measure, including integrability. -/
def HasCTEnergy (x : CTSignal V) (E : ℝ) : Prop :=
  Integrable (fun t => ‖x t‖ ^ 2) ∧ (∫ t, ‖x t‖ ^ 2) = E

/-- Two-sided average power, with a finite integral on every compact interval. -/
def HasCTPower (x : CTSignal V) (P : ℝ) : Prop :=
  (∀ T : ℝ, IntegrableOn (fun t => ‖x t‖ ^ 2) (Set.Icc (-T) T)) ∧
    Tendsto (fun T : ℝ => ctWindowEnergy x T / (2 * T)) atTop (𝓝 P)

variable {u : DTSignal V} {x : CTSignal V} {E P : ℝ}

theorem HasDTEnergy.window_le (h : HasDTEnergy u E) (N : ℕ) :
    dtWindowEnergy u N ≤ E := by
  have hs : HasSum (fun n => ‖u n‖ ^ 2) E := h
  rw [← hs.tsum_eq]
  exact hs.summable.sum_le_tsum _ (fun n _ => sq_nonneg _)

theorem HasCTEnergy.window_le (h : HasCTEnergy x E) (T : ℝ) :
    ctWindowEnergy x T ≤ E := by
  rw [← h.2]
  exact setIntegral_le_integral h.1 (Eventually.of_forall fun _ => sq_nonneg _)

theorem HasDTEnergy.zero_power (h : HasDTEnergy u E) : HasDTPower u 0 := by
  have hd : Tendsto (fun N : ℕ => 2 * (N : ℝ) + 1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun N : ℕ => (N : ℝ)) _ tendsto_natCast_atTop_atTop
    intro N
    have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    rw [two_mul]
    exact le_trans (le_add_of_nonneg_right hn) (le_add_of_nonneg_right zero_le_one)
  refine squeeze_zero' (Eventually.of_forall ?_) (Eventually.of_forall ?_)
    ((tendsto_const_nhds (x := E)).div_atTop hd)
  · intro N
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  · intro N
    exact div_le_div_of_nonneg_right (h.window_le N) (by positivity)

theorem HasCTEnergy.zero_power (h : HasCTEnergy x E) : HasCTPower x 0 := by
  have hd : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  refine ⟨fun _ => h.1.integrableOn, squeeze_zero' ?_ ?_
    ((tendsto_const_nhds (x := E)).div_atTop hd)⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact div_le_div_of_nonneg_right (h.window_le T) (by positivity)

theorem HasDTPower.not_finite_energy (hp : HasDTPower u P) (hne : P ≠ 0) :
    ¬ ∃ E, HasDTEnergy u E := by
  rintro ⟨E, h⟩
  exact hne (tendsto_nhds_unique hp h.zero_power)

theorem HasCTPower.not_finite_energy (hp : HasCTPower x P) (hne : P ≠ 0) :
    ¬ ∃ E, HasCTEnergy x E := by
  rintro ⟨E, h⟩
  exact hne (tendsto_nhds_unique hp.2 h.zero_power.2)

theorem dtPower_of_constant_norm {a : ℝ} (h : ∀ n, ‖u n‖ = a) : HasDTPower u (a ^ 2) := by
  have hw (N : ℕ) : dtWindowEnergy u N = (2 * (N : ℝ) + 1) * a ^ 2 := by
    simp [dtWindowEnergy, h, nsmul_eq_mul]
  apply tendsto_const_nhds.congr'
  filter_upwards with N
  rw [hw, mul_div_cancel_left₀ _ (by positivity : 2 * (N : ℝ) + 1 ≠ 0)]

theorem ctPower_of_constant_norm {a : ℝ} (h : ∀ t, ‖x t‖ = a) : HasCTPower x (a ^ 2) := by
  constructor
  · intro T
    simp only [h]
    exact integrableOn_const measure_Icc_lt_top.ne
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hle : -T ≤ T := (neg_nonpos.mpr hT.le).trans hT.le
    simp only [ctWindowEnergy, h, setIntegral_const, Real.volume_real_Icc_of_le hle,
      smul_eq_mul, sub_neg_eq_add, ← two_mul]
    rw [mul_div_cancel_left₀ _ (by positivity : 2 * T ≠ 0)]

end

end SignalProcessingLib
