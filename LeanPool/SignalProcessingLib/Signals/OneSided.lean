/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Pulses
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Steps and one-sided decaying signals

The inclusion of the sample at zero matters for finite windows. The limiting
two-sided average power of a unit step is one half on both time axes.
-/

@[expose] public section

namespace SignalProcessingLib

open Filter MeasureTheory
open scoped Topology

noncomputable section

/-- Causal geometric sequence, including the initial value one. -/
def rightGeometric (r : ℝ) : DTSignal ℝ :=
  fun n => if 0 ≤ n then r ^ n.toNat else 0

/-- Causal exponential with decay rate `a`. -/
def rightExponential (a : ℝ) : CTSignal ℝ :=
  fun t => if 0 ≤ t then Real.exp (-a * t) else 0

theorem rightGeometric_energy {r : ℝ} (hr : |r| < 1) :
    HasDTEnergy (rightGeometric r) (1 - r ^ 2)⁻¹ := by
  have hsq : r ^ 2 < 1 := by
    simpa [sq_abs] using pow_lt_one₀ (abs_nonneg r) hr (by decide : (2 : ℕ) ≠ 0)
  have hn : Function.Injective (fun n : ℕ => (n : ℤ)) := by
    intro i j h
    change (i : ℤ) = j at h
    exact_mod_cast h
  unfold HasDTEnergy
  apply (hn.hasSum_iff ?_).mp
  · have he : (fun n : ℕ => ‖rightGeometric r n‖ ^ 2) = fun n => (r ^ 2) ^ n := by
      funext n
      rw [rightGeometric, ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast, Real.norm_eq_abs,
        sq_abs, ← pow_mul, ← pow_mul, Nat.mul_comm]
    change HasSum (fun n : ℕ => ‖rightGeometric r n‖ ^ 2) _
    rw [he]
    exact hasSum_geometric_of_lt_one (sq_nonneg _) hsq
  · intro n h
    have hneg : ¬ 0 ≤ n := fun hn' => h ⟨n.toNat, Int.toNat_of_nonneg hn'⟩
    simp [rightGeometric, hneg]

theorem rightExponential_energy {a : ℝ} (ha : 0 < a) :
    HasCTEnergy (rightExponential a) (1 / (2 * a)) := by
  have hn : - (2 * a) < 0 := neg_lt_zero.mpr (by positivity)
  have he : (fun t => ‖rightExponential a t‖ ^ 2) =
      (Set.Ici 0).indicator (fun t => Real.exp (-(2 * a) * t)) := by
    funext t
    by_cases ht : 0 ≤ t
    · simp only [rightExponential, Set.indicator, Set.mem_Ici, ht, ↓reduceIte]
      rw [Real.norm_eq_abs, sq_abs, sq, ← Real.exp_add]
      congr 1
      ring
    · simp [rightExponential, Set.indicator, ht]
  rw [HasCTEnergy, he, integrable_indicator_iff measurableSet_Ici,
    integral_indicator measurableSet_Ici,
    integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi hn]
  exact ⟨(integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi hn 0), by simp⟩

theorem sample_rightExponential (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    sample τ (rightExponential a) = rightGeometric (Real.exp (-a * τ)) := by
  funext n
  have hz : 0 ≤ (n : ℝ) ↔ 0 ≤ n := by exact_mod_cast Iff.rfl
  simp only [sample, rightExponential, rightGeometric, mul_nonneg_iff_of_pos_right hτ, hz]
  split_ifs with hn
  · have he : (n.toNat : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn
    rw [← Real.exp_natCast_mul, he]
    congr 1
    ring
  · rfl

theorem dtStep_window (N : ℕ) :
    dtWindowEnergy (dtStep : DTSignal ℝ) N = N + 1 := by
  have he (n : ℤ) : ‖(dtStep n : ℝ)‖ ^ 2 = if 0 ≤ n then 1 else 0 := by
    by_cases h : 0 ≤ n <;> simp [dtStep, h]
  have hs : (sites N).filter (fun n => 0 ≤ n) = Finset.Icc 0 (N : ℤ) := by
    ext n
    simp only [sites, Finset.mem_filter, Finset.mem_Icc]
    omega
  simp only [dtWindowEnergy, he, ← Finset.sum_filter, hs]
  simp [Int.card_Icc]

theorem dtStep_power : HasDTPower (dtStep : DTSignal ℝ) (1 / 2) := by
  have hl : Tendsto (fun N : ℕ => 2 * (N : ℝ) + 1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun N : ℕ => (N : ℝ)) _ tendsto_natCast_atTop_atTop
    intro N
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hp := (tendsto_const_nhds (x := (1 : ℝ) / 2)).add
    ((tendsto_const_nhds (x := (1 : ℝ) / 2)).div_atTop hl)
  rw [add_zero] at hp
  apply hp.congr'
  filter_upwards with N
  rw [dtStep_window]
  field_simp
  ring

private theorem step_squared : (fun t => ‖ctStep t‖ ^ 2) =
    (Set.Ici 0).indicator (fun _ : ℝ => (1 : ℝ)) := by
  funext t
  by_cases ht : 0 ≤ t <;> simp [ctStep, Set.indicator, ht]

theorem ctStep_window {T : ℝ} (hT : 0 ≤ T) : ctWindowEnergy ctStep T = T := by
  have hs : Set.Icc (-T) T ∩ Set.Ici 0 = Set.Icc 0 T := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
    constructor
    · exact fun h => ⟨h.2, h.1.2⟩
    · exact fun h => ⟨⟨(neg_nonpos.mpr hT).trans h.1, h.2⟩, h.1⟩
  rw [ctWindowEnergy, step_squared, integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici, Set.inter_comm, hs, setIntegral_const,
    Real.volume_real_Icc_of_le hT, smul_eq_mul, mul_one, sub_zero]

theorem ctStep_power : HasCTPower ctStep (1 / 2) := by
  constructor
  · intro T
    rw [step_squared]
    exact (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).indicator measurableSet_Ici
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [ctStep_window hT.le]
    field_simp

end

end SignalProcessingLib
