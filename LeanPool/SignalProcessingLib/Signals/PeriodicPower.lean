/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Energy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Power of a periodic signal

The observation can start at any phase. Its energy is trapped between the energies
of `k` and `k + 1` complete periods. This gives a finite-window estimate before taking
a limit. Any positive period works.
-/

@[expose] public section

namespace SignalProcessingLib

open Filter MeasureTheory
open scoped Topology

noncomputable section

private theorem period_error {k : ℕ} {p L E W : ℝ} (hp : 0 < p) (hL : 0 < L) (he : 0 ≤ E)
    (hl : k * p ≤ L) (hu : L ≤ (k + 1 : ℝ) * p)
    (hw : k * E ≤ W) (hw' : W ≤ (k + 1 : ℝ) * E) :
    |W / L - E / p| ≤ E / L := by
  have hl' := mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mpr hl) he
  have hu' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr hu) he
  rw [show W / L - E / p = (W - L / p * E) / L by field_simp, abs_div,
    abs_of_pos hL, div_le_div_iff_of_pos_right hL, abs_le]
  constructor <;> linarith

private theorem limit_of_period_error {ι : Type*} [Preorder ι] {L W : ι → ℝ}
    {E P : ℝ} (hlt : Tendsto L atTop atTop)
    (hw : ∀ᶠ i in atTop, |W i / L i - P| ≤ E / L i) :
    Tendsto (fun i => W i / L i) atTop (𝓝 P) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hw
    ((tendsto_const_nhds (x := E)).div_atTop hlt)

variable {V : Type*} [Norm V]

/-- Energy of `m` consecutive samples starting at `a`. -/
def dtBlockEnergy (x : DTSignal V) (a : ℤ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, ‖x (a + i)‖ ^ 2

theorem dtBlockEnergy_add (x : DTSignal V) (a : ℤ) (m n : ℕ) :
    dtBlockEnergy x a (m + n) = dtBlockEnergy x a m + dtBlockEnergy x (a + m) n := by
  simp [dtBlockEnergy, Finset.sum_range_add, add_assoc]

theorem dtBlockEnergy_mono (x : DTSignal V) (a : ℤ) : Monotone (dtBlockEnergy x a) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun _ _ _ => sq_nonneg _)

theorem dtWindowEnergy_eq_block (x : DTSignal V) (N : ℕ) :
    dtWindowEnergy x N = dtBlockEnergy x (-(N : ℤ)) (2 * N + 1) := by
  rw [dtWindowEnergy, sites, Int.Icc_eq_finset_map, Finset.sum_map,
    show ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 by omega]
  rfl

variable {x : DTSignal V} {p : ℕ}

/-- Translating a complete cycle by one sample removes and adds equal terms. -/
theorem dtBlockEnergy_periodic (h : Function.Periodic x (p : ℤ)) (a : ℤ) :
    dtBlockEnergy x a p = dtBlockEnergy x 0 p := by
  have step (t : ℤ) : dtBlockEnergy x (t + 1) p = dtBlockEnergy x t p := by
    have he := congrArg (dtBlockEnergy x t) (Nat.add_comm 1 p)
    rw [dtBlockEnergy_add, dtBlockEnergy_add x t p 1, Nat.cast_one] at he
    have one (b : ℤ) : dtBlockEnergy x b 1 = ‖x b‖ ^ 2 := by simp [dtBlockEnergy]
    rw [one, one, h t] at he
    linarith
  have hp : Function.Periodic (fun t => dtBlockEnergy x t p) 1 := step
  simpa using hp.zsmul a 0

theorem dtBlockEnergy_cycles (h : Function.Periodic x (p : ℤ)) (a : ℤ) (k : ℕ) :
    dtBlockEnergy x a (k * p) = k * dtBlockEnergy x 0 p := by
  induction k with
  | zero => simp [dtBlockEnergy]
  | succ k ih =>
    rw [Nat.succ_mul, dtBlockEnergy_add, ih, dtBlockEnergy_periodic h (a + ↑(k * p)),
      Nat.cast_succ, add_mul, one_mul]

/-- Estimating power from any `m` samples costs at most one cycle's energy divided by `m`. -/
theorem dtBlockPower_error (h : Function.Periodic x (p : ℤ)) (hp : 0 < p)
    (a : ℤ) {m : ℕ} (hm : 0 < m) :
    |dtBlockEnergy x a m / m - dtBlockEnergy x 0 p / p| ≤ dtBlockEnergy x 0 p / m := by
  let k := m / p
  have hl : k * p ≤ m := Nat.div_mul_le_self m p
  have hu : m ≤ (k + 1) * p := (Nat.lt_mul_div_succ m hp).le.trans_eq (Nat.mul_comm _ _)
  refine period_error (k := k) (by exact_mod_cast hp) (by exact_mod_cast hm)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by exact_mod_cast hl) (by exact_mod_cast hu) ?_ ?_
  · rw [← dtBlockEnergy_cycles h a]
    exact dtBlockEnergy_mono x a hl
  · rw [← Nat.cast_succ, ← dtBlockEnergy_cycles h a]
    exact dtBlockEnergy_mono x a hu

/-- Any positive integer period gives the same two-sided average. -/
theorem dtPower_of_periodic (h : Function.Periodic x (p : ℤ)) (hp : 0 < p) :
    HasDTPower x (dtBlockEnergy x 0 p / p) := by
  have hl : Tendsto (fun N : ℕ => 2 * (N : ℝ) + 1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun N : ℕ => (N : ℝ)) _ tendsto_natCast_atTop_atTop
    intro N
    have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  refine limit_of_period_error (W := dtWindowEnergy x) (E := dtBlockEnergy x 0 p) hl ?_
  filter_upwards with N
  rw [dtWindowEnergy_eq_block]
  simpa using dtBlockPower_error h hp (-(N : ℤ)) (m := 2 * N + 1) (by omega)

variable {u : CTSignal V} {P : ℝ}

/-- Integrated squared norm over a cycle starting at the origin.
Use with the explicit interval-integrability hypothesis in `ctPower_of_periodic`. -/
def ctPeriodEnergy (u : CTSignal V) (P : ℝ) : ℝ := ∫ t in (0 : ℝ)..P, ‖u t‖ ^ 2

/-- At any starting phase, incomplete cycles contribute at most one cycle's energy
to the absolute error in accumulated energy relative to the long-time rate. -/
theorem ctBlockPower_error (h : Function.Periodic u P) (hp : 0 < P)
    (hi : IntervalIntegrable (fun t => ‖u t‖ ^ 2) volume 0 P) (a : ℝ) {L : ℝ} (hl : 0 < L) :
    |(∫ t in a..a + L, ‖u t‖ ^ 2) / L - ctPeriodEnergy u P / P| ≤ ctPeriodEnergy u P / L := by
  let f := fun t => ‖u t‖ ^ 2
  have hf : Function.Periodic f P := fun t => by simp [f, h t]
  have hi' := hf.intervalIntegrable₀ hp.ne' hi
  have hn (t : ℝ) : 0 ≤ f t := sq_nonneg _
  have he : 0 ≤ ctPeriodEnergy u P := intervalIntegral.integral_nonneg hp.le (fun t _ => hn t)
  have cycles (j : ℕ) : (∫ t in a..a + j * P, f t) = j * ctPeriodEnergy u P := by
    have ht := hf.intervalIntegral_add_zsmul_eq (j : ℤ) a hi'
    rw [hf.intervalIntegral_add_eq a 0] at ht
    simpa only [zsmul_eq_mul, Int.cast_natCast, zero_add, ctPeriodEnergy] using ht
  let k := ⌊L / P⌋₊
  have hk : k * P ≤ L := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hl.le hp.le))
  have hu : L ≤ (k + 1 : ℝ) * P := (div_le_iff₀ hp).mp (Nat.lt_floor_add_one _).le
  refine period_error hp hl he hk hu ?_ ?_
  · rw [← cycles k]
    exact intervalIntegral.integral_mono_interval le_rfl
      (le_add_of_nonneg_right (by positivity)) (by linarith)
      (Eventually.of_forall hn) (hi' _ _)
  · rw [← Nat.cast_succ, ← cycles]
    exact intervalIntegral.integral_mono_interval le_rfl (le_add_of_nonneg_right hl.le)
      (by push_cast; linarith) (Eventually.of_forall hn) (hi' _ _)

/-- Only one period needs to be square integrable. The averaging window is centered. -/
theorem ctPower_of_periodic (h : Function.Periodic u P) (hp : 0 < P)
    (hi : IntervalIntegrable (fun t => ‖u t‖ ^ 2) volume 0 P) :
    HasCTPower u (ctPeriodEnergy u P / P) := by
  have hf : Function.Periodic (fun t => ‖u t‖ ^ 2) P :=
    fun t => congrArg (fun v => ‖v‖ ^ 2) (h t)
  have hi' := hf.intervalIntegrable₀ hp.ne' hi
  constructor
  · intro T
    exact ((intervalIntegrable_iff' (by finiteness)).mp (hi' (-T) T)).mono_set
      Set.Icc_subset_uIcc
  · have hl : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    refine limit_of_period_error (W := ctWindowEnergy u) (E := ctPeriodEnergy u P) hl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have he := ctBlockPower_error h hp hi (-T) (L := 2 * T) (by positivity)
    rw [show -T + 2 * T = T by ring, intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc] at he
    exact he

end

end SignalProcessingLib
