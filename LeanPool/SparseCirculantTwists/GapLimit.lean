/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Minimum

/-! The asymptotic consequences of the finite combinatorial estimate. -/

@[expose] public section

noncomputable section
namespace Twist

/-- The finite estimate used below. d is the ceiling of half the degree. -/
def GapEstimate : Prop :=
  ∀ (n : ℕ) [NeZero n] (T : Finset (ZMod n)), (circulant T).Connected →
    (∀ p, p ≠ 0 → ¬ Stable T p) → ∀ d : ℕ,
    (circulant T).degree 0 ≤ 2 * d → 2 * d ≤ (circulant T).degree 0 + 1 →
    2 ≤ Real.log d / 10000 →
    (n : ℝ) < 4 ^ d * Real.exp (-3 * (Real.log d / 10000))

/-- Absorb the odd-degree factor of two in the exponential saving. -/
theorem gap_bound (h : GapEstimate) {n : ℕ} [NeZero n] {T : Finset (ZMod n)}
    (hc : (circulant T).Connected) (hs : ∀ p, p ≠ 0 → ¬ Stable T p)
    {d : ℕ} (hl : (circulant T).degree 0 ≤ 2 * d)
    (hu : 2 * d ≤ (circulant T).degree 0 + 1) (hd : 2 ≤ Real.log d / 10000) :
    (n : ℝ) < 2 ^ (circulant T).degree 0 * Real.exp (-2 * (Real.log d / 10000)) := by
  let δ := (circulant T).degree 0
  let c := Real.log d / 10000
  have hpow : (4 : ℝ) ^ d ≤ 2 ^ δ * 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hu
  have he : (2 : ℝ) ≤ Real.exp c := by
    change 2 ≤ c at hd
    linarith only [hd, Real.add_one_le_exp c]
  calc
    _ < 4 ^ d * Real.exp (-3 * c) := h n T hc hs d hl hu hd
    _ ≤ (2 ^ δ * 2) * Real.exp (-3 * c) := mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ ≤ (2 ^ δ * Real.exp c) * Real.exp (-3 * c) := by gcongr
    _ = 2 ^ δ * Real.exp (-2 * c) := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf

/-- The real-valued degree gap, extended by zero at order zero. -/
def degreeLogGap (n : ℕ) : ℝ :=
  if h : n = 0 then 0
  else
    letI : NeZero n := ⟨h⟩
    (minNoStableDegree n : ℝ) - Real.logb 2 n

/-- Explicit real lower bound in the range where the finite estimate applies. -/
theorem gap_explicit (h : GapEstimate) {n : ℕ} [NeZero n]
    (hn : 2 * Real.exp 20000 ≤ Real.logb 2 n) :
    Real.log (Real.logb 2 n / 2) / (5000 * Real.log 2) < degreeLogGap n := by
  let δ := minNoStableDegree n
  let d := (δ + 1) / 2
  have hl : δ ≤ 2 * d := by unfold d; omega
  have hu : 2 * d ≤ δ + 1 := by unfold d; omega
  obtain ⟨hmem, hmin⟩ := minNoStableDegree_spec n
  have hlow : Real.logb 2 n ≤ δ := Nat.ceil_le.mp hmin
  have hd : Real.logb 2 n / 2 ≤ d := by
    have hreal : (δ : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hl
    linarith
  have hx : 0 < Real.logb 2 n / 2 := by linarith [Real.exp_pos 20000]
  have hlog := Real.log_le_log hx hd
  have hd' : 2 ≤ Real.log d / 10000 := by
    have hle : Real.exp 20000 ≤ (d : ℝ) := by linarith
    have hbound := Real.log_le_log (Real.exp_pos _) hle
    rw [Real.log_exp] at hbound
    linarith
  obtain ⟨T, hc, he, hs⟩ := hmem
  change (circulant T).degree 0 = δ at he
  have hb := gap_bound h hc hs (d := d) (by rwa [he]) (by rwa [he]) hd'
  rw [he] at hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hlb := Real.log_lt_log hn' hb
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlb
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [degreeLogGap, dite_eq_right (NeZero.ne n)]
  change _ < (δ : ℝ) - Real.logb 2 n
  rw [div_lt_iff₀ (by positivity : 0 < 5000 * Real.log 2)]
  rw [show ((δ : ℝ) - Real.logb 2 n) * (5000 * Real.log 2) =
      5000 * ((δ : ℝ) * Real.log 2 - Real.log n) by
    rw [Real.logb]
    field_simp]
  linarith only [hlb, hlog]

/-- Equivalent power-law form of the finite gap bound. -/
theorem gap_bound_rpow (h : GapEstimate) {n : ℕ} [NeZero n] {T : Finset (ZMod n)}
    (hc : (circulant T).Connected) (hs : ∀ p, p ≠ 0 → ¬ Stable T p)
    {d : ℕ} (hl : (circulant T).degree 0 ≤ 2 * d)
    (hu : 2 * d ≤ (circulant T).degree 0 + 1) (hd : 2 ≤ Real.log d / 10000) :
    (n : ℝ) < 2 ^ (circulant T).degree 0 * (d : ℝ) ^ (-(2 : ℝ) / 10000) := by
  have hp : 0 < (d : ℝ) := by
    have hne : d ≠ 0 := by intro e; norm_num [e] at hd
    positivity
  rw [Real.rpow_def_of_pos hp,
    show Real.log d * (-(2 : ℝ) / 10000) = -2 * (Real.log d / 10000) by ring]
  exact gap_bound h hc hs hl hu hd

open Filter in
theorem gap_tendsto (h : GapEstimate) :
    Tendsto degreeLogGap atTop atTop := by
  have hbase : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop 1, hbase.eventually (eventually_ge_atTop (2
    * Real.exp 20000)),
    hbase.eventually (eventually_ge_atTop (2 * Real.exp (b * (5000 * Real.log 2))))] with n hn h₁ h₂
  let : NeZero n := ⟨by omega⟩
  apply le_trans _ (gap_explicit h (n := n) h₁).le
  rw [le_div_iff₀ (by positivity : 0 < 5000 * Real.log 2)]
  have he : Real.exp (b * (5000 * Real.log 2)) ≤ Real.logb 2 n / 2 := by
    change 2 * Real.exp (b * (5000 * Real.log 2)) ≤ Real.logb 2 n at h₂
    linarith only [h₂]
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) he

end Twist
