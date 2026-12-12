/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.TangentBounds
public import LeanPool.ExponentialGraph.GraphBounds
public import LeanPool.ExponentialGraph.CoefficientCount
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.TypeStar
import Mathlib.Tactic.Lemma

/-! # Absorbing the analytic bounds into dimension-dependent exponents -/

public section
namespace ExponentialGraph
open MvPolynomial

lemma exponential_uniform_scalar {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    {C M U : ℝ} (hC : 1 ≤ C) (hM : 1 ≤ M) (hU : 1 ≤ U) (hlogU : Real.log U ≤ M) :
    let N := Fintype.card (BoxExponents n (2 * k))
    let a := 2 * k
    let m := 2 * n
    let T := Real.exp (C * k * M / N)
    (N : ℝ) * T * (2 * (a : ℝ)) ^ 2 * m * U ^ (a * m) ≤
      Real.exp ((C + 5 * m + 8) * k * M) := by
  dsimp only
  let N := Fintype.card (BoxExponents n (2 * k))
  let a := 2 * k
  let m := 2 * n
  let T := Real.exp (C * k * M / N)
  have ha : 0 < a := by dsimp [a]; omega
  have hm : 0 < m := by dsimp [m]; omega
  have hN : 1 ≤ N := by
    change 1 ≤ Fintype.card (BoxExponents n (2 * k))
    rw [card_boxExponents]
    exact pow_pos ha _
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  change _ * T * (2 * (a : ℝ)) ^ 2 * m * U ^ (a * m) ≤ _
  have hLp : 0 < (N : ℝ) * T * (2 * (a : ℝ)) ^ 2 * m * U ^ (a * m) := by
    dsimp only [T]; positivity
  rw [← Real.log_le_log_iff hLp (Real.exp_pos _), Real.log_exp]
  rw [Real.log_mul (by dsimp only [T]; positivity) (by positivity),
    Real.log_mul (by dsimp only [T]; positivity) (by positivity),
    Real.log_mul (by dsimp only [T]; positivity) (by positivity),
    Real.log_mul (by positivity) (Real.exp_ne_zero _), show Real.log T = _ from Real.log_exp _,
    Real.log_pow, Real.log_pow]
  have hNlog : Real.log (N : ℝ) ≤ (m : ℝ) * (2 * k) := by
    change Real.log (Fintype.card (BoxExponents n (2 * k)) : ℝ) ≤ _
    rw [card_boxExponents, Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos (by positivity)).trans
      (by push_cast; linarith)) (by positivity)
  have hTlog : C * k * M / (N : ℝ) ≤ C * k * M := div_le_self (by positivity) hNR
  have hAlog := Real.log_le_sub_one_of_pos (show 0 < 2 * (a : ℝ) by positivity)
  have hMlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m by positivity)
  have hkM : (1 : ℝ) ≤ k * M := one_le_mul_of_one_le_of_one_le hkR hM
  have hkm : (k : ℝ) ≤ k * M := le_mul_of_one_le_right (by positivity) hM
  have h₁ := mul_le_mul_of_nonneg_left hkm (show (0 : ℝ) ≤ 2 * m by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hkM (show (0 : ℝ) ≤ m by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hlogU (show (0 : ℝ) ≤ (a * m : ℕ) by positivity)
  push_cast at h₃ ⊢
  have hax : (a : ℝ) = 2 * k := by simp [a]
  rw [hax] at hAlog h₃ ⊢
  have hmx : (m : ℝ) = 2 * (n : ℝ) := by simp [m]
  rw [← hmx]
  nlinarith only [hNlog, hTlog, hAlog, hMlog, h₁, h₂, h₃, hkm]

lemma coefficientBox_radius {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ}
    {c : ι → ℤ} (hc : c ∈ coefficientBox ι T) : ∀ i, |(c i : ℝ)| ≤ T := by
  intro i
  rw [coefficientBox, Finset.mem_Icc] at hc
  have hu := Int.floor_le T
  have h₁ : -((⌊T⌋ : ℤ) : ℝ) ≤ (c i : ℝ) := by exact_mod_cast hc.1 i
  have h₂ : (c i : ℝ) ≤ ((⌊T⌋ : ℤ) : ℝ) := by exact_mod_cast hc.2 i
  exact abs_le.mpr ⟨by linarith, h₂.trans hu⟩

end ExponentialGraph
