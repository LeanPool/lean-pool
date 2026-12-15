/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Positive-duration transfer for the marked C143 cutoff estimate

The charge-one error bound propagates through the actual Boolean-corner
difference without taking any derivative of the uncapped signal.
-/

open Filter Set
open scoped BigOperators Topology

@[expose] public section

noncomputable section

namespace C143MarkedCutoffTransfer

/-- Nonnegative durations in a Boolean corner when the chosen step is nonnegative. -/
def corner {m : ℕ} (h : ℝ) (b : Fin m → Bool) : Fin m → ℝ :=
  fun i => if b i then h else 0

/-- Alternating sign determined by the number of zero-duration coordinates. -/
def cornerSign {m : ℕ} (b : Fin m → Bool) : ℂ :=
  (-1 : ℂ) ^ (m - (Finset.univ.filter fun i => b i).card)

/-- Equation (25), with chronological word length given by the corner dimension. -/
def rectangularDifference {m : ℕ} (F : (Fin m → ℝ) → ℂ) (h : ℝ) : ℂ :=
  (h ^ m)⁻¹ • ∑ b : Fin m → Bool, cornerSign b * F (corner h b)

/-- The last upper bound in (B20) for the marked tail. -/
def markedBound (Q B : ℕ) (x : ℝ) : ℝ :=
  ((2 : ℝ)^Q / (Real.sqrt (B : ℝ) * (Q.factorial : ℝ))) *
    x^(2 * Q + 1) * Real.exp (2 * x^2)

/-- A pointwise error bound on all corners is amplified by at most the factor
in Eq. (B30). -/
theorem corner_error_bound {m : ℕ} (F G : (Fin m → ℝ) → ℂ) {h E : ℝ}
    (hh : 0 < h) (hE : ∀ b, ‖F (corner h b) - G (corner h b)‖ ≤ E) :
    ‖rectangularDifference F h - rectangularDifference G h‖ ≤
      (h ^ m)⁻¹ * ((2 : ℝ)^m * E) := by
  simp only [rectangularDifference, ← smul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hh.le _))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg hh.le _))
  calc
    _ ≤ ∑ b : Fin m → Bool, ‖cornerSign b * (F (corner h b) - G (corner h b))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _b : Fin m → Bool, E := by
      apply Finset.sum_le_sum
      intro b _
      simpa [cornerSign, norm_mul, norm_pow] using hE b
    _ = _ := by simp

private theorem markedBound_small_step (Q B : ℕ) {a h : ℝ}
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    markedBound Q B (a * h) ≤
      (((2 : ℝ)^Q / (Real.sqrt (B : ℝ) * (Q.factorial : ℝ))) *
        a^(2 * Q + 1) * Real.exp (2 * a^2)) * h^(2 * Q + 1) := by
  have hDrive : a * h ≤ a := mul_le_of_le_one_right ha hh1
  have hExp : Real.exp (2 * (a * h)^2) ≤ Real.exp (2 * a^2) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ha hh) hDrive 2) (by norm_num)
  unfold markedBound
  calc
    _ ≤ ((2 : ℝ)^Q / (Real.sqrt (B : ℝ) * (Q.factorial : ℝ))) *
        (a * h)^(2 * Q + 1) * Real.exp (2 * a^2) := by
      apply mul_le_mul_of_nonneg_left hExp
      positivity
    _ = _ := by rw [mul_pow]; ring

/-- At the scalar cutoff threshold, the uncapped corner difference has the
same right limit as the capped corner difference, assuming the marked
bound on the actual pair of signals. -/
theorem tendsto_of_marked_cutoff {m Q B : ℕ} (F G : (Fin m → ℝ) → ℂ)
    (hCap : m ≤ 2 * Q) {a : ℝ} (ha : 0 ≤ a) (jet : ℂ)
    (hMarked : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ b, ‖F (corner h b) - G (corner h b)‖ ≤ markedBound Q B (a * h))
    (hCapped : Tendsto (rectangularDifference G) (𝓝[>] 0) (𝓝 jet)) :
    Tendsto (rectangularDifference F) (𝓝[>] 0) (𝓝 jet) := by
  let k := 2 * Q + 1 - m
  let C := ((2 : ℝ)^Q / (Real.sqrt (B : ℝ) * (Q.factorial : ℝ))) *
    a^(2 * Q + 1) * Real.exp (2 * a^2)
  have hk : k ≠ 0 := by dsimp [k]; omega
  have hmk : m + k = 2 * Q + 1 := by dsimp [k]; omega
  have hPos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hSmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
  have hError : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ‖rectangularDifference F h - rectangularDifference G h‖ ≤
        ((2 : ℝ)^m * C) * h^k := by
    filter_upwards [hPos, hSmall, hMarked] with h hh hh1 hM
    calc
      _ ≤ (h ^ m)⁻¹ * ((2 : ℝ)^m * markedBound Q B (a * h)) :=
        corner_error_bound F G hh hM
      _ ≤ (h ^ m)⁻¹ * ((2 : ℝ)^m * (C * h^(2 * Q + 1))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (markedBound_small_step Q B ha hh.le hh1)
            (by positivity)) (inv_nonneg.mpr (pow_nonneg hh.le _))
      _ = _ := by
        rw [← hmk, pow_add]
        field_simp [ne_of_gt hh]
  have hPower : Tendsto (fun h : ℝ => ((2 : ℝ)^m * C) * h^k)
      (𝓝[>] 0) (𝓝 0) := by
    have hCont : Continuous (fun h : ℝ => ((2 : ℝ)^m * C) * h^k) :=
      continuous_const.mul (continuous_id.pow k)
    have hAt : ContinuousWithinAt (fun h : ℝ => ((2 : ℝ)^m * C) * h^k)
        (Ioi 0) 0 := hCont.continuousWithinAt
    unfold ContinuousWithinAt at hAt
    simpa only [zero_pow hk, mul_zero] using hAt
  have hZero : Tendsto (fun h =>
      rectangularDifference F h - rectangularDifference G h) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' hError hPower
  simpa only [sub_add_cancel, zero_add] using hZero.add hCapped

/-- Equal observations at nonnegative durations identify the two jet values
once each capped-to-observation limit has been obtained. -/
theorem jet_eq_of_equal_observations {m : ℕ} (F G : (Fin m → ℝ) → ℂ)
    (hEqual : ∀ x, (∀ i, 0 ≤ x i) → F x = G x) {jF jG : ℂ}
    (hF : Tendsto (rectangularDifference F) (𝓝[>] 0) (𝓝 jF))
    (hG : Tendsto (rectangularDifference G) (𝓝[>] 0) (𝓝 jG)) :
    jF = jG := by
  have hPos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  apply tendsto_nhds_unique_of_eventuallyEq hF hG
  filter_upwards [hPos] with h hh
  unfold rectangularDifference
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  have hCorner (i) : 0 ≤ corner h b i := by
    by_cases hi : b i = true
    · simpa [corner, hi] using hh.le
    · simp [corner, hi]
  rw [hEqual (corner h b) hCorner]

/-- The closed charge-path bound used in (B22). One-sided bounds count the
steps from the initial and final vacuum separately. -/
theorem closed_charge_path_below_cutoff {n Q : ℕ} (p : ℕ → ℕ)
    (hStart : p 0 = 0) (hEnd : p n = 0)
    (hStep : ∀ i < n, p (i + 1) ≤ p i + 1 ∧ p i ≤ p (i + 1) + 1)
    (hCut : n ≤ 2 * Q + 1) : ∀ i ≤ n, p i ≤ Q := by
  have hFromStart : ∀ i ≤ n, p i ≤ i := by
    intro i
    induction i with
    | zero => exact fun _ => hStart.le
    | succ i ih =>
      intro hi
      have h₁ := (hStep i (by omega)).1
      have h₂ := ih (by omega)
      omega
  have hFromEnd : ∀ i ≤ n, p (n - i) ≤ i := by
    intro i
    induction i with
    | zero => simpa using hEnd.le
    | succ i ih =>
      intro hi
      have hpos : n - (i + 1) < n := by omega
      have hnext : n - (i + 1) + 1 = n - i := by omega
      have h₁ := (hStep _ hpos).2
      rw [hnext] at h₁
      have h₂ := ih (by omega)
      omega
  intro i hi
  have h₁ := hFromStart i hi
  have h₂ := hFromEnd (n - i) (by omega)
  rw [show n - (n - i) = i by omega] at h₂
  omega

end C143MarkedCutoffTransfer

end

end
