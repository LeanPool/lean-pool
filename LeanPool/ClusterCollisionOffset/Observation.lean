/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.ClusterCollisionOffset.Evolution
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.ExistsUnique
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Reconstructing the drag law from three separation samples

Both components start at position zero. At ticks one, two and three, the signed
sector-minus-gas displacements determine the first two second differences.
Their ratio gives retention. The first difference and the first sampled
displacement then give the two initial speeds.
-/

namespace LeanPool.ClusterCollisionOffset

public section

/-- A fit to the first three signed displacements with positive initial speeds and
retention in the physical stable range. The triple is sector speed, gas speed, retention. -/
@[expose] def separationSamplesFit (s₁ s₂ s₃ : Rat) (parameters : Rat × Rat × Rat) : Prop :=
  let (v, u, q) := parameters
  0 < v ∧ 0 < u ∧ 0 ≤ q ∧ q < 1 ∧
    sepAt v u q 1 = s₁ ∧ sepAt v u q 2 = s₂ ∧ sepAt v u q 3 = s₃

private theorem sampled_accelerations (v u q : Rat) :
    sepAt v u q 2 - 2 * sepAt v u q 1 = (1 - q) * u ∧
      sepAt v u q 3 - 2 * sepAt v u q 2 + sepAt v u q 1 = q * ((1 - q) * u) := by
  have second := sepAt_succ v u q 1
  have third := sepAt_succ v u q 2
  have first := sepAt_one v u q
  norm_num only [pow_one] at second
  constructor
  · linear_combination second - first
  · linear_combination third - second

/-- For positive gas speed and retention below one, three separation measurements recover
retention and both initial speeds through two discrete second differences. -/
theorem separation_samples_inverse {v u q s₁ s₂ s₃ : Rat} (hu : 0 < u) (hq : q < 1)
    (at₁ : sepAt v u q 1 = s₁) (at₂ : sepAt v u q 2 = s₂) (at₃ : sepAt v u q 3 = s₃) :
    let a := s₂ - 2 * s₁
    let b := s₃ - 2 * s₂ + s₁
    q = b / a ∧ u = a / (1 - q) ∧ v = s₁ + u := by
  have ⟨first, second⟩ := sampled_accelerations v u q
  rw [at₁, at₂] at first
  rw [at₁, at₂, at₃] at second
  have difference_pos : 0 < s₂ - 2 * s₁ := by
    rw [first]
    exact mul_pos (sub_pos.mpr hq) hu
  have initial := sepAt_one v u q
  rw [at₁] at initial
  refine ⟨?_, ?_, ?_⟩
  · apply (eq_div_iff difference_pos.ne').2
    rw [first, second]
  · exact (eq_div_iff (sub_pos.mpr hq).ne').2 (by rw [first, mul_comm])
  · linear_combination -initial

/-- The first three signed displacements admit exactly one positive-speed fit with retention
in `[0, 1)` precisely under the second-difference and sector-speed conditions below. -/
theorem separation_samples_feasible_iff (s₁ s₂ s₃ : Rat) :
    let a := s₂ - 2 * s₁
    let b := s₃ - 2 * s₂ + s₁
    (∃! parameters : Rat × Rat × Rat, separationSamplesFit s₁ s₂ s₃ parameters) ↔
      0 < a ∧ 0 ≤ b ∧ b < a ∧ 0 < s₁ + a / (1 - b / a) := by
  let a := s₂ - 2 * s₁
  let b := s₃ - 2 * s₂ + s₁
  change (∃! parameters, separationSamplesFit s₁ s₂ s₃ parameters) ↔
    0 < a ∧ 0 ≤ b ∧ b < a ∧ 0 < s₁ + a / (1 - b / a)
  constructor
  · rintro ⟨⟨v, u, q⟩, ⟨hv, hu, hq₀, hq₁, h₁, h₂, h₃⟩, _⟩
    have ⟨first, second⟩ := sampled_accelerations v u q
    rw [h₁, h₂] at first
    rw [h₁, h₂, h₃] at second
    change a = (1 - q) * u at first
    change b = q * ((1 - q) * u) at second
    have ha : 0 < a := by
      rw [first]
      exact mul_pos (sub_pos.mpr hq₁) hu
    rw [← first] at second
    have ⟨retention, gas, sector⟩ := separation_samples_inverse hu hq₁ h₁ h₂ h₃
    change q = b / a at retention
    change u = a / (1 - q) at gas
    refine ⟨ha, ?_, ?_, ?_⟩
    · rw [second]
      exact mul_nonneg hq₀ ha.le
    · rw [second]
      simpa using mul_lt_mul_of_pos_right hq₁ ha
    · rw [← retention, ← gas, ← sector]
      exact hv
  · rintro ⟨ha, hb₀, hb₁, hv⟩
    let q := b / a
    let u := a / (1 - q)
    let v := s₁ + u
    have hq₀ : 0 ≤ q := div_nonneg hb₀ ha.le
    have hq₁ : q < 1 := (div_lt_one ha).2 hb₁
    have hu : 0 < u := div_pos ha (sub_pos.mpr hq₁)
    have first : (1 - q) * u = a := by
      have hgas := (div_eq_iff (sub_pos.mpr hq₁).ne').1 (show a / (1 - q) = u from rfl)
      simpa only [mul_comm] using hgas.symm
    have second : q * a = b := ((div_eq_iff ha.ne').1 (show b / a = q from rfl)).symm
    have ⟨firstModel, secondModel⟩ := sampled_accelerations v u q
    have h₁ : sepAt v u q 1 = s₁ := by
      rw [sepAt_one]
      dsimp [v]
      ring
    have h₂ : sepAt v u q 2 = s₂ := by
      rw [h₁, first] at firstModel
      dsimp [a] at firstModel
      linarith only [firstModel]
    have h₃ : sepAt v u q 3 = s₃ := by
      rw [h₁, h₂, first, second] at secondModel
      dsimp [b] at secondModel
      linarith only [secondModel]
    refine ⟨(v, u, q), ⟨hv, hu, hq₀, hq₁, h₁, h₂, h₃⟩, ?_⟩
    rintro ⟨otherV, otherU, otherQ⟩ ⟨_, otherUpos, _, otherQlt, other₁, other₂, other₃⟩
    have ⟨retention, gas, sector⟩ :=
      separation_samples_inverse otherUpos otherQlt other₁ other₂ other₃
    change otherQ = q at retention
    rw [retention] at gas
    change otherU = u at gas
    rw [gas] at sector
    change otherV = v at sector
    rw [retention, gas, sector]

/-- Two physically feasible triples with nearby signed observations have nearby recovered
parameters. The first second difference and the retention gap are bounded below at the
reference fit, and the comparison gas speed is bounded above. -/
theorem separation_samples_stability
    {v u q v' u' q' s₁ s₂ s₃ t₁ t₂ t₃ ε differenceFloor retentionGap gasCeiling : Rat}
    (fit : separationSamplesFit s₁ s₂ s₃ (v, u, q))
    (fit' : separationSamplesFit t₁ t₂ t₃ (v', u', q'))
    (hFloor : 0 < differenceFloor) (hGap : 0 < retentionGap)
    (hCurvature : differenceFloor ≤ s₂ - 2 * s₁)
    (hRetention : retentionGap ≤ 1 - q) (hGas : u' ≤ gasCeiling)
    (h₁ : |s₁ - t₁| ≤ ε) (h₂ : |s₂ - t₂| ≤ ε) (h₃ : |s₃ - t₃| ≤ ε) :
    |q - q'| ≤ 7 * ε / differenceFloor ∧
    |u - u'| ≤ (3 * ε + gasCeiling * (7 * ε / differenceFloor)) / retentionGap ∧
    |v - v'| ≤ ε + (3 * ε + gasCeiling * (7 * ε / differenceFloor)) / retentionGap := by
  rcases fit with ⟨_, hu, _, hq, at₁, at₂, at₃⟩
  rcases fit' with ⟨_, hu', hq₀', hq', at₁', at₂', at₃'⟩
  let a := s₂ - 2 * s₁
  let a' := t₂ - 2 * t₁
  let b := s₃ - 2 * s₂ + s₁
  let b' := t₃ - 2 * t₂ + t₁
  have ⟨hA, hB⟩ := sampled_accelerations v u q
  have ⟨hA', hB'⟩ := sampled_accelerations v' u' q'
  rw [at₁, at₂] at hA
  rw [at₁', at₂'] at hA'
  rw [at₁, at₂, at₃] at hB
  rw [at₁', at₂', at₃'] at hB'
  change a = (1 - q) * u at hA
  change a' = (1 - q') * u' at hA'
  change b = q * ((1 - q) * u) at hB
  change b' = q' * ((1 - q') * u') at hB'
  have ha : 0 < a := hFloor.trans_le hCurvature
  obtain ⟨h₁L, h₁R⟩ := abs_le.1 h₁
  obtain ⟨h₂L, h₂R⟩ := abs_le.1 h₂
  obtain ⟨h₃L, h₃R⟩ := abs_le.1 h₃
  have haBound : |a - a'| ≤ 3 * ε := by
    refine abs_le.2 ⟨?_, ?_⟩ <;> dsimp [a, a'] <;> linarith
  have hbBound : |b - b'| ≤ 4 * ε := by
    refine abs_le.2 ⟨?_, ?_⟩ <;> dsimp [b, b'] <;> linarith
  have hqSplit : a * (q - q') = (b - b') - q' * (a - a') := by
    rw [hA, hA', hB, hB']
    ring
  have hscaledQ : a * |q - q'| ≤ 7 * ε := by
    calc
      a * |q - q'| = |a * (q - q')| := by rw [abs_mul, abs_of_pos ha]
      _ ≤ |b - b'| + q' * |a - a'| := by
        rw [hqSplit]
        simpa only [← sub_eq_add_neg, abs_neg, abs_mul, abs_of_nonneg hq₀'] using
          (abs_add_le (b - b') (- (q' * (a - a'))))
      _ ≤ 7 * ε := by
        have hqBound := mul_le_of_le_one_left (abs_nonneg (a - a')) hq'.le
        linarith only [hqBound, haBound, hbBound]
  have hqBound : |q - q'| ≤ 7 * ε / differenceFloor := by
    apply (le_div_iff₀ hFloor).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hCurvature (abs_nonneg _)).trans hscaledQ
  have hGasSplit : (1 - q) * (u - u') = (a - a') + u' * (q - q') := by
    rw [hA, hA']
    ring
  have hscaledGas : (1 - q) * |u - u'| ≤ 3 * ε + gasCeiling * (7 * ε / differenceFloor) := by
    calc
      (1 - q) * |u - u'| = |(1 - q) * (u - u')| := by
        rw [abs_mul, abs_of_pos (hGap.trans_le hRetention)]
      _ ≤ |a - a'| + u' * |q - q'| := by
        rw [hGasSplit]
        simpa only [abs_mul, abs_of_nonneg hu'.le] using (abs_add_le (a - a') (u' * (q - q')))
      _ ≤ 3 * ε + gasCeiling * (7 * ε / differenceFloor) :=
        add_le_add haBound (mul_le_mul hGas hqBound (abs_nonneg _) (hu'.le.trans hGas))
  have hGasBound : |u - u'| ≤ (3 * ε + gasCeiling * (7 * ε / differenceFloor)) / retentionGap := by
    apply (le_div_iff₀ hGap).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hRetention (abs_nonneg _)).trans hscaledGas
  have hSector := (separation_samples_inverse hu hq at₁ at₂ at₃).2.2
  have hSector' := (separation_samples_inverse hu' hq' at₁' at₂' at₃').2.2
  have hSectorSplit : v - v' = (s₁ - t₁) + (u - u') := by rw [hSector, hSector']; ring
  refine ⟨hqBound, hGasBound, ?_⟩
  rw [hSectorSplit]
  exact (abs_add_le (s₁ - t₁) (u - u')).trans (add_le_add h₁ hGasBound)

end

end LeanPool.ClusterCollisionOffset
