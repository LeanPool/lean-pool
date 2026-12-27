/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BubbleNucleationBarrier.Evolution

import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Attainment: runaway growth, collapse, driven targets

Supercritical bubbles attain every declared radius
target in finite steps and their free energy becomes
negative. Subcritical bubbles collapse through zero
in finite steps. Exact arrival at the critical radius
from elsewhere is obstructed. Driven step size,
surface coefficient, and volume coefficient each
attain declared targets uniquely. Candidate only;
no added numbers.
-/

namespace LeanPool.BubbleNucleationBarrier

public section

theorem supercritical_exceeds_target
    {a b h R : Rat} (ha : 0 < a) (hh : 0 < h)
    (hc : critRadius a b < R) (T : Rat) :
    ∃ n : Nat, T < iter a b h n R := by
  have hq : 1 < 1 + 3 * a * h := factor_gt_one ha hh
  have hd : 0 < R - critRadius a b := by grind
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((T - critRadius a b) / (R - critRadius a b)) hq
  refine ⟨n, ?_⟩
  have hmul := Rat.mul_lt_mul_of_pos_right hn hd
  have heq : (T - critRadius a b) / (R - critRadius a b)
      * (R - critRadius a b) = T - critRadius a b := by
    grind
  rw [iter_eq (by grind : a ≠ 0) R n]
  grind

theorem supercritical_energy_eventually_negative
    {a b h R : Rat} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (hc : critRadius a b < R) :
    ∃ n : Nat, freeEnergy a b (iter a b h n R) < 0 := by
  obtain ⟨n, hn⟩ := supercritical_exceeds_target
    ha hh hc (zeroRadius a b)
  exact ⟨n, freeEnergy_neg_of_gt_zeroRadius ha hb hn⟩

theorem supercritical_deviation_exceeds
    {a b h R : Rat} (ha : 0 < a) (hh : 0 < h)
    (hc : critRadius a b < R) (T : Rat) :
    ∃ n : Nat, T < iter a b h n R - critRadius a b := by
  obtain ⟨n, hn⟩ := supercritical_exceeds_target
    ha hh hc (T + critRadius a b)
  refine ⟨n, ?_⟩
  generalize iter a b h n R = X at hn ⊢
  grind

theorem supercritical_growth_exceeds
    {a b h R : Rat} (ha : 0 < a) (hh : 0 < h)
    (hc : critRadius a b < R) (T : Rat) :
    ∃ n : Nat, T < growth a b (iter a b h n R) := by
  obtain ⟨n, hn⟩ := supercritical_deviation_exceeds
    ha hh hc (T / (3 * a))
  refine ⟨n, ?_⟩
  rw [growth_eq (by grind : a ≠ 0)]
  have hmul := Rat.mul_lt_mul_of_pos_left hn
    (show (0 : Rat) < 3 * a by grind)
  have heq : 3 * a * (T / (3 * a)) = T := by grind
  generalize iter a b h n R - critRadius a b = X at hmul ⊢
  grind

theorem subcritical_below_target
    {a b h R : Rat} (ha : 0 < a) (hh : 0 < h)
    (hc : R < critRadius a b) (T : Rat) :
    ∃ n : Nat, iter a b h n R < T := by
  have hq : 1 < 1 + 3 * a * h := factor_gt_one ha hh
  have hd : 0 < critRadius a b - R := by grind
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((critRadius a b - T) / (critRadius a b - R)) hq
  refine ⟨n, ?_⟩
  have hmul := Rat.mul_lt_mul_of_pos_right hn hd
  have heq : (critRadius a b - T)
        / (critRadius a b - R)
        * (critRadius a b - R)
      = critRadius a b - T := by grind
  rw [iter_eq (by grind : a ≠ 0) R n]
  have hsign : (1 + 3 * a * h) ^ n * (R - critRadius a b)
      = -((1 + 3 * a * h) ^ n
        * (critRadius a b - R)) := by grind
  rw [hsign]
  grind

theorem subcritical_collapse
    {a b h R : Rat} (ha : 0 < a) (hh : 0 < h)
    (hc : R < critRadius a b) :
    ∃ n : Nat, iter a b h n R ≤ 0 := by
  obtain ⟨n, hn⟩ := subcritical_below_target ha hh hc 0
  exact ⟨n, by generalize iter a b h n R = X at hn ⊢; grind⟩

theorem iter_zero_step (a b R : Rat) :
    ∀ n : Nat, iter a b 0 n R = R
  | 0 => rfl
  | n + 1 => by
    have ih := iter_zero_step a b R n
    rw [iter_succ, ih]
    simp [step]

theorem driven_step_size_attainment
    {a b R T : Rat} (hg : growth a b R ≠ 0) :
    ∃ h : Rat, step a b h R = T
      ∧ ∀ h' : Rat, step a b h' R = T → h' = h := by
  refine ⟨(T - R) / growth a b R, ?_, ?_⟩
  · simp [step]
    grind
  · intro h' heq
    unfold step at heq
    have hprod : h' * growth a b R = T - R := by grind
    grind

theorem driven_surface_attainment
    {a T : Rat} (ha : a ≠ 0) :
    ∃ b : Rat, critRadius a b = T
      ∧ ∀ b' : Rat, critRadius a b' = T → b' = b := by
  refine ⟨3 * a * T / 2, ?_, ?_⟩
  · simp [critRadius]
    grind
  · intro b' heq
    simp [critRadius] at heq
    grind

theorem driven_volume_attainment
    {b T : Rat} (hb : 0 < b) (hT : 0 < T) :
    ∃ a : Rat, 0 < a ∧ critRadius a b = T
      ∧ ∀ a' : Rat, a' ≠ 0 → critRadius a' b = T
        → a' = a := by
  refine ⟨2 * b / (3 * T), ?_, ?_, ?_⟩
  · exact div_pos_of_pos_of_pos (by grind) (by grind)
  · simp [critRadius]
    grind
  · intro a' ha' heq
    simp [critRadius] at heq
    grind

theorem driven_start_attainment
    {a b h T : Rat} (ha : a ≠ 0)
    (hq : 1 + 3 * a * h ≠ 0) :
    ∃ R : Rat, step a b h R = T
      ∧ ∀ R' : Rat, step a b h R' = T → R' = R := by
  refine ⟨critRadius a b
    + (T - critRadius a b) / (1 + 3 * a * h), ?_, ?_⟩
  · have hdev := step_sub_critRadius (a := a) (b := b)
      (h := h)
      (R := critRadius a b
        + (T - critRadius a b) / (1 + 3 * a * h)) ha
    have heq : (1 + 3 * a * h)
        * (critRadius a b
          + (T - critRadius a b) / (1 + 3 * a * h)
          - critRadius a b)
        = T - critRadius a b := by grind
    generalize step a b h
      (critRadius a b
        + (T - critRadius a b) / (1 + 3 * a * h)) = X
      at hdev ⊢
    grind
  · intro R' heq
    have hdev := step_sub_critRadius (a := a) (b := b)
      (h := h) (R := R') ha
    rw [heq] at hdev
    have hprod : (1 + 3 * a * h)
        * (R' - critRadius a b)
        = T - critRadius a b := by grind
    grind

/-! ## Main declarations 6-8 -/

/-- Main 6: supercritical attainment. Every declared
radius, deviation, and growth target is exceeded in
finite steps, and free energy becomes negative. -/
theorem supercritical_growth_attainment
    {a b h R T : Rat} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (hc : critRadius a b < R) :
    (∃ n : Nat, T < iter a b h n R)
    ∧ (∃ n : Nat, T < iter a b h n R - critRadius a b)
    ∧ (∃ n : Nat, T < growth a b (iter a b h n R))
    ∧ (∃ n : Nat, freeEnergy a b (iter a b h n R) < 0)
    ∧ (∀ n : Nat, iter a b h n R ≠ critRadius a b) := by
  exact ⟨supercritical_exceeds_target ha hh hc T,
    supercritical_deviation_exceeds ha hh hc T,
    supercritical_growth_exceeds ha hh hc T,
    supercritical_energy_eventually_negative
      ha hb hh hc,
    fun n => iter_ne_critRadius_of_ne ha hh
      (by grind) n⟩

/-- Main 7: subcritical collapse. Every declared
target is undershot in finite steps, in particular
the radius collapses through zero, and exact arrival
at the critical radius is obstructed. -/
theorem subcritical_collapse_attainment
    {a b h R T : Rat} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (hc : R < critRadius a b) :
    (∃ n : Nat, iter a b h n R < T)
    ∧ (∃ n : Nat, iter a b h n R ≤ 0)
    ∧ (∀ n : Nat, iter a b h n R ≠ critRadius a b)
    ∧ (∀ n : Nat, iter a b h n R < critRadius a b)
    ∧ 0 < critRadius a b := by
  exact ⟨subcritical_below_target ha hh hc T,
    subcritical_collapse ha hh hc,
    fun n => iter_ne_critRadius_of_ne ha hh
      (by grind) n,
    fun n => iter_lt_critRadius ha hh hc n,
    critRadius_pos ha hb⟩

/-- Main 8: critical radius is frozen, zero step is
frozen, and driven step size, surface coefficient,
volume coefficient, and starting radius each attain
declared targets uniquely. -/
theorem critical_frozen_and_driven_attainment
    {a b h R T : Rat} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (hT : 0 < T)
    (hg : growth a b R ≠ 0) :
    (∀ n : Nat,
      iter a b h n (critRadius a b) = critRadius a b)
    ∧ (∀ n : Nat, iter a b 0 n R = R)
    ∧ (∃ h' : Rat, step a b h' R = T
        ∧ ∀ h'' : Rat, step a b h'' R = T → h'' = h')
    ∧ (∃ b' : Rat, critRadius a b' = T
        ∧ ∀ b'' : Rat, critRadius a b'' = T → b'' = b')
    ∧ (∃ a' : Rat, 0 < a' ∧ critRadius a' b = T
        ∧ ∀ a'' : Rat, a'' ≠ 0 → critRadius a'' b = T
          → a'' = a')
    ∧ (∃ R' : Rat, step a b h R' = T
        ∧ ∀ R'' : Rat, step a b h R'' = T → R'' = R') := by
  have hq : 1 + 3 * a * h ≠ 0 := by
    have hpos := factor_pos ha hh
    grind
  exact ⟨fun n => iter_critRadius (by grind) n,
    fun n => iter_zero_step a b R n,
    driven_step_size_attainment hg,
    driven_surface_attainment (by grind),
    driven_volume_attainment hb hT,
    driven_start_attainment (by grind) hq⟩

end

end LeanPool.BubbleNucleationBarrier
