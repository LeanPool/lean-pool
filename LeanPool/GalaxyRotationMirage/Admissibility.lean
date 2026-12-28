/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.GalaxyRotationMirage.Attainment
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Feasibility of a nonnegative two-shell trajectory

The signed excesses can converge to a flat profile even if a shell would need
a negative excess to reach it. In the stable band, the two endpoint checks
(initial value and limiting excess) suffice when there is no sign reversal.
For sign-reversing iterates, the first sample is the only additional check.
-/

namespace LeanPool.GalaxyRotationMirage

public section

private theorem inner_affine {p q b1 b2 x y : Rat} (hsum : p + q ≠ 0) (n : Nat) :
    (evolve p q b1 b2 x y n).1 = limitX p q b1 b2 x y +
      powR (factor p q) n * (x - limitX p q b1 b2 x y) := by
  rw [evolve_fst_closed hsum n, limitX_eq hsum]
  ring

private theorem outer_affine {p q b1 b2 x y : Rat} (hsum : p + q ≠ 0) (n : Nat) :
    (evolve p q b1 b2 x y n).2 = limitY p q b1 b2 x y +
      powR (factor p q) n * (y - limitY p q b1 b2 x y) := by
  rw [evolve_snd_closed hsum n, limitY_eq hsum]
  ring

private theorem power_at_most_one {r : Rat} (hr : absR r ≤ 1) (n : Nat) :
    powR r n ≤ 1 := by
  calc
    powR r n ≤ absR (powR r n) := le_absR _
    _ = powR (absR r) n := absR_powR r n
    _ ≤ 1 := powR_le_one (absR_nonneg r) hr n

private theorem negative_base_le_power {r : Rat} (hr : absR r ≤ 1)
    (hnegative : r ≤ 0) (n : Nat) : r ≤ powR r n := by
  cases n with
  | zero =>
    rw [powR_zero]
    linarith
  | succ n =>
    rw [powR_succ]
    have h := mul_le_mul_of_nonpos_left (power_at_most_one hr n) hnegative
    simpa only [mul_one] using h

private theorem affine_nonnegative_between {r initial target : Rat}
    (hr : 0 ≤ r) (hle : r ≤ 1) (hi : 0 ≤ initial) (ht : 0 ≤ target) :
    0 ≤ target + r * (initial - target) := by
  have hfirst := mul_nonneg hr hi
  have hsecond := mul_nonneg (sub_nonneg.mpr hle) ht
  linarith only [hfirst, hsecond]

private theorem affine_power_nonnegative {r initial target : Rat}
    (hr : absR r ≤ 1) (hi : 0 ≤ initial) (ht : 0 ≤ target)
    (hfirst : 0 ≤ target + r * (initial - target)) (n : Nat) :
    0 ≤ target + powR r n * (initial - target) := by
  by_cases hdiff : 0 ≤ initial - target
  · by_cases hsign : 0 ≤ r
    · exact affine_nonnegative_between
        (powR_nonneg hsign n) (power_at_most_one hr n) hi ht
    · have hlo := negative_base_le_power hr (le_of_not_ge hsign) n
      linarith only [mul_le_mul_of_nonneg_right hlo hdiff, hfirst]
  · have hdiff' := le_of_not_ge hdiff
    have hmul := mul_le_mul_of_nonpos_right (power_at_most_one hr n) hdiff'
    linarith only [hmul, hi]

/-- A limiting speed below a shell's baseline forces a strictly negative excess
at a finite step of the signed trajectory. -/
theorem negative_excess_of_limit_below {p q b1 b2 x y : Rat}
    (hp : 0 < p) (hq : 0 < q) (hstable : p + q < 2) :
    (limitLevel p q b1 b2 x y < b1 → ∃ n, (evolve p q b1 b2 x y n).1 < 0) ∧
      (limitLevel p q b1 b2 x y < b2 → ∃ n, (evolve p q b1 b2 x y n).2 < 0) := by
  constructor
  · intro h
    obtain ⟨n, _, herror, _⟩ :=
      flatness_tolerance (b1 := b1) (b2 := b2) (x := x) (y := y) hp hq hstable (sub_pos.mpr h)
    have hbound := (le_absR _).trans_lt herror
    unfold limitX excessFor at hbound
    exact ⟨n, by linarith only [hbound]⟩
  · intro h
    obtain ⟨n, _, _, herror⟩ :=
      flatness_tolerance (b1 := b1) (b2 := b2) (x := x) (y := y) hp hq hstable (sub_pos.mpr h)
    have hbound := (le_absR _).trans_lt herror
    unfold limitY excessFor at hbound
    exact ⟨n, by linarith only [hbound]⟩

/-- In the stable positive-gain band, both excesses remain nonnegative exactly when
the initial and first-step excesses are nonnegative and the plateau is at least
both baryonic baselines. -/
theorem stable_nonnegative_excess_iff {p q b1 b2 x y : Rat}
    (hp : 0 < p) (hq : 0 < q) (hstable : p + q < 2) :
    (∀ n : Nat, 0 ≤ (evolve p q b1 b2 x y n).1 ∧ 0 ≤ (evolve p q b1 b2 x y n).2) ↔
      (0 ≤ x ∧ 0 ≤ y) ∧ (0 ≤ stepX p b1 b2 x y ∧ 0 ≤ stepY q b1 b2 x y) ∧
        (b1 ≤ limitLevel p q b1 b2 x y ∧ b2 ≤ limitLevel p q b1 b2 x y) := by
  have hsum : p + q ≠ 0 := by linarith
  constructor
  · intro h
    have hexit := negative_excess_of_limit_below
      (b1 := b1) (b2 := b2) (x := x) (y := y) hp hq hstable
    refine ⟨h 0, h 1, ?_, ?_⟩
    · by_contra! hbelow
      obtain ⟨n, hn⟩ := hexit.1 hbelow
      exact (not_lt_of_ge (h n).1) hn
    · by_contra! hbelow
      obtain ⟨n, hn⟩ := hexit.2 hbelow
      exact (not_lt_of_ge (h n).2) hn
  · rintro ⟨⟨hx, hy⟩, ⟨hxnext, hynext⟩, hb1, hb2⟩ n
    have hr := (factor_abs_lt_one hp hq hstable).le
    have hxlimit := (excessFor_nonneg_iff _ _).2 hb1
    have hylimit := (excessFor_nonneg_iff _ _).2 hb2
    change 0 ≤ (evolve p q b1 b2 x y 1).1 at hxnext
    change 0 ≤ (evolve p q b1 b2 x y 1).2 at hynext
    rw [inner_affine hsum, powR_succ, powR_zero, mul_one] at hxnext
    rw [outer_affine hsum, powR_succ, powR_zero, mul_one] at hynext
    rw [inner_affine hsum, outer_affine hsum]
    exact ⟨affine_power_nonnegative hr hx hxlimit hxnext n,
      affine_power_nonnegative hr hy hylimit hynext n⟩

/-- With no sign reversal and a nonnegative start, the two baryonic baselines alone
determine whether the excesses stay nonnegative. -/
theorem nonoscillatory_nonnegative_excess_iff {p q b1 b2 x y : Rat}
    (hp : 0 < p) (hq : 0 < q) (hsum : p + q ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∀ n : Nat, 0 ≤ (evolve p q b1 b2 x y n).1 ∧ 0 ≤ (evolve p q b1 b2 x y n).2) ↔
      b1 ≤ limitLevel p q b1 b2 x y ∧ b2 ≤ limitLevel p q b1 b2 x y := by
  rw [stable_nonnegative_excess_iff hp hq (by linarith)]
  constructor
  · exact fun h => h.2.2
  · rintro ⟨hb1, hb2⟩
    have hsum' : p + q ≠ 0 := by linarith
    have hr := factor_nonneg_of_sum_le_one hsum
    have hr1 : factor p q ≤ 1 := by unfold factor; linarith
    have hxlimit := (excessFor_nonneg_iff _ _).2 hb1
    have hylimit := (excessFor_nonneg_iff _ _).2 hb2
    refine ⟨⟨hx, hy⟩, ⟨?_, ?_⟩, hb1, hb2⟩
    · change 0 ≤ (evolve p q b1 b2 x y 1).1
      rw [inner_affine hsum', powR_succ, powR_zero, mul_one]
      exact affine_nonnegative_between hr hr1 hx hxlimit
    · change 0 ≤ (evolve p q b1 b2 x y 1).2
      rw [outer_affine hsum', powR_succ, powR_zero, mul_one]
      exact affine_nonnegative_between hr hr1 hy hylimit

end

end LeanPool.GalaxyRotationMirage
