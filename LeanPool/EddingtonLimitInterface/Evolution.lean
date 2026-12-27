/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.EddingtonLimitInterface.Basic

/-! # Eddington limit interface: luminosity relaxation evolution

Luminosity relaxes toward a declared target at a declared gain. Each step scales the
luminosity deviation by `1 - gain`. The accumulated deviation is a geometric sum, and
under the stated assumptions the candidate margin becomes negative in finitely many steps.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known Eddington
relations and the specified dynamics.
No values are assigned and no data is invented.
Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin
is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout;
no root or floating point.
-/

namespace LeanPool.EddingtonLimitInterface

public section
/-- Luminosity after `n` relaxation steps toward `target` at the declared gain, starting at `x`. -/
@[expose] def lumIter (target gain x : Rat) :
    Nat → Rat
  | 0 => x
  | n + 1 => lumIter target gain x n
      + gain * (target - lumIter target gain x n)

/-- Geometric sum of the first `n` powers. -/
@[expose] def geomSum (r : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => geomSum r n + powR r n
theorem lumIter_zero (target gain x : Rat) :
    lumIter target gain x 0 = x := rfl

theorem lumIter_succ (target gain x : Rat)
    (n : Nat) :
    lumIter target gain x (n + 1)
      = lumIter target gain x n
        + gain * (target
          - lumIter target gain x n) := rfl

theorem relaxStep_deviation (target gain x : Rat) :
    (x + gain * (target - x)) - target
      = (1 - gain) * (x - target) := by
  grind

/-- The scalar luminosity error has the same geometric factor as the two-site difference in
`LeanPool.PreparedStability.relaxIter_diff`. The margin statements below apply it to the
candidate opacity-dependent limit. -/
theorem lumIter_deviation (target gain x : Rat)
    (n : Nat) :
    lumIter target gain x n - target
      = powR (1 - gain) n * (x - target) := by
  induction n with
  | zero => grind [lumIter, powR]
  | succ k ih =>
    rw [lumIter_succ, powR_succ]
    have hstep := relaxStep_deviation target gain
      (lumIter target gain x k)
    grind

theorem lumIter_closed (target gain x : Rat)
    (n : Nat) :
    lumIter target gain x n
      = target + powR (1 - gain) n * (x - target) := by
  have h := lumIter_deviation target gain x n
  grind

theorem stable_factor_abs_lt_one {gain : Rat}
    (h0 : 0 < gain) (h2 : gain < 2) : absR (1 - gain) < 1 := by
  by_cases h : (0 : Rat) ≤ 1 - gain
  · rw [absR_of_nonneg h]; grind
  · rw [absR_of_nonpos (by grind)]; grind

theorem deviation_abs (target gain x : Rat) (n : Nat) :
    absR (lumIter target gain x n - target)
      = powR (absR (1 - gain)) n
        * absR (x - target) := by
  rw [lumIter_deviation, absR_mul, absR_powR]

theorem lumIter_one (target gain x : Rat) :
    lumIter target gain x 1
      = x + gain * (target - x) := rfl

theorem lumIter_target_fixed (target gain : Rat)
    (n : Nat) :
    lumIter target gain target n = target := by
  have h := lumIter_closed target gain target n
  grind

theorem powR_one (n : Nat) : powR 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [powR_succ, ih]; grind

theorem lumIter_gain_zero (target x : Rat)
    (n : Nat) :
    lumIter target 0 x n = x := by
  have h := lumIter_closed target 0 x n
  rw [show (1 : Rat) - 0 = 1 by grind, powR_one] at h
  grind

theorem lumIter_gain_one (target x : Rat) :
    lumIter target 1 x 1 = target := by
  rw [lumIter_one]
  grind

theorem geomSum_zero (r : Rat) : geomSum r 0 = 0 := rfl

theorem geomSum_succ (r : Rat) (n : Nat) :
    geomSum r (n + 1) = geomSum r n + powR r n := rfl

theorem geomSum_one (n : Nat) :
    geomSum 1 n = n := by
  induction n with
  | zero => grind [geomSum]
  | succ k ih =>
    rw [geomSum_succ, ih, powR_one]
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [hcast]

/-- Accumulated width deviation: each step adds the
current deviation from target. -/
@[expose] def devAccum (sStar gain s0 : Rat) :
    Nat → Rat
  | 0 => 0
  | n + 1 => devAccum sStar gain s0 n
      + (lumIter sStar gain s0 n - sStar)

theorem devAccum_zero (sStar gain s0 : Rat) :
    devAccum sStar gain s0 0 = 0 := rfl

theorem devAccum_succ (sStar gain s0 : Rat)
    (n : Nat) :
    devAccum sStar gain s0 (n + 1)
      = devAccum sStar gain s0 n
        + (lumIter sStar gain s0 n - sStar) := rfl

theorem devAccum_closed (sStar gain s0 : Rat)
    (n : Nat) :
    devAccum sStar gain s0 n
      = (s0 - sStar) * geomSum (1 - gain) n := by
  induction n with
  | zero => grind [devAccum, geomSum]
  | succ k ih =>
    rw [devAccum_succ, ih,
      lumIter_deviation sStar gain s0 k,
      geomSum_succ]
    grind

theorem devAccum_gain_zero (sStar s0 : Rat)
    (n : Nat) :
    devAccum sStar 0 s0 n = (n : Rat) * (s0 - sStar) := by
  rw [devAccum_closed, show (1 : Rat) - 0 = 1 by grind,
    geomSum_one]
  grind


theorem margin_iter_exact {k M op H sigma target gain x : Rat}
    (n : Nat) :
    margin (lumIter target gain x n) k M op H sigma
      = margin target k M op H sigma
        - powR (1 - gain) n * (x - target) := by
  unfold margin
  rw [lumIter_closed]
  grind

theorem lumIter_nonneg_of {target gain x : Rat}
    (h0 : 0 < gain) (h1 : gain ≤ 1)
    (hx : 0 ≤ x) (ht : 0 ≤ target) (n : Nat) :
    0 ≤ lumIter target gain x n := by
  rw [lumIter_closed]
  have hpow : 0 ≤ powR (1 - gain) n :=
    powR_nonneg (by grind) n
  have hpow1 : powR (1 - gain) n ≤ 1 :=
    powR_le_one (by grind) (by grind) n
  by_cases h : x ≤ target
  · have h2 := Rat.mul_le_mul_of_nonneg_left hpow1
      (show (0 : Rat) ≤ target - x by grind)
    grind
  · have h2 : 0 ≤ powR (1 - gain) n * (x - target) :=
      Rat.mul_nonneg hpow (by grind)
    grind

theorem powR_mul_lt_of_tendsto {r C eps : Rat}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (heps : 0 < eps) :
    ∃ n : Nat, powR r n * C < eps := by
  obtain ⟨n, hn⟩ := powR_tendsto_zero hr0 hr1
    (show (0 : Rat) < eps / (C + 1) from
      div_pos_of_pos_of_pos heps (by grind))
  refine ⟨n, ?_⟩
  have hp := powR_nonneg hr0 n
  have hmul := Rat.mul_lt_mul_of_pos_right hn
    (show (0 : Rat) < C + 1 by grind)
  have e : eps / (C + 1) * (C + 1) = eps := by
    have hne : C + 1 ≠ 0 := by grind
    exact Rat.div_mul_cancel hne
  have hle : powR r n * C ≤ powR r n * (C + 1) := by
    have h := Rat.mul_le_mul_of_nonneg_left
      (show C ≤ C + 1 by grind) hp
    grind
  grind

/-- For gain in `(0, 1]` and a negative target margin, some iterate has negative margin. -/
theorem margin_crossing_eventual
    {k M op H sigma target gain x : Rat}
    (h0 : 0 < gain) (h1 : gain ≤ 1)
    (hblow : margin target k M op H sigma < 0) :
    ∃ n : Nat,
      margin (lumIter target gain x n) k M op H sigma < 0 := by
  obtain ⟨n, hn⟩ := powR_mul_lt_of_tendsto
    (show (0 : Rat) ≤ 1 - gain by grind)
    (show 1 - gain < 1 by grind)
    (absR_nonneg (x - target))
    (show (0 : Rat) < -margin target k M op H sigma by grind)
  refine ⟨n, ?_⟩
  rw [margin_iter_exact]
  have hp : (0 : Rat) ≤ powR (1 - gain) n :=
    powR_nonneg (by grind) n
  have hle : -(powR (1 - gain) n * absR (x - target))
      ≤ powR (1 - gain) n * (x - target) := by
    have := Rat.mul_le_mul_of_nonneg_left
      (neg_le_absR (x - target)) hp
    grind
  grind

/-- The luminosity and margin have exact closed forms. If the target margin is negative,
some iterate has negative margin for gain in `(0, 1]`. -/
theorem evolution_closed_form
    {k M op H sigma target gain x : Rat}
    (h0 : 0 < gain) (h1 : gain ≤ 1)
    (hx : 0 ≤ x) (ht : 0 ≤ target) :
    (∀ n : Nat, lumIter target gain x n - target
        = powR (1 - gain) n * (x - target)
      ∧ lumIter target gain x n
        = target + powR (1 - gain) n * (x - target)
      ∧ margin (lumIter target gain x n) k M op H sigma
        = margin target k M op H sigma
          - powR (1 - gain) n * (x - target)
      ∧ 0 ≤ lumIter target gain x n)
    ∧ (∀ n : Nat, lumIter target gain target n = target)
    ∧ (margin target k M op H sigma < 0 →
        ∃ n : Nat,
          margin (lumIter target gain x n) k M op H sigma
            < 0) := by
  refine ⟨fun n => ⟨lumIter_deviation target gain x n,
    lumIter_closed target gain x n,
    margin_iter_exact n,
    lumIter_nonneg_of h0 h1 hx ht n⟩,
    fun n => lumIter_target_fixed target gain n,
    fun hc => margin_crossing_eventual h0 h1 hc⟩

/-- The accumulated deviation is the initial deviation times a geometric sum.
For gain zero it grows linearly with the number of steps. -/
theorem deviation_accumulation {target gain x : Rat} :
    devAccum target gain x 0 = 0
    ∧ (∀ n : Nat, devAccum target gain x (n + 1)
        = devAccum target gain x n
          + (lumIter target gain x n - target))
    ∧ (∀ n : Nat, devAccum target gain x n
        = (x - target) * geomSum (1 - gain) n)
    ∧ (∀ n : Nat, devAccum target 0 x n
        = (n : Rat) * (x - target)) := by
  exact ⟨devAccum_zero target gain x,
    fun n => devAccum_succ target gain x n,
    fun n => devAccum_closed target gain x n,
    fun n => devAccum_gain_zero target x n⟩

end

end LeanPool.EddingtonLimitInterface
