/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.OrbitalDecayInterface.Basic

/-! # Orbital decay interface: linear quartic decay evolution

The quartic decays by exactly the softened rate each step
and the sharp quartic by exactly the sharp rate; the gap
grows linearly at coefficient times hesitance, accumulated
gap is an exact quadratic, the quartic is positive exactly
before the lifetime step count, and coalescence is crossed
in finite steps.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known orbital
decay relations and the specified dynamics.
No values are assigned and no data is invented.
Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin
is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout;
no root or floating point.
-/

namespace LeanPool.OrbitalDecayInterface

public section


/-- Quartic evolution: subtract the softened decay rate
each step. -/
@[expose] def quarticIter (q0 k H sigma : Rat) : Nat → Rat
  | 0 => q0
  | n + 1 => quarticIter q0 k H sigma n - rate k H sigma

/-- Sharp quartic evolution at zero width. -/
@[expose] def sharpIter (q0 k : Rat) : Nat → Rat
  | 0 => q0
  | n + 1 => sharpIter q0 k n - k

/-- Accumulated gap between softened and sharp quartic. -/
@[expose] def devAccum (q0 k H sigma : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => devAccum q0 k H sigma n
      + (quarticIter q0 k H sigma n - sharpIter q0 k n)

theorem quarticIter_zero {q0 k H sigma : Rat} :
    quarticIter q0 k H sigma 0 = q0 := rfl

theorem quarticIter_succ {q0 k H sigma : Rat} (n : Nat) :
    quarticIter q0 k H sigma (n + 1)
      = quarticIter q0 k H sigma n - rate k H sigma := rfl

theorem sharpIter_zero {q0 k : Rat} : sharpIter q0 k 0 = q0 := rfl

theorem sharpIter_succ {q0 k : Rat} (n : Nat) :
    sharpIter q0 k (n + 1) = sharpIter q0 k n - k := rfl

theorem quarticIter_closed {q0 k H sigma : Rat} (n : Nat) :
    quarticIter q0 k H sigma n
      = q0 - (n : Rat) * rate k H sigma := by
  induction n with
  | zero => grind [quarticIter]
  | succ m ih =>
    rw [quarticIter_succ, ih]
    have hcast : (((m + 1 : Nat)) : Rat) = (m : Rat) + 1 := by simp
    rw [hcast]; grind

theorem sharpIter_closed {q0 k : Rat} (n : Nat) :
    sharpIter q0 k n = q0 - (n : Rat) * k := by
  induction n with
  | zero => grind [sharpIter]
  | succ m ih =>
    rw [sharpIter_succ, ih]
    have hcast : (((m + 1 : Nat)) : Rat) = (m : Rat) + 1 := by simp
    rw [hcast]; grind

theorem quartic_gap {q0 k H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (n : Nat) :
    quarticIter q0 k H sigma n - sharpIter q0 k n
      = (n : Rat) * (k * hesitance H sigma) := by
  rw [quarticIter_closed, sharpIter_closed]
  have h := sharp_sub_rate (k := k) (H := H) (sigma := sigma) hH hs
  unfold sharpRate at h
  grind

theorem quarticIter_step_lt {q0 k H sigma : Rat} (hk : 0 < k)
    (hH : 0 < H) (hs : 0 ≤ sigma) (n : Nat) :
    quarticIter q0 k H sigma (n + 1)
      < quarticIter q0 k H sigma n := by
  rw [quarticIter_succ]
  have := rate_pos hk hH hs; grind

theorem quarticIter_zero_width {q0 k H : Rat} (hH : 0 < H)
    (n : Nat) : quarticIter q0 k H 0 n = sharpIter q0 k n := by
  rw [quarticIter_closed, sharpIter_closed, rate_zero_width hH]
  unfold sharpRate; grind

theorem quarticIter_pos_iff {q0 k H sigma : Rat} (_hq : 0 < q0)
    (hk : 0 < k) (hH : 0 < H) (hs : 0 ≤ sigma) (n : Nat) :
    0 < quarticIter q0 k H sigma n
      ↔ (n : Rat) < lifetime q0 k H sigma := by
  rw [quarticIter_closed, lifetime_eq_quartic_div_rate hk hH hs]
  have hrate := rate_pos hk hH hs
  rw [Rat.lt_div_iff hrate]
  constructor <;> intro h
  · have := Rat.mul_lt_mul_of_pos_right h hrate; grind
  · grind

theorem quarticIter_eq_zero_iff {q0 k H sigma : Rat}
    (_hq : 0 < q0) (hk : 0 < k) (hH : 0 < H) (hs : 0 ≤ sigma)
    (n : Nat) :
    quarticIter q0 k H sigma n = 0
      ↔ (n : Rat) = lifetime q0 k H sigma := by
  rw [quarticIter_closed, lifetime_eq_quartic_div_rate hk hH hs]
  have hrate := rate_pos hk hH hs
  have e : rate k H sigma ≠ 0 := by grind
  constructor <;> intro h <;> grind

theorem quartic_crossing {q0 k H sigma : Rat} (hk : 0 < k)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    ∃ n : Nat, quarticIter q0 k H sigma n ≤ 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (q0 / rate k H sigma)
  refine ⟨n, ?_⟩
  rw [quarticIter_closed]
  have hrate := rate_pos hk hH hs
  rw [Rat.div_lt_iff hrate] at hn
  grind

theorem quartic_eventually_below {q0 k H sigma target : Rat}
    (hk : 0 < k) (hH : 0 < H) (hs : 0 ≤ sigma) :
    ∃ n : Nat, quarticIter q0 k H sigma n < target := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((q0 - target) / rate k H sigma)
  refine ⟨n, ?_⟩
  rw [quarticIter_closed]
  have hrate := rate_pos hk hH hs
  rw [Rat.div_lt_iff hrate] at hn
  grind

theorem devAccum_zero {q0 k H sigma : Rat} :
    devAccum q0 k H sigma 0 = 0 := rfl

theorem devAccum_succ {q0 k H sigma : Rat} (n : Nat) :
    devAccum q0 k H sigma (n + 1)
      = devAccum q0 k H sigma n
        + (quarticIter q0 k H sigma n - sharpIter q0 k n) := rfl

theorem devAccum_closed {q0 k H sigma : Rat} (hH : 0 < H)
    (hs : 0 ≤ sigma) (n : Nat) :
    devAccum q0 k H sigma n
      = (k * hesitance H sigma)
        * ((n : Rat) * ((n : Rat) - 1) / 2) := by
  induction n with
  | zero => grind [devAccum]
  | succ m ih =>
    rw [devAccum_succ, ih, quartic_gap hH hs]
    have hcast : (((m + 1 : Nat)) : Rat) = (m : Rat) + 1 := by simp
    rw [hcast]; grind

/-- Main: evolution closed forms exact, gap linear,
positivity exactly before lifetime, coalescence crossed
in finite steps and eventually below every target. -/
theorem evolution_closed_form {q0 k H sigma target : Rat}
    (hq : 0 < q0) (hk : 0 < k) (hH : 0 < H) (hs : 0 ≤ sigma) :
    (∀ n : Nat, quarticIter q0 k H sigma n
        = q0 - (n : Rat) * rate k H sigma)
    ∧ (∀ n : Nat, sharpIter q0 k n = q0 - (n : Rat) * k)
    ∧ (∀ n : Nat, quarticIter q0 k H sigma n - sharpIter q0 k n
        = (n : Rat) * (k * hesitance H sigma))
    ∧ (∀ n : Nat, 0 < quarticIter q0 k H sigma n
        ↔ (n : Rat) < lifetime q0 k H sigma)
    ∧ (∃ n : Nat, quarticIter q0 k H sigma n ≤ 0)
    ∧ (∃ n : Nat, quarticIter q0 k H sigma n < target) := by
  exact ⟨quarticIter_closed, sharpIter_closed,
    fun n => quartic_gap hH hs n,
    fun n => quarticIter_pos_iff hq hk hH hs n,
    quartic_crossing hk hH hs,
    quartic_eventually_below hk hH hs⟩

/-- Main: accumulated gap exact quadratic; frozen width
zero accumulates nothing. -/
theorem deviation_accumulation {q0 k H sigma : Rat}
    (hk : 0 < k) (hH : 0 < H) (hs : 0 ≤ sigma) :
    devAccum q0 k H sigma 0 = 0
    ∧ (∀ n : Nat, devAccum q0 k H sigma (n + 1)
        = devAccum q0 k H sigma n
          + (quarticIter q0 k H sigma n - sharpIter q0 k n))
    ∧ (∀ n : Nat, devAccum q0 k H sigma n
        = (k * hesitance H sigma)
          * ((n : Rat) * ((n : Rat) - 1) / 2))
    ∧ (∀ n : Nat, devAccum q0 k H 0 n = 0)
    ∧ (∀ n : Nat, 0 ≤ devAccum q0 k H sigma n) := by
  refine ⟨devAccum_zero, devAccum_succ,
    fun n => devAccum_closed hH hs n, fun n => ?_, fun n => ?_⟩
  · rw [devAccum_closed hH (by grind) n, hesitance_zero_width hH]
    grind
  · rw [devAccum_closed hH hs n]
    have h1 : 0 ≤ k * hesitance H sigma :=
      Rat.mul_nonneg (by grind) (hesitance_nonneg hH hs)
    have hcast := nat_cast_nonneg n
    by_cases hn : n = 0
    · rw [hn]; grind
    · have hpos : (0 : Rat) < n := nat_cast_pos (by omega)
      have h2 : (0 : Rat) ≤ (n : Rat) * ((n : Rat) - 1) / 2 := by
        apply div_nonneg_of_nonneg_of_pos _ (by grind)
        by_cases hle : (1 : Rat) ≤ n
        · exact Rat.mul_nonneg hcast (by grind)
        · have : (n : Rat) = 0 := by
            cases n with
            | zero => grind
            | succ m =>
              have hc : (((m + 1 : Nat)) : Rat) = (m : Rat) + 1 := by simp
              have hm := nat_cast_nonneg m
              grind
          grind
      exact Rat.mul_nonneg h1 h2

