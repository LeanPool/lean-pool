/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-!
# Signals and changes of the time coordinate

The time axis and the value type are independent. Signals here are actual functions,
so a sample is a point value. An equivalence class of almost-everywhere equal
functions requires a chosen representative before using this API.
-/

@[expose] public section

namespace SignalProcessingLib

/-- A signal on the time axis `T` with values in `V`. -/
abbrev Signal (T V : Type*) := T → V

/-- A continuous-time signal. The name describes the time axis, not regularity. -/
abbrev CTSignal (V : Type*) := Signal ℝ V

/-- A discrete-time signal, with negative and positive indices. -/
abbrev DTSignal (V : Type*) := Signal ℤ V

variable {T V : Type*}

/-- Positive `d` delays the signal. -/
def shift [Sub T] (d : T) (x : Signal T V) : Signal T V := fun t => x (t - d)

/-- Reflect time about the origin. -/
def reflect [Neg T] (x : Signal T V) : Signal T V := fun t => x (-t)

/-- Read the input at `a * t + b`. For integer time, `a` and `b` must be integers. -/
def affineTime [Mul T] [Add T] (a b : T) (x : Signal T V) : Signal T V :=
  fun t => x (a * t + b)

/-- Uniform samples at integer multiples of the spacing `τ`. -/
noncomputable def sample (τ : ℝ) (x : CTSignal V) : DTSignal V :=
  fun n => x (n * τ)

/-- The signal has some strictly positive period. A constant signal qualifies. -/
def IsPeriodic [Zero T] [LT T] [Add T] (x : Signal T V) : Prop :=
  ∃ p : T, 0 < p ∧ Function.Periodic x p

/-- A particular least positive period, when one exists. -/
def FundamentalPeriod [Zero T] [Preorder T] [Add T] (x : Signal T V) (p : T) : Prop :=
  0 < p ∧ Function.Periodic x p ∧ ∀ q : T, 0 < q → Function.Periodic x q → p ≤ q

section Group
variable [AddCommGroup T] (x : Signal T V)

@[simp] theorem shift_zero : shift 0 x = x := by
  funext t
  simp [shift]

theorem shift_shift (d e : T) : shift d (shift e x) = shift (d + e) x := by
  funext t
  simp only [shift, sub_sub]

@[simp] theorem shift_cancel (d : T) : shift (-d) (shift d x) = x := by
  rw [shift_shift, neg_add_cancel, shift_zero]

@[simp] theorem reflect_reflect : reflect (reflect x) = x := by
  funext t
  simp [reflect]

theorem reflect_shift (d : T) : reflect (shift d x) = shift (-d) (reflect x) := by
  funext t
  simp [shift, reflect, sub_eq_add_neg, add_comm]

theorem periodic_iff_shift_eq (p : T) : Function.Periodic x p ↔ shift p x = x := by
  constructor
  · intro h
    exact funext h.sub_eq
  · intro h t
    have ht := congrFun h (t + p)
    simpa [shift] using ht.symm

theorem periodic_shift (d p : T) (h : Function.Periodic x p) :
    Function.Periodic (shift d x) p := by
  intro t
  change x (t + p - d) = x (t - d)
  rw [add_sub_right_comm, h]

theorem periodic_reflect (p : T) (h : Function.Periodic x p) :
    Function.Periodic (reflect x) p := by
  intro t
  change x (-(t + p)) = x (-t)
  rw [neg_add, ← sub_eq_add_neg, h.sub_eq]

end Group

theorem affineTime_comp [CommRing T] (x : Signal T V) (a b c d : T) :
    affineTime a b (affineTime c d x) = affineTime (c * a) (c * b + d) x := by
  funext t
  simp only [affineTime]
  congr 1
  ring

theorem sample_shift (x : CTSignal V) (τ : ℝ) (k : ℤ) :
    sample τ (shift (k * τ) x) = shift k (sample τ x) := by
  funext n
  simp [sample, shift, sub_mul]

theorem sample_reflect (x : CTSignal V) (τ : ℝ) :
    sample τ (reflect x) = reflect (sample τ x) := by
  funext n
  simp [sample, reflect]

theorem periodic_sample (x : CTSignal V) (τ : ℝ) (N : ℤ)
    (h : Function.Periodic x (N * τ)) : Function.Periodic (sample τ x) N := by
  intro n
  simp only [sample, Int.cast_add, add_mul]
  exact h _

end SignalProcessingLib
