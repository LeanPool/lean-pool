/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Energy

/-!
# Discrete impulse and step

All identities use integer indices. Each infinite expansion is a `HasSum`
statement, so convergence is part of the conclusion.
-/

@[expose] public section

namespace SignalProcessingLib

variable {K : Type*}

/-- A unit sample at the origin. -/
def dtImpulse [Zero K] [One K] : DTSignal K := fun n => if n = 0 then 1 else 0

/-- The discrete step includes zero. -/
def dtStep [Zero K] [One K] : DTSignal K := fun n => if 0 ≤ n then 1 else 0

@[simp] theorem dtImpulse_zero [Zero K] [One K] : (dtImpulse : DTSignal K) 0 = 1 := by
  simp [dtImpulse]

@[simp] theorem dtStep_zero [Zero K] [One K] : (dtStep : DTSignal K) 0 = 1 := by
  simp [dtStep]

/-- The first difference of a step is a single impulse. -/
theorem dtStep_difference [Ring K] (n : ℤ) :
    (dtStep n : K) - dtStep (n - 1) = dtImpulse n := by
  rcases lt_trichotomy n 0 with hn | hn | hn
  · simp [dtStep, dtImpulse, hn.ne, not_le.mpr hn, show ¬ 1 ≤ n by omega]
  · subst n
    simp [dtStep, dtImpulse]
  · simp [dtStep, dtImpulse, hn.ne', hn.le, show 1 ≤ n by omega]

theorem impulse_select [Semiring K] (x : DTSignal K) (n k : ℤ) :
    x k * dtImpulse (n - k) = if k = n then x n else 0 := by
  by_cases h : k = n
  · subst k
    simp
  · simp [dtImpulse, sub_ne_zero.mpr (Ne.symm h), h]

/-- Sifting without imposing any decay condition on the sequence. -/
theorem impulse_expansion [Semiring K] [TopologicalSpace K] (x : DTSignal K) (n : ℤ) :
    HasSum (fun k : ℤ => x k * dtImpulse (n - k)) (x n) := by
  simp only [impulse_select]
  exact hasSum_ite_eq n (x n)

/-- Sum of all nonnegatively delayed impulses, evaluated at an arbitrary integer. -/
theorem dtStep_expansion [Semiring K] [TopologicalSpace K] (n : ℤ) :
    HasSum (fun k : ℤ => if 0 ≤ k then (dtImpulse (n - k) : K) else 0) (dtStep n) := by
  simpa only [dtStep, ite_mul, one_mul, zero_mul] using
    impulse_expansion (dtStep : DTSignal K) n

/-- Finite sifting is valid exactly at sites included in the finite sum. -/
theorem impulse_expansion_finset [Semiring K] (x : DTSignal K) (s : Finset ℤ) (n : ℤ) :
    ∑ k ∈ s, x k * dtImpulse (n - k) = if n ∈ s then x n else 0 := by
  simp [impulse_select]

/-- A translated unit impulse still has energy one. -/
theorem shifted_impulse_energy (d : ℤ) : HasDTEnergy (shift d (dtImpulse : DTSignal ℝ)) 1 := by
  have h (n : ℤ) : ‖shift d (dtImpulse : DTSignal ℝ) n‖ ^ 2 = if n = d then 1 else 0 := by
    by_cases hn : n = d <;> simp [shift, dtImpulse, sub_eq_zero, hn]
  unfold HasDTEnergy
  simp only [h]
  exact hasSum_ite_eq d (1 : ℝ)

theorem shifted_impulse_power (d : ℤ) : HasDTPower (shift d (dtImpulse : DTSignal ℝ)) 0 :=
  (shifted_impulse_energy d).zero_power

end SignalProcessingLib
