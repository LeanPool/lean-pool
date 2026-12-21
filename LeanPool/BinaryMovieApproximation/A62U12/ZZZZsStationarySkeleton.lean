/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZrGeneratorUpper
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! Nonnegative stationary transition system on arbitrary signed observation times.
None denotes a stationary ordinary-time initial state, not a fixed origin. -/

@[expose] public section
noncomputable section


namespace A62U12.Path
open MeasureTheory Set Matrix NormedSpace A62U12.Flow A62U12.Palm A62U12.Physical
open scoped ENNReal NNReal Matrix.Norms.Operator
/-- Normalized time-indexed transition kernels consistent under insertion of an observation
time. -/
structure Skeleton (S : Type*) [Fintype S] where
  /-- Next-state distribution for an optional earlier time and known state. -/
  step : Option (ℝ × S) → ℝ → S → ℝ≥0∞
  norm : ∀ p t, (∀ a x,p=some (a,x)→a≤t) → ∑ y, step p t y = 1
  merge : ∀ p t u z,(∀ a x,p=some (a,x)→a≤t) → t≤u →
    ∑ y,step p t y * step (some (t,y)) u z = step p u z

variable {W M L : Type*} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L]
  [DecidableEq L] {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
/-- Use the stationary row without a prior, otherwise propagate the prior state. -/
def physicalStep (p : Option (ℝ × Site A)) (u : ℝ) (z : Site A) : ℝ≥0∞ :=
  match p with
  | none => ENNReal.ofReal (rho A z)
  | some (a,x) => ENNReal.ofReal (forward A (u-a) x z)
theorem forward_glue (a t u : ℝ) : forward A (t-a) * forward A (u-t) = forward A (u-a) := by
  unfold forward
  have h := ((Commute.refl (full A)).smul_left (t-a)).smul_right (u-t)
  rw [← Matrix.exp_add_of_commute _ _ h, ← add_smul]
  congr 2
  ring
theorem physical_step_norm (nm : (∑ x, rho A x) = 1) (p : Option (ℝ × Site A)) (t : ℝ)
    (h : ∀ a x, p = some (a, x) → a ≤ t) : ∑ y, physicalStep A p t y = 1 := by
  cases p with
  | none =>
    have q (x : Site A) : 0 ≤ rho A x := A.pi_nonneg x.1.1 x.1.2 x.2
    change (∑ y, ENNReal.ofReal (rho A y)) = 1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => q y), nm, ENNReal.ofReal_one]
  | some ax =>
    rcases ax with ⟨a, x⟩
    have H := full_stochastic A nm ⟨t - a, sub_nonneg.mpr (h a x rfl)⟩ x
    change A62U12.Mark.Prob (forward A (t - a) x) at H
    change (∑ y, ENNReal.ofReal (forward A (t - a) x y)) = 1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => H.1 y), H.2, ENNReal.ofReal_one]
theorem physical_step_merge (nm : (∑ x, rho A x) = 1) (p : Option (ℝ × Site A)) (t u : ℝ)
    (z : Site A) (h : ∀ a x, p = some (a, x) → a ≤ t) (htu : t ≤ u) :
    ∑ y, physicalStep A p t y * physicalStep A (some (t, y)) u z = physicalStep A p u z := by
  classical
  have pos (x y : Site A) : 0 ≤ forward A (u - t) x y :=
    (full_stochastic A nm ⟨_, sub_nonneg.mpr htu⟩ x).1 y
  cases p with
  | none =>
    have qr (y : Site A) : 0 ≤ rho A y := A.pi_nonneg y.1.1 y.1.2 y.2
    simp only [physicalStep, ← ENNReal.ofReal_mul (qr _),
      ← ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg (qr y) (pos y z))]
    have e := ordinary_stationary A (u - t) (fun y => if y = z then 1 else 0)
    simpa [testM, forward] using congrArg ENNReal.ofReal e
  | some ax =>
    rcases ax with ⟨a, x⟩
    have q (y) : 0 ≤ forward A (t - a) x y :=
      (full_stochastic A nm ⟨_, sub_nonneg.mpr (h a x rfl)⟩ x).1 y
    simp only [physicalStep, ← ENNReal.ofReal_mul (q _),
      ← ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg (q y) (pos y z))]
    exact congrArg ENNReal.ofReal (congrFun (congrFun (forward_glue A a t u) x) z)
/-- Transition skeleton obtained by normalizing and composing the physical propagator. -/
def physicalSkeleton (nm : (∑ x, rho A x) = 1) : Skeleton (Site A) :=
  ⟨physicalStep A,physical_step_norm A nm,physical_step_merge A nm⟩
end A62U12.Path
