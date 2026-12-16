/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The figure-eight choreography of the three-body problem

Definitions for the figure-eight mission: Newton's equations for `n` equal masses in the plane,
choreographies, and the predicate `IsFigureEight`.

Conventions: the plane is `ℂ`, all masses are `1`, and the gravitational constant is `1`.
In an `n`-body choreography, body `k : Fin n` sits at `x (t + k T / n)`, so all bodies run
around the same curve `x`, equally spaced in time. The figure-eight is the case `n = 3`.
The curve is placed with its crossing point at the origin and its two lobes left and right of
the imaginary axis. At `t = 0` body `0` is at the crossing point, which is an Euler
configuration.

The lemmas at the end are proved. They check that the clauses of `IsFigureEight` force the shape
of an eight: the curve crosses itself exactly once per period, at the origin, and the number of
bodies is odd. `circ r ω` (uniform circular motion) is used by the Lagrange-circle sanity check.
-/

@[expose] public section

open ComplexConjugate

namespace Figure8

/-- Newtonian acceleration of body `i` in the planar `n`-body problem, unit masses, `G = 1`. -/
noncomputable def accel {n : ℕ} (q : Fin n → ℂ) (i : Fin n) : ℂ :=
  ∑ j ∈ Finset.univ.erase i, (q j - q i) / ((‖q j - q i‖ ^ 3 : ℝ) : ℂ)

/-- `q t i` is the position of body `i` at time `t`. `IsSolution q` says that `q` is a
collision-free classical (`C²`) solution of Newton's equations for all times. -/
def IsSolution {n : ℕ} (q : ℝ → Fin n → ℂ) : Prop :=
  (∀ t i j, i ≠ j → q t i ≠ q t j) ∧
  (∀ i, ContDiff ℝ 2 fun t => q t i) ∧
  (∀ t i, deriv (deriv fun s => q s i) t = accel (q t) i)

/-- `n` bodies on one curve `x` of period `T`, body `k` running `k/n` of a lap ahead of body `0`.
Shifting time by `T / n` moves every body into the place of the next one. -/
noncomputable def choreography (n : ℕ) (x : ℝ → ℂ) (T : ℝ) : ℝ → Fin n → ℂ :=
  fun t k => x (t + (k.val : ℝ) * T / n)

/-- `x` with period `T` is a figure-eight choreography for `n` equal masses. -/
structure IsFigureEight (n : ℕ) (x : ℝ → ℂ) (T : ℝ) : Prop where
  period_pos : 0 < T
  periodic : Function.Periodic x T
  solution : IsSolution (choreography n x T)
  /-- Time reversal about the crossing time is the point reflection `z ↦ -z`
  (in particular `x 0 = 0`). -/
  odd : ∀ t, x (-t) = -x t
  /-- Half a period later, the body is at the mirror image across the imaginary axis. -/
  half_period : ∀ t, x (t + T / 2) = -conj (x t)
  /-- During `(0, T/2)` the body stays in the right half-plane, ... -/
  right_lobe : ∀ t ∈ Set.Ioo 0 (T / 2), 0 < (x t).re
  /-- ... and traces a simple loop there. -/
  simple_lobe : Set.InjOn x (Set.Ioo 0 (T / 2))

/-- Uniform circular motion of radius `r` and angular speed `ω`, started on the positive real
axis: `circ r ω t = r e^{iωt}`. Used by the Lagrange-circle sanity check. -/
noncomputable def circ (r ω : ℝ) : ℝ → ℂ := fun t => (r : ℂ) * Complex.exp (((ω * t : ℝ) : ℂ) *
    Complex.I)

/-! ### Sanity checks on the statement (proved) -/

namespace IsFigureEight

variable {n : ℕ} {x : ℝ → ℂ} {T : ℝ}

theorem apply_zero (h : IsFigureEight n x T) : x 0 = 0 := by
  have h0 := h.odd 0
  rw [neg_zero] at h0
  have h2 : (2 : ℂ) * x 0 = 0 := by linear_combination h0
  simpa using h2

theorem apply_half (h : IsFigureEight n x T) : x (T / 2) = 0 := by
  have h1 := h.half_period 0
  rw [zero_add, h.apply_zero, map_zero, neg_zero] at h1
  exact h1

/-- During `(T/2, T)` the body is in the left half-plane. -/
theorem left_lobe (h : IsFigureEight n x T) {t : ℝ} (ht : t ∈ Set.Ioo (T / 2) T) :
    (x t).re < 0 := by
  have h1 := h.half_period (t - T / 2)
  rw [sub_add_cancel] at h1
  have h2 := h.right_lobe (t - T / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [h1, Complex.neg_re, Complex.conj_re]
  linarith

theorem injOn_left (h : IsFigureEight n x T) : Set.InjOn x (Set.Ioo (T / 2) T) := by
  intro s hs t ht hst
  have hs' := h.half_period (s - T / 2)
  have ht' := h.half_period (t - T / 2)
  rw [sub_add_cancel] at hs' ht'
  rw [hs', ht', neg_inj] at hst
  have hc := congrArg (starRingEnd ℂ) hst
  simp only [Complex.conj_conj] at hc
  have := h.simple_lobe ⟨by linarith [hs.1], by linarith [hs.2]⟩
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ hc
  linarith

/-- Over one period the curve crosses itself exactly once: at the origin, at times `0`
and `T/2`. -/
theorem self_crossing (h : IsFigureEight n x T) {s t : ℝ} (hs : s ∈ Set.Ico 0 T)
    (ht : t ∈ Set.Ico 0 T) (hst : x s = x t) :
    s = t ∨ (s = 0 ∧ t = T / 2) ∨ (s = T / 2 ∧ t = 0) := by
  have cases : ∀ u ∈ Set.Ico 0 T,
      u = 0 ∨ u ∈ Set.Ioo 0 (T / 2) ∨ u = T / 2 ∨ u ∈ Set.Ioo (T / 2) T := by
    intro u hu
    rcases lt_trichotomy u (T / 2) with h1 | h1 | h1
    · rcases eq_or_lt_of_le hu.1 with h2 | h2
      · exact Or.inl h2.symm
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, hu.2⟩))
  have hre := congrArg Complex.re hst
  rcases cases s hs with rfl | hs' | rfl | hs' <;>
    rcases cases t ht with rfl | ht' | rfl | ht' <;>
    (try simp only [h.apply_zero, h.apply_half, Complex.zero_re] at hre)
  -- the four consistent cases
  all_goals try first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | exact Or.inl (h.simple_lobe hs' ht' hst)
    | exact Or.inl (h.injOn_left hs' ht' hst)
  -- every other case puts the two points on different sides of the imaginary axis
  all_goals exfalso
  all_goals try first | have a := h.right_lobe _ hs' | have a := h.left_lobe hs'
  all_goals try first | have b := h.right_lobe _ ht' | have b := h.left_lobe ht'
  all_goals linarith

/-- An even number of bodies cannot form a figure-eight choreography: at `t = 0`, bodies `0`
and `n / 2` would both sit at the crossing point `x 0 = x (T / 2) = 0`. -/
theorem odd_bodies (h : IsFigureEight n x T) (hn : 0 < n) : Odd n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
  · exfalso
    have hne : (⟨0, by omega⟩ : Fin (m + m)) ≠ ⟨m, by omega⟩ := by
      intro heq
      have := congrArg Fin.val heq
      simp only at this
      omega
    apply h.solution.1 0 _ _ hne
    have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [choreography, Nat.cast_zero, zero_mul, zero_div, zero_add]
    rw [h.apply_zero]
    convert h.apply_half.symm using 2
    push_cast
    field_simp
    ring
  · exact hodd

end IsFigureEight

end Figure8
