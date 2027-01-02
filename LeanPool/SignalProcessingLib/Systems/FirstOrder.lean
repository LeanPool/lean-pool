/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Systems.Gain
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# First-order models in continuous and discrete time

The circuit and mechanical equations are modeling assumptions. Algebra reduces
them to one common form. Backward Euler is a separate discrete approximation.
No identity between a sampled exact trajectory and its numerical approximation
is assumed. A bilateral recurrence by itself need not specify a unique system.
-/

@[expose] public section

namespace SignalProcessingLib

open Filter
open scoped Topology

/-- Continuous input `x` and response `y` with loss `a` and drive gain `b`. -/
def FirstOrder (a b : ℝ) (x y : CTSignal ℝ) : Prop :=
  ∀ t, HasDerivAt y (b * x t - a * y t) t

/-- Series resistor and capacitor, with source and capacitor voltages as signals. -/
def RCEquation (R C : ℝ) (source capacitor : CTSignal ℝ) : Prop :=
  ∀ t, ∃ v, HasDerivAt capacitor v t ∧ C * v = (source t - capacitor t) / R

/-- Force balance under linear viscous drag. -/
def DragEquation (mass drag : ℝ) (force velocity : CTSignal ℝ) : Prop :=
  ∀ t, ∃ v, HasDerivAt velocity v t ∧ mass * v = force t - drag * velocity t

theorem rc_iff_firstOrder {R C : ℝ} (hR : 0 < R) (hC : 0 < C) (x y : CTSignal ℝ) :
    RCEquation R C x y ↔ FirstOrder (1 / (R * C)) (1 / (R * C)) x y := by
  constructor
  · intro h t
    obtain ⟨v, hv, he⟩ := h t
    have he' : 1 / (R * C) * x t - 1 / (R * C) * y t = v := by
      field_simp
      rw [eq_div_iff hR.ne'] at he
      linarith
    rw [he']
    exact hv
  · intro h t
    refine ⟨_, h t, ?_⟩
    field_simp

theorem drag_iff_firstOrder {m : ℝ} (hm : 0 < m) (d : ℝ) (x y : CTSignal ℝ) :
    DragEquation m d x y ↔ FirstOrder (d / m) (1 / m) x y := by
  constructor
  · intro h t
    obtain ⟨v, hv, he⟩ := h t
    have he' : 1 / m * x t - d / m * y t = v := by field_simp; linarith
    rw [he']
    exact hv
  · intro h t
    refine ⟨_, h t, ?_⟩
    field_simp

noncomputable section

/-- Response for a constant input `u` and value `s` at time zero. -/
def constantResponse (a b u s : ℝ) : CTSignal ℝ :=
  fun t => b * u / a + (s - b * u / a) * Real.exp (-a * t)

@[simp] theorem constantResponse_zero (a b u s : ℝ) : constantResponse a b u s 0 = s := by
  simp [constantResponse]

theorem constantResponse_solves {a : ℝ} (ha : a ≠ 0) (b u s : ℝ) :
    FirstOrder a b (fun _ => u) (constantResponse a b u s) := by
  intro t
  have hd := (((hasDerivAt_id' t).const_mul (-a)).exp.const_mul (s - b * u / a)).const_add
    (b * u / a)
  have he : b * u - a * constantResponse a b u s t =
      (s - b * u / a) * (Real.exp (-a * t) * (-a * 1)) := by
    rw [constantResponse]
    field_simp
    ring
  rw [he]
  exact hd

theorem constantResponse_limit {a : ℝ} (ha : 0 < a) (b u s : ℝ) :
    Tendsto (constantResponse a b u s) atTop (𝓝 (b * u / a)) := by
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr ha) (tendsto_id (α := ℝ)))
  unfold constantResponse
  simpa [Function.comp_def] using
    (he.const_mul (s - b * u / a)).const_add (b * u / a)

end

/-- A first-order recurrence on a two-sided sequence. -/
def Recurrence {K : Type*} [Mul K] [Add K] (α β : K) (x y : DTSignal K) : Prop :=
  ∀ n, y n = α * y (n - 1) + β * x n

/-- Replace the instantaneous derivative at a grid point by a backward difference. -/
def BackwardEuler (a b τ : ℝ) (x y : DTSignal ℝ) : Prop :=
  ∀ n, (y n - y (n - 1)) / τ = b * x n - a * y n

theorem backwardEuler_iff {a τ : ℝ} (ht : 0 < τ) (hd : 1 + a * τ ≠ 0)
    (b : ℝ) (x y : DTSignal ℝ) :
    BackwardEuler a b τ x y ↔ Recurrence (1 / (1 + a * τ)) (b * τ / (1 + a * τ)) x y := by
  apply forall_congr'
  intro n
  rw [div_eq_iff ht.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
  constructor <;> intro he <;> linarith

variable {K : Type*} [CommRing K] {α β : K} {x y : DTSignal K}

theorem Recurrence.shifted (h : Recurrence α β x y) (d : ℤ) :
    Recurrence α β (shift d x) (shift d y) := by
  intro n
  simpa only [shift, sub_right_comm n 1 d] using h (n - d)

/-- Exact finite-horizon expansion. The initial-state contribution is explicit. -/
theorem Recurrence.unroll (h : Recurrence α β x y) (n : ℤ) (m : ℕ) :
    y n = α ^ m * y (n - m) + ∑ k ∈ Finset.range m, α ^ k * (β * x (n - k)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ, Nat.cast_succ, ← sub_sub, ih, h (n - m)]
    ring

/-- Two trajectories with the same input differ only by propagation of their state. -/
theorem Recurrence.state_difference {z : DTSignal K} (hy : Recurrence α β x y)
    (hz : Recurrence α β x z) (n : ℤ) (m : ℕ) :
    y n - z n = α ^ m * (y (n - m) - z (n - m)) := by
  rw [hy.unroll n m, hz.unroll n m]
  ring

theorem Recurrence.eq_after {z : DTSignal K} (hy : Recurrence α β x y)
    (hz : Recurrence α β x z) {a : ℤ} (ha : y a = z a) {n : ℤ} (hn : a ≤ n) :
    y n = z n := by
  have hd := hy.state_difference hz n (n - a).toNat
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr hn), sub_sub_cancel, ha, sub_self, mul_zero] at hd
  exact sub_eq_zero.mp hd

end SignalProcessingLib
