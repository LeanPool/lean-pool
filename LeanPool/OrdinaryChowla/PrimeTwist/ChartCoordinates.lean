/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.Correction
public import LeanPool.OrdinaryChowla.PrimeTwist.ExpGraph

/-!
# Polynomial coordinates and the logarithmic chart

At positive indices only, bound the coefficients after rescaling by
the local center. The change of coordinates turns the edge dilation
into a translation by the exact logarithmic displacement.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α]
  {B : Bracket α} {W : α → ℝ} {Y h x : ℝ} {N A : ℕ}

/-- A coordinate polynomial expressed through degree N. -/
def coeffEval (N : ℕ) (a : ℕ → ℝ) (t : ℝ) := ∑ i ∈ range (N + 1), a i * t ^ i

/-- Coordinatewise evaluation of the vector polynomial at `t`. -/
def vectorEval (N : ℕ) (a : ℕ → α → ℝ) (t : ℝ) :=
  fun j => coeffEval N (fun i => a i j) t

/-- Physical point corresponding to the logarithmic chart parameter `u`. -/
def chartPoint (h x Y u : ℝ) : ℝ := h * x * Real.exp (u / Y)

/-- Corrected central value evaluated at the physical point in the chart. -/
def chartValue (B : Bracket α) (W : α → ℝ) (N : ℕ)
    (v : ℕ → α → ℝ) (z : ℕ → ℝ) (h x Y u : ℝ) : ℝ :=
  corrected B W u (vectorEval N v (chartPoint h x Y u)) (coeffEval N z (chartPoint h x Y u))

theorem Bracket.eval_vector (B : Bracket α) (W : α → ℝ) (N : ℕ) (v : ℕ → α → ℝ) (t : ℝ) :
    B.apply W (vectorEval N v t) = ∑ i ∈ range (N + 1), B.apply W (v i) * t ^ i := by
  simp only [apply, vectorEval, coeffEval]
  conv_lhs =>
    arg 2
    ext j
    rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

/-- A coefficient restriction only at positive indices. -/
def ChartHeight (B : Bracket α) (W : α → ℝ) (N A : ℕ) (h x Y : ℝ)
    (v : ℕ → α → ℝ) (z : ℕ → ℝ) : Prop :=
  ∀ i ∈ range (N + 1), i ≠ 0 →
    |z i * (h * x) ^ i| ≤ Y ^ A ∧ |B.apply W (v i) * (h * x) ^ i| ≤ Y ^ A

theorem ChartHeight.chart {v : ℕ → α → ℝ} {z : ℕ → ℝ}
    (hh : ChartHeight B W N A h x Y v z) :
    ExpChart N A Y (chartValue B W N v z h x Y) := by
  refine ⟨fun i => z i * (h * x) ^ i, fun i => B.apply W (v i) * (h * x) ^ i, hh, ?_⟩
  intro u
  rw [chartValue, corrected, B.eval_vector, coeffEval, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [chartPoint, mul_pow, ← Real.exp_natCast_mul, show (i : ℝ) / Y * u = i * (u / Y) by ring]
  ring

theorem chartPoint_shift (h : ℝ) {p q : ℕ} {x y u : ℝ}
    (hY : 0 < Y) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) :
    chartPoint h y Y (u - Y * Real.log ((q * y) / (p * x))) =
      p * (chartPoint h x Y u / q) := by
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [chartPoint, chartPoint, sub_div, mul_div_cancel_left₀ _ hY.ne', Real.exp_sub,
    Real.exp_log (by positivity)]
  field_simp

theorem chartPoint_right (h x Y u : ℝ) {q : ℕ} (hq : 0 < q) :
    (q : ℝ) * (chartPoint h x Y u / q) = chartPoint h x Y u :=
  mul_div_cancel₀ _ (by positivity)

end Chowla.PrimeTwist.Spectrum
