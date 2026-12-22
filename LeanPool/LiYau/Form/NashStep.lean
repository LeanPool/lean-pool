/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.NashData
public import LeanPool.LiYau.Form.NashSplit
public import LeanPool.LiYau.Nash.Parameters

/-! # The weighted Nash contraction from radius r/2 to r -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include m
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (hC : 0 ≤ C) (P : h.HasPoincare d R C)
include hc Dbl hC P
open ShortTimeKernel

variable {n : ℕ} {l ε : ℝ} {φ : X → ℝ} {v : Lp ℝ 2 μ}

/-- A local Nash inequality for the heat of an input with a prescribed integrable mass bound. -/
def HeatNash (h : D.IsDirichlet) (R c C : ℝ) : Prop :=
  ∀ {ε r M : ℝ}, 0 < ε → ε ≤ 1 → 0 < r → r ≤ R → ∀ (n : ℕ) (o : X) (v : Lp ℝ 2 μ),
    Integrable (h.heat (r^2) v) μ → (∫ y, |h.heat (r^2) v y| ∂μ) ≤ M →
    (∫ y in ball o (n*r), (h.heat (r^2) v y)^2 ∂μ) ≤
      2*(C*(ε*r)^2)*(c^3 * D.energy (h.heatLift v (r^2)) (h.heatLift v (r^2))) +
      (2*M*netCost c ε n/(μ (ball o r)).toReal) * (c^3*M)

theorem heat_nash_of_pi : HeatNash h R c C := by
  intro ε r M pε u hr j n o v
  have H := local_nash (M:=M) h d m hc Dbl hC P pε u hr j n o (h.heatLift v (r^2))
  rw [h.j_heatLift _ (pow_pos hr 2)] at H
  exact H

variable (J : HeatNash h R c C)
include J in
omit P in
theorem nash_step_from_heat (pε : 0 < ε) (u : ε ≤ 1) (hl : 1 ≤ l)
    (q : (exp (2 * l * n) * (4 * C * ε ^ 2 * c ^ 3) +
      exp (8 * l ^ 2 - 2 * l * ((n : ℝ) - 1))) * c ≤ 1 / 2)
    (a : LipschitzWith 1 φ) (b : ∀ x, φ x ≤ A) (f : ∀ x, 0 ≤ φ x)
    (hr : 0 < r) (j : r ≤ R)
    (i : ∀ x ∈ ball o (n * r), φ x ≤ n * r)
    (y : ∀ x ∉ ball o (n * r), ((n : ℝ) - 1) * r ≤ φ x)
    (I : Integrable (h.heat (r ^ 2) v) μ) (L : (∫ y, |h.heat (r ^ 2) v y| ∂μ) ≤ M)
    (z : weightedMass h v (r / 2) l φ ≤ nashBase c l ε n * M ^ 2 / (μ (ball o (r / 2))).toReal) :
    weightedMass h v r l φ ≤ nashBase c l ε n * M ^ 2 / (μ (ball o r)).toReal := by
  let G : BallData X := ⟨μ,inferInstance,h.intrinsic_ball_finite d m⟩
  have B := G.volume_double hc Dbl (half_pos hr) (by linarith) o
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at B
  have E := weighted_lower h d m v a b f (zero_le_one.trans hl) (half_pos hr)
  have H := J (M:=M) pε u hr j n o v
  exact nash_unroll hc hC pε q (G.V_pos o hr) (G.V_pos o (half_pos hr)) B
    ((sq_nonneg _).trans E) z ((h.heat_energy_step v hr).trans
      (mul_le_mul_of_nonneg_left E zero_le_two)) (H I L)
    (weighted_split h d m v a b (zero_le_one.trans hl) hr n i y)

theorem nash_step (pε : 0 < ε) (u : ε ≤ 1) (hl : 1 ≤ l)
    (q : (exp (2 * l * n) * (4 * C * ε ^ 2 * c ^ 3) +
      exp (8 * l ^ 2 - 2 * l * ((n : ℝ) - 1))) * c ≤ 1 / 2)
    (a : LipschitzWith 1 φ) (b : ∀ x, φ x ≤ A) (f : ∀ x, 0 ≤ φ x)
    (hr : 0 < r) (j : r ≤ R)
    (i : ∀ x ∈ ball o (n * r), φ x ≤ n * r)
    (y : ∀ x ∉ ball o (n * r), ((n : ℝ) - 1) * r ≤ φ x)
    (I : Integrable (h.heat (r ^ 2) v) μ) (L : (∫ y, |h.heat (r ^ 2) v y| ∂μ) ≤ M)
    (z : weightedMass h v (r / 2) l φ ≤ nashBase c l ε n * M ^ 2 / (μ (ball o (r / 2))).toReal) :
    weightedMass h v r l φ ≤ nashBase c l ε n * M ^ 2 / (μ (ball o r)).toReal :=
  nash_step_from_heat h d m hc Dbl hC (heat_nash_of_pi h d m hc Dbl hC P)
    pε u hl q a b f hr j i y I L z

end Kernel
end
end LiYau.FormData.IsDirichlet
