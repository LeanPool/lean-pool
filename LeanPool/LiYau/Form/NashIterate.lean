/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.NashStep

/-! # Iteration from ball indicators at arbitrarily small scales -/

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

omit m hc Dbl hC P [MetricSpace X] [CompleteSpace F] [LocallyCompactSpace X]
    [SecondCountableTopology X] [BorelSpace X] [μ.Regular] [SigmaFinite μ]
    [CompleteSpace X] [μ.IsOpenPosMeasure] in
theorem indicator_sq {E : Set X} (i : MeasurableSet E) (k : μ E < ⊤) :
    ‖indicatorConstLp 2 i k.ne (1:ℝ)‖^2 = (μ E).toReal := by
  let v := indicatorConstLp 2 i k.ne (1:ℝ)
  rw [← (sq_L2 v (indicatorConstLp_coeFn (c:=(1:ℝ)))).2]
  rw [show (fun x => (E.indicator (fun _ => (1:ℝ)) x)^2) = E.indicator (fun _ => (1:ℝ)) from
    funext fun x => by by_cases h : x ∈ E <;> simp [h],integral_indicator i]
  simp [Measure.real]

/-- The indicator of an intrinsic ball as a square-integrable input to the heat flow. -/
def ballInput (o : X) (s : ℝ) : Lp ℝ 2 μ :=
  indicatorConstLp 2 measurableSet_ball (h.intrinsic_ball_finite d m o s).ne (1:ℝ)

variable (J : HeatNash h R c C)
include J in
omit P in
theorem nash_iterate_from_heat (pε : 0 < ε) (u : ε ≤ 1) (hl : 1 ≤ l)
    (q : (exp (2 * l * n) * (4 * C * ε ^ 2 * c ^ 3) +
      exp (8 * l ^ 2 - 2 * l * ((n : ℝ) - 1))) * c ≤ 1 / 2)
    (a : LipschitzWith 1 φ) (b : ∀ x, φ x ≤ A) (f : ∀ x, 0 ≤ φ x)
    (e : ∀ x, φ x ≤ dist x o) (k : ℕ)
    (hr : 0 < r) (j : r ≤ R) (hs : s = r / 2 ^ k)
    (z : ∀ x ∈ ball o s, φ x = 0)
    (y : ∀ x, min (dist x o) (n * r) - s ≤ φ x) :
    weightedMass h (ballInput h d m o s) r l φ ≤
      nashBase c l ε n * (μ (ball o s)).toReal^2 / (μ (ball o r)).toReal := by
  induction k generalizing r with
  | zero =>
    simp only [pow_zero,div_one] at hs
    subst s
    have H := h.intrinsic_ball_finite d m o r
    have ev : ⇑(ballInput h d m o r) =ᵐ[μ] (ball o r).indicator (fun _ => (1:ℝ)) :=
      indicatorConstLp_coeFn
    have Z : ∀ᵐ x ∂μ, ballInput h d m o r x ≠ 0 → φ x = 0 := by
      filter_upwards [ev] with x hx hx'
      exact z x (by by_contra v;rw [hx,indicator_of_notMem v] at hx'; exact hx' rfl)
    refine (weighted_initial h d m a b (zero_le_one.trans hl) Z hr).trans ?_
    have V : 0 < (μ (ball o r)).toReal :=
      (show BallData X from ⟨μ,inferInstance,h.intrinsic_ball_finite d m⟩).V_pos o hr
    unfold ballInput
    rw [indicator_sq _ H,le_div_iff₀ V,mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (by unfold netCost; positivity)) (sq_nonneg _)
  | succ k ih =>
    have r' : 0 < r/2 := by positivity
    have l' : r/2 ≤ R := by linarith
    have hs' : s = r/2/2^k := by rw [hs,pow_succ',div_div]
    have s' : s ≤ r := by
      rw [hs]
      exact div_le_self hr.le (one_le_pow₀ (by norm_num))
    have Z := ih r' l' hs' (fun x => le_trans
      (sub_le_sub_right (min_le_min_left _ (mul_le_mul_of_nonneg_left (half_le_self hr.le)
        (Nat.cast_nonneg n))) _) (y x))
    obtain ⟨I,L⟩ := indicator_mass h measurableSet_ball (h.intrinsic_ball_finite d m o s)
      (pow_pos hr 2)
    refine nash_step_from_heat h d m hc Dbl hC J pε u hl q a b f hr j
      (fun x hx => (e x).trans (mem_ball.mp hx).le) ?_ I L Z
    intro x hx
    have g := y x
    rw [min_eq_right (not_lt.mp (mt mem_ball.mpr hx))] at g
    linarith

theorem nash_iterate (pε : 0 < ε) (u : ε ≤ 1) (hl : 1 ≤ l)
    (q : (exp (2 * l * n) * (4 * C * ε ^ 2 * c ^ 3) +
      exp (8 * l ^ 2 - 2 * l * ((n : ℝ) - 1))) * c ≤ 1 / 2)
    (a : LipschitzWith 1 φ) (b : ∀ x, φ x ≤ A) (f : ∀ x, 0 ≤ φ x)
    (e : ∀ x, φ x ≤ dist x o) (k : ℕ)
    (hr : 0 < r) (j : r ≤ R) (hs : s = r / 2 ^ k)
    (z : ∀ x ∈ ball o s, φ x = 0)
    (y : ∀ x, min (dist x o) (n * r) - s ≤ φ x) :
    weightedMass h (ballInput h d m o s) r l φ ≤
      nashBase c l ε n * (μ (ball o s)).toReal^2 / (μ (ball o r)).toReal :=
  nash_iterate_from_heat h d m hc Dbl hC (heat_nash_of_pi h d m hc Dbl hC P) pε
    u hl q a b f e k hr j hs z y

end Kernel
end
end LiYau.FormData.IsDirichlet
