/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.TargetMargin
public import LeanPool.FixedTargetFourierLimits.LocalTargetLog
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! General Target Margin for the selected C153 scope. -/

@[expose] public section

open Filter Complex
open scoped Topology

namespace C153.GeneralTargetMargin

/-- The point on the unit circle with argument `θ`. -/
noncomputable def circle (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

@[simp] theorem circle_zero : circle 0 = 1 := by simp [circle]

@[simp] theorem norm_circle (θ : ℝ) : ‖circle θ‖ = 1 := by
  simp [circle, Complex.norm_exp]

/-- The target's principal logarithm composed with the circle parameter is
analytic at zero, using only local analyticity and normalization of the target. -/
theorem analytic_log_circle {T : ℂ → ℂ}
    (hT : AnalyticAt ℂ T 1) (hT1 : T 1 = 1) :
    AnalyticAt ℂ (fun w : ℂ => Complex.log (T (Complex.exp (w * Complex.I)))) 0 := by
  have harg : AnalyticAt ℂ (fun w : ℂ => Complex.exp (w * Complex.I)) 0 :=
    (analyticAt_id.mul analyticAt_const).cexp
  have ht : AnalyticAt ℂ (fun w : ℂ => T (Complex.exp (w * Complex.I))) 0 := by
    apply hT.comp_of_eq harg
    simp
  exact ht.clog (by simp [hT1])

/-- Contractivity on the unit circle makes the real local logarithm stationary
at the normalized point. No derivative or margin hypothesis is supplied. -/
theorem real_log_hasDerivAt_zero {T : ℂ → ℂ}
    (hT : AnalyticAt ℂ T 1) (hT1 : T 1 = 1)
    (hcontract : ∀ z : ℂ, ‖z‖ = 1 → ‖T z‖ ≤ 1) :
    HasDerivAt (fun θ : ℝ => (Complex.log (T (circle θ))).re) 0 0 := by
  have hd := (analytic_log_circle hT hT1).differentiableAt.hasDerivAt.real_of_complex
  have hmax : IsLocalMax (fun θ : ℝ => (Complex.log (T (circle θ))).re) 0 := by
    apply Filter.Eventually.of_forall
    intro θ
    simp only [circle_zero, hT1, Complex.log_one, Complex.zero_re]
    rw [Complex.log_re]
    exact Real.log_nonpos (norm_nonneg _) (hcontract _ (norm_circle θ))
  have hzero := hmax.hasDerivAt_eq_zero hd
  exact hzero ▸ hd

theorem imag_log_continuousAt_zero {T : ℂ → ℂ}
    (hT : AnalyticAt ℂ T 1) (hT1 : T 1 = 1) :
    ContinuousAt (fun θ : ℝ => (Complex.log (T (circle θ))).im) 0 := by
  have h := (analytic_log_circle hT hT1).continuousAt
  have hc : ContinuousAt (fun θ : ℝ => Complex.log (T (circle θ))) 0 := by
    exact h.comp_of_eq Complex.continuous_ofReal.continuousAt (by simp)
  exact Complex.continuous_im.continuousAt.comp hc

/-- The positive argument of the chosen root of unity of order `n + 3`. -/
noncomputable def angle (n : ℕ) : ℝ := 2 * Real.pi / ((n : ℝ) + 3)

/-- One more than the number of states in the cyclic quotient with `q` hidden phases. -/
def coeff (q n : ℕ) : ℝ := (Fintype.card (ZMod (n + 3) × Fin q) + 1 : ℕ)

theorem angle_pos (n : ℕ) : 0 < angle n := by unfold angle; positivity

theorem angle_tendsto : Tendsto angle atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
    tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop
  change Tendsto (fun n : ℕ => (2 * Real.pi) / ((n : ℝ) + 3)) atTop (𝓝 0)
  exact tendsto_const_nhds.div_atTop hd

theorem coeff_angle_bounded (q : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop
      ((‖·‖) ∘ (fun n : ℕ => coeff q n * angle n)) := by
  apply isBoundedUnder_of
  refine ⟨2 * Real.pi * ((q : ℝ) + 1), ?_⟩
  intro n
  have hn : 0 < (n : ℝ) + 3 := by positivity
  have hq : 0 ≤ (q : ℝ) := by positivity
  have hp := Real.pi_pos
  have ha : 0 ≤ angle n := (angle_pos n).le
  have hc : 0 ≤ coeff q n := by unfold coeff; positivity
  have hnorm : ‖coeff q n * angle n‖ = coeff q n * angle n := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc ha)]
  change ‖coeff q n * angle n‖ ≤ _
  rw [hnorm]
  simp only [coeff, Fintype.card_prod, ZMod.card, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one] at *
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  unfold angle
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hn).2
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) + 2 by positivity)
    (show 0 ≤ 2 * Real.pi by positivity)]

/-- DRE1's general target-specific alias-exclusion margin, with the actual
finite cyclic-quotient coefficient and no assumption about a rate cap. -/
theorem eventual_target_margin {T : ℂ → ℂ}
    (hT : AnalyticAt ℂ T 1) (hT1 : T 1 = 1)
    (hcontract : ∀ z : ℂ, ‖z‖ = 1 → ‖T z‖ ≤ 1) (q : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ((Fintype.card (ZMod (n + 3) × Fin q) + 1 : ℕ) : ℝ) *
        (-(Complex.log (T
          (Complex.exp (((2 * Real.pi / ((n : ℝ) + 3) : ℝ) : ℂ) * Complex.I)))).re) +
        |(Complex.log (T
          (Complex.exp (((2 * Real.pi / ((n : ℝ) + 3) : ℝ) : ℂ) * Complex.I)))).im|
        < 2 * Real.pi := by
  simpa only [coeff, angle, circle] using C153TargetMargin.eventual_strict_margin
    (fun θ : ℝ => (Complex.log (T (circle θ))).re)
    (fun θ : ℝ => (Complex.log (T (circle θ))).im) angle (coeff q)
    (by simp [hT1]) (real_log_hasDerivAt_zero hT hT1 hcontract)
    (by simp [hT1]) (imag_log_continuousAt_zero hT hT1)
    angle_tendsto (Filter.Eventually.of_forall fun n => ne_of_gt (angle_pos n))
    (coeff_angle_bounded q)

/-- Large root orders lie in the canonical local analytic log domain. -/
theorem eventually_root_mem_logDomain {T : ℂ → ℂ}
    (hT : AnalyticAt ℂ T 1) (hT1 : T 1 = 1) :
    ∀ᶠ n : ℕ in atTop, circle (angle n) ∈ C153.LocalTargetLog.logDomain T := by
  have hc : ContinuousAt circle 0 := by unfold circle; fun_prop
  have hz : Tendsto (fun n => circle (angle n)) atTop (𝓝 (1 : ℂ)) := by
    simpa only [circle_zero, Function.comp_def] using hc.tendsto.comp angle_tendsto
  exact hz (C153.LocalTargetLog.logDomain_mem_nhds hT hT1)

/-- The principal logarithm is an actual target logarithm at every sufficiently
large root order; no global choice of logarithm is required. -/
theorem eventual_exp_log_target {T : ℂ → ℂ}
    (hT : AnalyticAt ℂ T 1) (hT1 : T 1 = 1) :
    ∀ᶠ n : ℕ in atTop,
      Complex.exp (Complex.log (T
        (Complex.exp (((2 * Real.pi / ((n : ℝ) + 3) : ℝ) : ℂ) * Complex.I)))) =
      T (Complex.exp (((2 * Real.pi / ((n : ℝ) + 3) : ℝ) : ℂ) * Complex.I)) := by
  filter_upwards [eventually_root_mem_logDomain hT hT1] with n hn
  exact C153.LocalTargetLog.exp_log_eq_target hn

/-- An actual probability characteristic function on the integer displacement
space is contractive on the unit circle. The equality hypothesis identifies the
analytic target with that law, without imposing finite support or tail bounds. -/
theorem contractive_of_probability_characteristic {T : ℂ → ℂ} (p : PMF ℤ)
    (hchar : ∀ z : ℂ, ‖z‖ = 1 →
      T z = ∫ x : ℤ, z ^ x ∂p.toMeasure) :
    ∀ z : ℂ, ‖z‖ = 1 → ‖T z‖ ≤ 1 := by
  intro z hz
  rw [hchar z hz]
  have hb : ∀ᵐ x : ℤ ∂p.toMeasure, ‖z ^ x‖ ≤ (1 : ℝ) :=
    Filter.Eventually.of_forall (fun x => by simp [norm_zpow, hz])
  simpa using MeasureTheory.norm_integral_le_of_norm_le_const hb

theorem normalized_of_probability_characteristic {T : ℂ → ℂ} (p : PMF ℤ)
    (hchar : ∀ z : ℂ, ‖z‖ = 1 →
      T z = ∫ x : ℤ, z ^ x ∂p.toMeasure) : T 1 = 1 := by
  simpa using hchar 1 (by simp)

/-- The source-faithful probability-target version: analyticity and equality
with an arbitrary integer probability law on the circle supply the strict margin.
Normalization, local log stationarity, and contractivity are all conclusions. -/
theorem eventual_probability_target_margin {T : ℂ → ℂ} (p : PMF ℤ)
    (hT : AnalyticAt ℂ T 1)
    (hchar : ∀ z : ℂ, ‖z‖ = 1 →
      T z = ∫ x : ℤ, z ^ x ∂p.toMeasure) (q : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ((Fintype.card (ZMod (n + 3) × Fin q) + 1 : ℕ) : ℝ) *
        (-(Complex.log (T
          (Complex.exp (((2 * Real.pi / ((n : ℝ) + 3) : ℝ) : ℂ) * Complex.I)))).re) +
        |(Complex.log (T
          (Complex.exp (((2 * Real.pi / ((n : ℝ) + 3) : ℝ) : ℂ) * Complex.I)))).im|
        < 2 * Real.pi :=
  eventual_target_margin hT (normalized_of_probability_characteristic p hchar)
    (contractive_of_probability_characteristic p hchar) q


end C153.GeneralTargetMargin
