/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
Noncommutative quadratic Euler convergence in a real unital Banach algebra.
The estimates below use the norm of the unit only once, and do not require
`NormOneClass`, commutation of the two coefficients, or an assumed stability bound.
-/

@[expose] public section

open Filter Topology

namespace QuadraticEulerLimit

variable {A : Type*} [NormedRing A]

lemma norm_mul_le_near_one (u v : A) :
    ‖u * v‖ ≤ ‖u‖ * (1 + ‖v - 1‖) := by
  have heq : u * v = u + u * (v - 1) := by noncomm_ring
  rw [heq]
  calc
    ‖u + u * (v - 1)‖ ≤ ‖u‖ + ‖u * (v - 1)‖ := norm_add_le _ _
    _ ≤ ‖u‖ + ‖u‖ * ‖v - 1‖ := add_le_add_right (norm_mul_le _ _) _
    _ = ‖u‖ * (1 + ‖v - 1‖) := by ring

lemma norm_pow_le_near_one (a : A) (M : ℝ) (hM : 1 ≤ M)
    (ha : ‖a - 1‖ ≤ M - 1) (n : ℕ) :
    ‖a ^ n‖ ≤ ‖(1 : A)‖ * M ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc
      ‖a ^ n * a‖ ≤ ‖a ^ n‖ * (1 + ‖a - 1‖) := norm_mul_le_near_one _ _
      _ ≤ ‖a ^ n‖ * M := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ ≤ (‖(1 : A)‖ * M ^ n) * M := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = ‖(1 : A)‖ * M ^ (n + 1) := by rw [pow_succ]; ring

/-- A power difference bound valid even when `a` and `b` do not commute. -/
lemma norm_pow_sub_pow_le (a b : A) (M : ℝ) (hM : 1 ≤ M)
    (ha : ‖a - 1‖ ≤ M - 1) (hb : ‖b - 1‖ ≤ M - 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ ‖(1 : A)‖ * (n : ℝ) * ‖a - b‖ * M ^ n := by
  have hM0 : 0 ≤ M := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : a ^ (n + 1) - b ^ (n + 1) =
        a ^ n * (a - b) + (a ^ n - b ^ n) * b := by
      simp only [pow_succ]; noncomm_ring
    rw [heq]
    calc
      ‖a ^ n * (a - b) + (a ^ n - b ^ n) * b‖ ≤
          ‖a ^ n * (a - b)‖ + ‖(a ^ n - b ^ n) * b‖ := norm_add_le _ _
      _ ≤ ‖a ^ n‖ * ‖a - b‖ + ‖a ^ n - b ^ n‖ * (1 + ‖b - 1‖) :=
        add_le_add (norm_mul_le _ _) (norm_mul_le_near_one _ _)
      _ ≤ ‖(1 : A)‖ * M ^ n * ‖a - b‖ +
          (‖(1 : A)‖ * (n : ℝ) * ‖a - b‖ * M ^ n) * M := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (norm_pow_le_near_one a M hM ha n)
            (norm_nonneg _)
        · exact mul_le_mul ih (by linarith) (by positivity) (by positivity)
      _ ≤ (‖(1 : A)‖ * M ^ n * ‖a - b‖) * M +
          (‖(1 : A)‖ * (n : ℝ) * ‖a - b‖ * M ^ n) * M := by
        apply add_le_add_left
        exact le_mul_of_one_le_right (by positivity) hM
      _ = ‖(1 : A)‖ * ((n + 1 : ℕ) : ℝ) * ‖a - b‖ * M ^ (n + 1) := by
        rw [Nat.cast_add, Nat.cast_one, pow_succ]; ring

variable [NormedAlgebra ℝ A]

/-- The Euler step with a quadratic correction. -/
noncomputable def quadraticStep (X Y : A) (s : ℝ) : A := 1 + s • X + s ^ 2 • Y

lemma quadraticStep_zero (X Y : A) : quadraticStep X Y 0 = 1 := by
  simp [quadraticStep]

lemma hasDerivAt_quadraticStep_zero (X Y : A) :
    HasDerivAt (quadraticStep X Y) X 0 := by
  have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add (1 : A)
  have h2 := ((hasDerivAt_id (0 : ℝ)).pow 2).smul_const Y
  unfold quadraticStep
  simpa [Pi.add_def] using h1.add h2

variable [CompleteSpace A]

lemma hasDerivAt_exp_smul_zero (X : A) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X)) X 0 := by
  have he : HasFDerivAt NormedSpace.exp (1 : A →L[ℝ] A) ((0 : ℝ) • X) := by
    simpa using (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A))
  simpa [Function.comp_def] using he.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const X)

lemma tendsto_inv_nat_nhdsNE :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_inv_atTop_nhds_zero_nat, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero]
  exact_mod_cast (show n ≠ 0 by omega)

omit [CompleteSpace A] in
/-- Differentiability supplies the scaled increments; no rate assumption is introduced. -/
lemma tendsto_scaled_increment {f : ℝ → A} {X : A}
    (hf : HasDerivAt f X 0) :
    Tendsto (fun n : ℕ => (n : ℝ) • (f (n : ℝ)⁻¹ - f 0)) atTop (𝓝 X) := by
  simpa only [Function.comp_def, zero_add, inv_inv] using
    hf.tendsto_slope_zero.comp tendsto_inv_nat_nhdsNE

lemma tendsto_scaled_local_error (X Y : A) :
    Tendsto (fun n : ℕ => (n : ℝ) •
      (quadraticStep X Y (n : ℝ)⁻¹ - NormedSpace.exp ((n : ℝ)⁻¹ • X)))
      atTop (𝓝 (0 : A)) := by
  have hd := (hasDerivAt_quadraticStep_zero X Y).sub (hasDerivAt_exp_smul_zero X)
  simpa [quadraticStep_zero, NormedSpace.exp_zero] using tendsto_scaled_increment hd


omit [CompleteSpace A] in
lemma eventually_norm_increment_le {f : ℝ → A} {X : A}
    (hf : HasDerivAt f X 0) (hzero : f 0 = 1) :
    ∀ᶠ n : ℕ in atTop, ‖f (n : ℝ)⁻¹ - 1‖ ≤ (‖X‖ + 1) / (n : ℝ) := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * ‖f (n : ℝ)⁻¹ - 1‖)
      atTop (𝓝 ‖X‖) := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg, hzero] using
      (tendsto_scaled_increment hf).norm
  filter_upwards [hlim.eventually_lt_const (by linarith : ‖X‖ < ‖X‖ + 1),
      eventually_ge_atTop 1] with n hn hnpos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (le_div_iff₀ hn0).mpr
  nlinarith

lemma one_add_div_pow_le_exp (C : ℝ) (hC : 0 ≤ C) (n : ℕ) (hn : n ≠ 0) :
    (1 + C / (n : ℝ)) ^ n ≤ Real.exp C := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  calc
    (1 + C / (n : ℝ)) ^ n ≤ Real.exp (C / (n : ℝ)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (C / (n : ℝ))]) n
    _ = Real.exp C := by
      rw [← Real.exp_natCast_mul]
      congr 1
      field_simp

lemma exp_inv_nat_pow (X : A) (n : ℕ) (hn : n ≠ 0) :
    NormedSpace.exp ((n : ℝ)⁻¹ • X) ^ n = NormedSpace.exp X := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast hn), one_smul]

/-- Genuine Banach algebra norm convergence. The two coefficients may fail to commute. -/
theorem tendsto_quadraticStep_pow (X Y : A) :
    Tendsto (fun n : ℕ => quadraticStep X Y (n : ℝ)⁻¹ ^ n)
      atTop (𝓝 (NormedSpace.exp X)) := by
  let C : ℝ := ‖X‖ + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ha := eventually_norm_increment_le (hasDerivAt_quadraticStep_zero X Y)
      (quadraticStep_zero X Y)
  have hb := eventually_norm_increment_le (hasDerivAt_exp_smul_zero X)
      (by simp : NormedSpace.exp ((0 : ℝ) • X) = 1)
  have herr : Tendsto (fun n : ℕ => (n : ℝ) *
      ‖quadraticStep X Y (n : ℝ)⁻¹ - NormedSpace.exp ((n : ℝ)⁻¹ • X)‖)
      atTop (𝓝 0) := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg] using
      (tendsto_scaled_local_error X Y).norm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _))
      (g := fun n : ℕ => ‖(1 : A)‖ * ((n : ℝ) *
        ‖quadraticStep X Y (n : ℝ)⁻¹ - NormedSpace.exp ((n : ℝ)⁻¹ • X)‖) * Real.exp C)
  · filter_upwards [ha, hb, eventually_ge_atTop 1] with n hna hnb hn
    have hnne : n ≠ 0 := by omega
    have hM : 1 ≤ 1 + C / (n : ℝ) := by
      have : 0 ≤ C / (n : ℝ) := by positivity
      linarith
    rw [← exp_inv_nat_pow X n hnne]
    calc
      ‖quadraticStep X Y (n : ℝ)⁻¹ ^ n - NormedSpace.exp ((n : ℝ)⁻¹ • X) ^ n‖ ≤
          ‖(1 : A)‖ * (n : ℝ) *
          ‖quadraticStep X Y (n : ℝ)⁻¹ - NormedSpace.exp ((n : ℝ)⁻¹ • X)‖ *
          (1 + C / (n : ℝ)) ^ n :=
        norm_pow_sub_pow_le _ _ _ hM (by simpa [C] using hna) (by simpa [C] using hnb) n
      _ ≤ ‖(1 : A)‖ * (n : ℝ) *
          ‖quadraticStep X Y (n : ℝ)⁻¹ - NormedSpace.exp ((n : ℝ)⁻¹ • X)‖ * Real.exp C :=
        mul_le_mul_of_nonneg_left (one_add_div_pow_le_exp C hC n hnne) (by positivity)
      _ = _ := by ring
  · simpa using (herr.const_mul ‖(1 : A)‖).mul_const (Real.exp C)

/-- The form used by a quadratic completely-positive Euler step.
No sign restriction on time and no commutation hypothesis is needed. -/
theorem tendsto_quadratic_euler (G R : A) (t : ℝ) :
    Tendsto (fun n : ℕ => (1 + (t / (n : ℝ)) • G + (t / (n : ℝ)) ^ 2 • R) ^ n)
      atTop (𝓝 (NormedSpace.exp (t • G))) := by
  convert tendsto_quadraticStep_pow (t • G) ((t ^ 2) • R) using 1
  funext n
  congr 1
  simp only [quadraticStep, smul_smul, div_eq_mul_inv]
  congr 2
  · congr 1
    ring
  · ring


end QuadraticEulerLimit
