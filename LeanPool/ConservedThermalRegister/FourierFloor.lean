/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.StrictRate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # A zero-free, finite-variance integer characteristic gives the precise quadratic floor -/

@[expose] public section

namespace C200.Entropy.Pulse
noncomputable section
open Complex Set

/-- The unitary Fourier series of any actual integer probability law converges absolutely. -/
theorem infiniteMean_has {q : ℤ → ℝ} (hp : ∀ k, 0 ≤ q k) (hn : HasSum q 1) (t : ℝ) :
    HasSum (fun k : ℤ => (q k : ℂ) * circlePhase (t * (k : ℝ))) (infiniteMean q t) :=
  by
  apply Summable.hasSum
  apply Summable.of_norm_bounded hn.summable
  intro k; simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp _)]

/-- Integer Fourier phase may be recentered at its closest integral turn. -/
theorem mean_recenter (q : ℤ → ℝ) (t : ℝ) : infiniteMean q (t - round t) = infiniteMean q t :=
  by
  apply tsum_congr; intro k
  have eq : (t - round t) * (k : ℝ) + ((round t * k : ℤ) : ℝ) = t * (k : ℝ) := by
    push_cast
    ring
  rw [← eq, circle_add, circle_int, mul_one]

/-- Finite second moment gives a quadratic bound on the real characteristic loss. -/
theorem quadratic_char {q : ℤ → ℝ} (hp : ∀ k, 0 ≤ q k) (hn : HasSum q 1) {S : ℝ}
    (hS : HasSum (fun k : ℤ => q k * (k : ℝ) ^ 2) S) (t : ℝ) :
    1 - (2 * Real.pi ^ 2 * S) * torDist t ^ 2 ≤ ‖infiniteMean q t‖ :=
  by
  let x := t - round t
  let K := (2 * Real.pi ^ 2) * x ^ 2
  have s := (infiniteMean_has hp hn x)
  have h := Complex.hasSum_re s
  have hL := hn.sub (hS.mul_right K)
  have pt (k : ℤ) :
    q k - q k * (k : ℝ) ^ 2 * K ≤ ((q k : ℂ) * circlePhase (x * (k : ℝ))).re :=
    by
    have h :=
      mul_le_mul_of_nonneg_left
        (Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * (x * (k : ℝ)))) (hp k)
    rw [Complex.re_ofReal_mul, circlePhase, Complex.exp_ofReal_mul_I_re]
    dsimp [K]
    nlinarith
  have b := hasSum_le pt hL h
  have xr : ‖infiniteMean q x‖ = ‖infiniteMean q t‖ := congrArg norm (mean_recenter q t)
  rw [← xr]
  apply le_trans _ (Complex.re_le_norm _)
  simpa [K, x, torDist, sq_abs, mul_assoc, mul_comm, mul_left_comm] using b

/--
On compact fundamental phases a zero-free, continuous characteristic has a positive minimum.
-/
theorem char_min {q : ℤ → ℝ} (hp : ∀ k, 0 ≤ q k) (hn : HasSum q 1)
    (nz : ∀ t : ℝ, t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) → infiniteMean q t ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, m ≤ ‖infiniteMean q t‖ :=
  by
  have c : Continuous (infiniteMean q) :=
    by
    apply continuous_tsum (u := q) _ hn.summable
    · intro k t; simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp _)]
    · intro k; unfold circlePhase; fun_prop
  have nonempty : (Icc (-(1 / 2 : ℝ)) (1 / 2)).Nonempty := ⟨0, by constructor <;> norm_num⟩
  obtain ⟨u, hu, low⟩ := isCompact_Icc.exists_isMinOn nonempty c.norm.continuousOn
  refine ⟨_, norm_pos_iff.mpr (nz u hu), fun t => ?_⟩
  rw [← mean_recenter q t]
  exact low (abs_le.mp (abs_sub_round t))

/-- The exact exponentially quadratic modulus floor needed by the pulse proof: compact
zero-freeness and the ordinary raw second moment suffice, with a single constant. -/
theorem quadratic_floor {q : ℤ → ℝ} (hp : ∀ k, 0 ≤ q k) (hn : HasSum q 1) {S : ℝ}
    (hS : HasSum (fun k : ℤ => q k * (k : ℝ) ^ 2) S)
    (nz : ∀ t : ℝ, t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) → infiniteMean q t ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t, Real.exp (-c * torDist t ^ 2) ≤ ‖infiniteMean q t‖ :=
  by
  obtain ⟨m, pm, low⟩ := char_min hp hn nz
  have s0 := hS.nonneg (fun k => mul_nonneg (hp k) (sq_nonneg _))
  let K := 2 * Real.pi ^ 2 * S
  have k0 : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K / m, div_nonneg k0 pm.le, ?_⟩
  intro t
  let a := ‖infiniteMean q t‖
  have ma : m ≤ a := low t
  have pa : 0 < a := pm.trans_le ma
  have Kt : 0 ≤ K * torDist t ^ 2 := mul_nonneg k0 (sq_nonneg _)
  have qr : 1 - a ≤ K * torDist t ^ 2 := by
    have := quadratic_char hp hn hS t; dsimp [a, K]
    linarith
  have L := Real.log_le_sub_one_of_pos (inv_pos.mpr pa)
  rw [Real.log_inv] at L
  have l : -Real.log a * a ≤ 1 - a :=
    by
    have v := mul_le_mul_of_nonneg_right L pa.le
    rwa [sub_mul, inv_mul_cancel₀ pa.ne', one_mul] at v
  have J : -Real.log a ≤ K * torDist t ^ 2 / m :=
    by
    apply le_trans ((le_div_iff₀ pa).mpr (l.trans qr))
    exact div_le_div_of_nonneg_left Kt pm ma
  change Real.exp _ ≤ a
  rw [← Real.exp_log pa, Real.exp_le_exp]
  linarith [show K / m * torDist t ^ 2 = K * torDist t ^ 2 / m by ring]
end
end C200.Entropy.Pulse
