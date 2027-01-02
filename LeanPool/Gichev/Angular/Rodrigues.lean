/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Endpoint
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Positivity

/-!
For each radial degree and order construct the radial polynomial by
Rodrigues' recurrence. The recurrence differentiates the whole weighted
polynomial. It avoids any existential assumptions about the modes.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace ForgetDB.Harmonics.Angular

/-- The polynomial left after differentiating `v^(m+1) * p` and factoring out `v^m`. -/
def step (m : ℕ) (p : ℝ[X]) : ℝ[X] :=
  v * p.derivative - C (2 * ((m : ℝ) + 1)) * (X * p)

/-- The d-th derivative of (1−X²)^(d+m), with (1−X²)^m removed. -/
def raw : ℕ → ℕ → ℝ[X] :=
  Nat.rec (motive := fun _ => ℕ → ℝ[X]) (fun _ => 1)
    (fun _ previous m => step m (previous (m + 1)))

theorem raw_zero (m : ℕ) : raw 0 m = 1 := rfl
theorem raw_succ (d m : ℕ) : raw (d + 1) m = step m (raw d (m + 1)) := rfl

theorem step_weight (m : ℕ) (p : ℝ[X]) :
    (v ^ (m + 1) * p).derivative = v ^ m * step m p := by
  rw [derivative_mul, derivative_pow_succ, derivative_v, step, pow_succ]
  simp only [map_mul, map_ofNat]
  ring

theorem raw_weight (d m : ℕ) :
    v ^ m * raw d m = derivative^[d] (v ^ (d + m)) := by
  induction d generalizing m with
  | zero => simp [raw_zero]
  | succ d ih =>
    rw [raw_succ, ← step_weight, ih, Function.iterate_succ_apply']
    congr 3
    omega

theorem step_coeff (m j : ℕ) (p : ℝ[X]) :
    (step m p).coeff (j + 1) = p.coeff (j + 1 + 1) * ((j : ℝ) + 2) -
      ((j : ℝ) + 2 * ((m : ℝ) + 1)) * p.coeff j := by
  have he : step m p = p.derivative - X * euler p - C (2 * ((m : ℝ) + 1)) * (X * p) := by
    unfold step euler v
    ring
  rw [he, coeff_sub, coeff_sub, coeff_derivative, coeff_X_mul, coeff_euler, coeff_C_mul,
    coeff_X_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem raw_degree (d m : ℕ) :
    Below (d + 1) (raw d m) ∧ (raw d m).coeff d ≠ 0 := by
  induction d generalizing m with
  | zero =>
    refine ⟨?_, by simp [raw_zero]⟩
    intro j hj
    simp [raw_zero, coeff_one, show j ≠ 0 by omega]
  | succ d ih =>
    obtain ⟨hd, hn⟩ := ih (m + 1)
    rw [raw_succ]
    constructor
    · intro j hj
      cases j with
      | zero => omega
      | succ j =>
        rw [step_coeff, hd (j + 1 + 1) (by omega), hd j (by omega)]
        ring
    · rw [step_coeff, hd (d + 1 + 1) (by omega), zero_mul, zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero (by positivity) hn)

theorem raw_lower (d m : ℕ) (r : ℝ[X]) (hr : Below d r) :
    I (v ^ m * raw d m * r) = 0 := by
  induction d generalizing m r with
  | zero =>
    have hz : r = 0 := by ext j; rw [hr _ (Nat.zero_le _), coeff_zero]
    simp [hz, I]
  | succ d ih =>
    have hb : Below d r.derivative := by
      intro j hj
      rw [coeff_derivative, hr _ (by omega), zero_mul]
    have hi := I_boundary (v ^ m * raw d (m + 1) * r)
    have he : v * (v ^ m * raw d (m + 1) * r) = v ^ (m + 1) * raw d (m + 1) * r := by
      rw [pow_succ]; ring
    rw [he, derivative_mul, step_weight, I_add, ih _ _ hb, add_zero] at hi
    rw [raw_succ]
    exact hi

theorem raw_endpoint (d m : ℕ) : (raw d m).eval 1 ≠ 0 := by
  induction d generalizing m with
  | zero => simp [raw_zero]
  | succ d ih =>
    rw [raw_succ, step]
    simp only [v, eval_sub, eval_mul, eval_pow, eval_one, eval_X, one_pow, sub_self, zero_mul,
      eval_C, one_mul, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (by positivity) (ih _))

theorem raw_parity (d m : ℕ) (z : ℝ) :
    (raw d m).eval (-z) = (-1 : ℝ) ^ d * (raw d m).eval z := by
  induction d generalizing m z with
  | zero => simp [raw_zero]
  | succ d ih =>
    let p := raw d (m + 1)
    have he : (fun t => p.eval (-t)) = fun t => (-1 : ℝ) ^ d * p.eval t :=
      funext (ih (m + 1))
    have ha : HasDerivAt (fun t => p.eval (-t)) (p.derivative.eval (-z) * (-1)) z :=
      (p.hasDerivAt (-z)).comp z (hasDerivAt_id' z).neg
    rw [he] at ha
    have hd := ha.unique ((p.hasDerivAt z).const_mul ((-1 : ℝ) ^ d))
    change (step m p).eval (-z) = (-1 : ℝ) ^ (d + 1) * (step m p).eval z
    have hp : p.eval (-z) = _ := congrFun he z
    simp only [step, v, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, hp, pow_succ]
    rw [show p.derivative.eval (-z) = -((-1 : ℝ) ^ d * p.derivative.eval z) by linarith]
    ring

theorem step_linear (m : ℕ) (p : ℝ[X]) (a : ℝ) :
    step m (C a * p) = C a * step m p := by
  unfold step
  rw [derivative_mul, derivative_C]
  ring

theorem derivative_step (m : ℕ) (p : ℝ[X]) :
    (step m p).derivative = step (m + 1) p.derivative - C (2 * ((m : ℝ) + 1)) * p := by
  unfold step
  rw [derivative_sub, derivative_mul, derivative_mul, derivative_mul, derivative_C,
    derivative_X, derivative_v, Nat.cast_add, Nat.cast_one]
  simp only [map_mul, map_add, map_one, map_ofNat]
  ring

/-- The spectral parameter for radial degree `d` and angular order `m`. -/
def eigen (d m : ℕ) : ℝ := (d : ℝ) * ((d : ℝ) + 2 * (m : ℝ) + 1)

/-- The separated spherical harmonic equation after removing the factor
(1−z²) ^ (m / 2). -/
theorem raw_ode (d m : ℕ) :
    step m (raw d m).derivative = C (-eigen d m) * raw d m := by
  induction d generalizing m with
  | zero => simp [raw_zero, step, eigen]
  | succ d ih =>
    have hd : (raw (d + 1) m).derivative = C (-eigen (d + 1) m) * raw d (m + 1) := by
      rw [raw_succ, derivative_step, ih, ← sub_mul, ← map_sub]
      have he : -eigen d (m + 1) - 2 * ((m : ℝ) + 1) = -eigen (d + 1) m := by
        unfold eigen
        push_cast
        ring
      rw [he]
    rw [hd, step_linear, raw_succ]

theorem square_integral_pos (m : ℕ) {p : ℝ[X]} (hp : p ≠ 0) : 0 < radial m p := by
  have hh : (-1 : ℝ) < 1 := by norm_num
  have exists_ne : ∃ z ∈ Set.Ioo (-1 : ℝ) 1, p.eval z ≠ 0 := by
    by_contra! h
    exact hp (p.eq_zero_of_infinite_isRoot ((Set.Ioo_infinite hh).mono (fun z hz => h z hz)))
  apply intervalIntegral.integral_pos hh (v ^ m * p ^ 2).differentiable.continuous.continuousOn
  · intro z hz
    simp only [v, eval_mul, eval_pow, eval_sub, eval_one, eval_X]
    have hn : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    exact mul_nonneg (pow_nonneg hn _) (sq_nonneg _)
  · obtain ⟨z, hz, hn⟩ := exists_ne
    refine ⟨z, ⟨hz.1.le, hz.2.le⟩, ?_⟩
    simp only [v, eval_mul, eval_pow, eval_sub, eval_one, eval_X]
    have hz' : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    exact mul_pos (pow_pos hz' _) (sq_pos_of_ne_zero hn)

/-- The required squared radial norm, 2 for the zonal mode and 4 for positive orders. -/
def target (m : ℕ) : ℝ := if m = 0 then 2 else 4

/-- The positive factor that gives the Rodrigues polynomial its prescribed radial norm. -/
def scale (d m : ℕ) : ℝ := Real.sqrt (target m / radial m (raw d m))

/-- The normalized radial polynomial of degree `d` for angular order `m`. -/
def base (d m : ℕ) : ℝ[X] := C (scale d m) * raw d m

theorem raw_pos (d m : ℕ) : 0 < radial m (raw d m) := by
  apply square_integral_pos
  intro h
  exact raw_endpoint d m (by rw [h, eval_zero])

theorem scale_pos (d m : ℕ) : 0 < scale d m := by
  have h : 0 < target m := by unfold target; split <;> norm_num
  exact Real.sqrt_pos.mpr (div_pos h (raw_pos d m))

theorem base_degree (d m : ℕ) : (base d m).natDegree = d := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro j hj
    rw [base, coeff_C_mul, (raw_degree d m).1 j hj, mul_zero]
  · by_contra! h
    have hc := coeff_eq_zero_of_natDegree_lt h
    rw [base, coeff_C_mul] at hc
    exact mul_ne_zero (scale_pos d m).ne' (raw_degree d m).2 hc

theorem base_orthogonal (d k : ℕ) : Orthogonal d k (base d (k + 1)) := by
  constructor
  · intro j hj
    rw [base, coeff_C_mul, (raw_degree d (k + 1)).1 j hj, mul_zero]
  · intro r hr
    rw [base, mul_left_comm, mul_assoc (C _), I_const, raw_lower d _ _ hr, mul_zero]

theorem base_endpoint (d m : ℕ) : (base d m).eval 1 ≠ 0 := by
  rw [base, eval_mul, eval_C]
  exact mul_ne_zero (scale_pos d m).ne' (raw_endpoint d m)

theorem base_parity (d m : ℕ) (z : ℝ) :
    (base d m).eval (-z) = (-1 : ℝ) ^ d * (base d m).eval z := by
  rw [base, eval_mul, eval_mul, eval_C, eval_C, raw_parity]
  ring

theorem base_ode (d m : ℕ) : step m (base d m).derivative = C (-eigen d m) * base d m := by
  rw [base, derivative_mul, derivative_C, zero_mul, zero_add, step_linear, raw_ode, mul_left_comm]

theorem base_norm (d m : ℕ) : radial m (base d m) = target m := by
  have he : v ^ m * base d m ^ 2 = C (scale d m ^ 2) * (v ^ m * raw d m ^ 2) := by
    rw [base, map_pow]
    ring
  have ht : 0 < target m := by unfold target; split <;> norm_num
  rw [radial, he, I_const, scale, Real.sq_sqrt (div_pos ht (raw_pos d m)).le]
  exact div_mul_cancel₀ _ (raw_pos d m).ne'

end ForgetDB.Harmonics.Angular
