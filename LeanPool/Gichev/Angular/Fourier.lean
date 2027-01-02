/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Angular integrals for a finite sum of real Fourier modes. -/

@[expose] public section
noncomputable section
open Real Finset
namespace ForgetDB.Harmonics.Angular

/-- The mean of a function of the azimuth over one full turn. -/
def average (f : ℝ → ℝ) : ℝ := (∫ t in (0 : ℝ)..2 * π, f t) / (2 * π)

theorem average_const (c : ℝ) : average (fun _ => c) = c := by
  rw [average, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  exact mul_div_cancel_left₀ c (mul_ne_zero (by norm_num) Real.pi_pos.ne')

theorem average_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    average (fun t => f t + g t) = average f + average g := by
  unfold average
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    add_div]

theorem average_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    average (fun t => f t - g t) = average f - average g := by
  unfold average
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    sub_div]

theorem average_mul (c : ℝ) (f : ℝ → ℝ) :
    average (fun t => c * f t) = c * average f := by
  unfold average
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

theorem average_sum {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ}
    (h : ∀ i, Continuous (f i)) :
    average (fun t => ∑ i, f i t) = ∑ i, average (f i) := by
  simp only [average, div_eq_mul_inv]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (h i).intervalIntegrable _ _),
    sum_mul]

theorem full_sin (m : ℕ) : sin ((m : ℝ) * (2 * π)) = 0 := by
  rw [← mul_assoc, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul]
  exact sin_nat_mul_pi _

theorem average_cos (r : ℝ) (hr : sin (r * (2 * π)) = 0) :
    average (fun t => cos (r * t)) = if r = 0 then 1 else 0 := by
  by_cases h : r = 0
  · simp [h, average_const]
  · rw [average, intervalIntegral.integral_comp_mul_left cos h, integral_cos, hr]
    simp [h]

theorem average_sin (r : ℝ) (hr : cos (r * (2 * π)) = 1) :
    average (fun t => sin (r * t)) = 0 := by
  by_cases h : r = 0
  · simp [h, average_const]
  · rw [average, intervalIntegral.integral_comp_mul_left sin h, integral_sin, hr]
    simp

/-- The two real coefficients in cosine, sine order. -/
structure Coeff where
  /-- The coefficient of the cosine term. -/
  a : ℝ
  /-- The coefficient of the sine term. -/
  b : ℝ

/-- The real sinusoid of angular frequency `k` with coefficient pair `A`. -/
def mode (A : Coeff) (k : ℕ) (t : ℝ) : ℝ :=
  A.a * cos ((k : ℝ) * t) + A.b * sin ((k : ℝ) * t)

@[fun_prop]
theorem continuous_mode (A : Coeff) (k : ℕ) : Continuous (mode A k) := by
  unfold mode
  fun_prop

theorem average_mode (A : Coeff) (k : ℕ) (hk : k ≠ 0) : average (mode A k) = 0 := by
  unfold mode
  rw [average_add (by fun_prop) (by fun_prop), average_mul, average_mul,
    average_cos _ (full_sin k), average_sin _ (cos_nat_mul_two_pi k)]
  simp [hk]

/-- At frequency zero the sine term vanishes and the cosine term is constant. -/
def diagonal (A B : Coeff) (k : ℕ) : ℝ :=
  if k = 0 then A.a * B.a else (A.a * B.a + A.b * B.b) / 2

theorem modes_product (A B : Coeff) (k l : ℕ) :
    average (fun t => mode A k t * mode B l t) =
      if k = l then diagonal A B k else 0 := by
  have he : (fun t => 2 * (mode A k t * mode B l t)) =
      (fun t => (A.a * B.a + A.b * B.b) * cos (((k : ℝ) - l) * t) +
        (A.b * B.a - A.a * B.b) * sin (((k : ℝ) - l) * t) +
        (A.a * B.a - A.b * B.b) * cos (((k : ℝ) + l) * t) +
        (A.b * B.a + A.a * B.b) * sin (((k : ℝ) + l) * t)) := by
    funext t
    unfold mode
    rw [sub_mul (k : ℝ), add_mul (k : ℝ), cos_sub, sin_sub, cos_add, sin_add]
    ring
  have hs : sin (((k : ℝ) - l) * (2 * π)) = 0 := by
    rw [sub_mul, sin_sub, full_sin, full_sin]; ring
  have hc : cos (((k : ℝ) - l) * (2 * π)) = 1 := by
    rw [sub_mul, cos_sub, full_sin, cos_nat_mul_two_pi, cos_nat_mul_two_pi]; ring
  have hi := congrArg average he
  rw [average_mul, average_add (by fun_prop) (by fun_prop),
    average_add (by fun_prop) (by fun_prop), average_add (by fun_prop) (by fun_prop),
    average_mul, average_mul, average_mul, average_mul, average_cos _ hs, average_sin _ hc,
    ← Nat.cast_add, average_cos _ (full_sin _), average_sin _ (cos_nat_mul_two_pi _)] at hi
  by_cases h : k = l
  · subst l
    by_cases hz : k = 0 <;> simp [diagonal, hz] at hi ⊢ <;> linarith
  · have hs' : (k : ℝ) + l ≠ 0 := by exact_mod_cast (show k + l ≠ 0 by omega)
    have hd : (k : ℝ) - l ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    simp [h, hs', hd] at hi ⊢
    linarith

variable {n : ℕ}

/-- An angular sum with a common frequency shift. Shift 1 represents the
harmonic and shift 0 its linear factor at the pole. -/
def wave (A : Fin n → Coeff) (s : ℕ) (R : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i, R i * mode (A i) (i.val + s) t

@[fun_prop]
theorem continuous_wave (A : Fin n → Coeff) (s : ℕ) (R : Fin n → ℝ) :
    Continuous (wave A s R) := by
  unfold wave
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_mode _ _))

theorem average_wave (A : Fin n → Coeff) (R : Fin n → ℝ) :
    average (wave A 1 R) = 0 := by
  unfold wave
  rw [average_sum (fun _ => by fun_prop)]
  exact sum_eq_zero fun i _ => by rw [average_mul, average_mode _ _ (by omega), mul_zero]

theorem wave_product (A B : Fin n → Coeff) (s : ℕ) (R S : Fin n → ℝ) :
    average (fun t => wave A s R t * wave B s S t) =
      ∑ i, R i * S i * diagonal (A i) (B i) (i.val + s) := by
  have he : (fun t => wave A s R t * wave B s S t) =
      fun t => ∑ i, ∑ j, R i * S j *
        (mode (A i) (i.val + s) t * mode (B j) (j.val + s) t) := by
    funext t
    unfold wave
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [he, average_sum (fun i => continuous_finsetSum _ (fun _ _ => by fun_prop))]
  refine sum_congr rfl fun i _ => ?_
  rw [average_sum (fun _ => by fun_prop), sum_eq_single i]
  · rw [average_mul, modes_product, ite_eq_left rfl]
  · intro j _ hne
    have hn : i.val + s ≠ j.val + s := fun h => hne (Fin.ext (Nat.add_right_cancel h)).symm
    rw [average_mul, modes_product, ite_eq_right hn, mul_zero]
  · simp

end ForgetDB.Harmonics.Angular
