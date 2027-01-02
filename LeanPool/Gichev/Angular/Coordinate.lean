/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Polar

/-! Linearity and the single-frequency coordinates used in the Cartesian reduction. -/

@[expose] public section
noncomputable section
open Real Polynomial Finset
namespace ForgetDB.Harmonics.Angular

theorem residual_add (d m : ℕ) (p r : ℝ[X]) :
    residual d m (p + r) = residual d m p + residual d m r := by
  unfold residual step
  rw [derivative_add, derivative_add]
  ring

@[simp]
theorem residual_zero (d m : ℕ) : residual d m 0 = 0 := by simp [residual, step]

namespace Polar
variable {n : ℕ}

/-- Add the radial polynomials of two polar expansions frequency by frequency. -/
def add (P Q : Polar n) : Polar n :=
  ⟨P.zonal + Q.zonal, fun i => P.co i + Q.co i, fun i => P.si i + Q.si i⟩

/-- Scale every radial polynomial of a polar expansion by the same real number. -/
def mul (c : ℝ) (P : Polar n) : Polar n :=
  ⟨C c * P.zonal, fun i => C c * P.co i, fun i => C c * P.si i⟩

theorem value_add (P Q : Polar n) (h t : ℝ) :
    (add P Q).value h t = P.value h t + Q.value h t := by
  simp only [value, add, eval_add, wave, mode, coeff]
  rw [add_add_add_comm (P.zonal.eval h) _ (Q.zonal.eval h)]
  congr 1
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem value_mul (c : ℝ) (P : Polar n) (h t : ℝ) :
    (mul c P).value h t = c * P.value h t := by
  simp only [value, mul, eval_mul, eval_C, wave, mode, coeff]
  rw [mul_add c (P.zonal.eval h), mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem lap_add (P Q : Polar n) : (add P Q).lap = add P.lap Q.lap := by
  simp only [lap, add, residual_add]

theorem lap_mul (c : ℝ) (P : Polar n) : (mul c P).lap = mul c P.lap := by
  simp only [lap, mul, residual_linear]

/-- The azimuth-independent expansion with height polynomial `p`. -/
def zeroMode (n : ℕ) (p : ℝ[X]) : Polar n := ⟨p, fun _ => 0, fun _ => 0⟩

theorem value_zeroMode (n : ℕ) (p : ℝ[X]) (h t : ℝ) :
    (zeroMode n p).value h t = p.eval h := by
  simp [zeroMode, value, wave, coeff, mode]

theorem lap_zeroMode (n : ℕ) (p : ℝ[X]) :
    (zeroMode n p).lap = zeroMode n (residual n 0 p) := by
  simp [zeroMode, lap]

/-- A single mode of frequency `i + 1` with radial polynomial `p` and coefficient pair `a`. -/
def single (i : Fin n) (p : ℝ[X]) (a : Coeff) : Polar n :=
  ⟨0, fun j => if j = i then C a.a * p else 0, fun j => if j = i then C a.b * p else 0⟩

theorem value_single (i : Fin n) (p : ℝ[X]) (a : Coeff) (h t : ℝ) :
    (single i p a).value h t = p.eval h * (radius h ^ (i.val + 1) * mode a (i.val + 1) t) := by
  unfold value wave
  rw [sum_eq_single i]
  · simp [single, coeff, amp, mode]
    ring
  · intro j _ hj
    simp [single, coeff, mode, hj]
  · simp

theorem lap_single (i : Fin n) (p : ℝ[X]) (a : Coeff) :
    (single i p a).lap = single i (residual (n - (i.val + 1)) (i.val + 1) p) a := by
  simp only [single, lap, residual_zero]
  congr 1 <;> funext j <;> by_cases hj : j = i <;> simp [hj, residual_linear]

end Polar
end ForgetDB.Harmonics.Angular
