/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
public import LeanPool.KPZDirectedLandscape.Identification.RBM.Formula.HeatPoly
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Hermite forms of the heat-kernel derivatives and of `e^{−t∂²/2}` on monomials

Two identities of NQR §2 used to pass from the biorthogonal kernel (Thm 5.1) to the hitting
kernel (Thm 2.1) (steps (iii)–(iv) of the PK4 memo §3.3):

* NQR (2.5): `∂_x^n p_t(x − η) = ψ_n(t, η − x)` (`iteratedDeriv_rbmHeat_sub_eq_rbmHermitePsi`);
* `e^{−t∂²/2}` applied to `y ↦ (b − y)^m / m!` is `bar(ψ)_m(t, b − ·)` (`eval_rbmHeatPoly_neg_pow`),
  so `e^{−t∂²/2} bar(∂)^{(−m−1)}(b, ·) = bar(ψ)_m(t, b − ·)` (NQR (2.4)).

Both are proved by induction from `He_{k+1}(z) = z He_k(z) − He_k'(z)` (Mathlib's
`Polynomial.hermite_succ`, probabilists' Hermite polynomials).
-/

public section

open Polynomial Real
open scoped BigOperators

namespace KPZIdentification.RBM.TasepLimit

open KPZIdentification.RBM.Formula

/-- The real probabilists' Hermite polynomial. -/
noncomputable def rbmHermiteReal (k : ℕ) : ℝ[X] := (hermite k).map (algebraMap ℤ ℝ)

theorem aeval_hermite_eq (k : ℕ) (z : ℝ) : aeval z (hermite k) = (rbmHermiteReal k).eval z := by
  rw [aeval_def, eval₂_eq_eval_map]
  rfl

theorem rbmHermiteReal_succ (k : ℕ) :
    rbmHermiteReal (k + 1) = X * rbmHermiteReal k - derivative (rbmHermiteReal k) := by
  simp only [rbmHermiteReal, hermite_succ, Polynomial.map_sub, Polynomial.map_mul, map_X,
    derivative_map]

theorem eval_rbmHermiteReal_succ (k : ℕ) (z : ℝ) :
    (rbmHermiteReal (k + 1)).eval z =
      z * (rbmHermiteReal k).eval z - (derivative (rbmHermiteReal k)).eval z := by
  rw [rbmHermiteReal_succ, eval_sub, eval_mul, eval_X]

theorem rbmHeat_neg (t x : ℝ) : rbmHeat t (-x) = rbmHeat t x := by
  simp only [rbmHeat, neg_sq]

/-- The polynomial factor of `∂^k p_t(· − a)` is `t^{−k/2} He_k((a − x)/√t)`. -/
theorem eval_rbmHeatDerivPoly {t : ℝ} (ht : 0 < t) (a : ℝ) (k : ℕ) (x : ℝ) :
    (rbmHeatDerivPoly t a k).eval x =
      (Real.sqrt t)⁻¹ ^ k * (rbmHermiteReal k).eval ((a - x) * (Real.sqrt t)⁻¹) := by
  set s := (Real.sqrt t)⁻¹
  have hs2 : s * s = 1 / t := by
    simp only [s, ← mul_inv, Real.mul_self_sqrt ht.le, one_div]
  induction k generalizing x with
  | zero => simp [rbmHeatDerivPoly, rbmHermiteReal]
  | succ k ih =>
    have hfun : (fun y => (rbmHeatDerivPoly t a k).eval y) =
        fun y => s ^ k * (rbmHermiteReal k).eval ((a - y) * s) := funext ih
    have hder : HasDerivAt (fun y => s ^ k * (rbmHermiteReal k).eval ((a - y) * s))
        (s ^ k * ((derivative (rbmHermiteReal k)).eval ((a - x) * s) * (-s))) x := by
      have hin : HasDerivAt (fun y => (a - y) * s) (-s) x := by
        simpa using ((hasDerivAt_id x).const_sub a).mul_const s
      exact (((rbmHermiteReal k).hasDerivAt ((a - x) * s)).comp x hin).const_mul _
    have hd : (derivative (rbmHeatDerivPoly t a k)).eval x =
        s ^ k * ((derivative (rbmHermiteReal k)).eval ((a - x) * s) * (-s)) := by
      rw [← Polynomial.deriv, hfun]
      exact hder.deriv
    simp only [rbmHeatDerivPoly, eval_sub, eval_mul, eval_C, eval_X, hd, ih,
      eval_rbmHermiteReal_succ]
    rw [show (1 / t) = s * s from hs2.symm]
    ring

/-- NQR (2.5): `∂_x^n p_t(x − η) = ψ_n(t, η − x)`. -/
theorem iteratedDeriv_rbmHeat_sub_eq_rbmHermitePsi {t : ℝ} (ht : 0 < t) (η : ℝ) (n : ℕ)
    (x : ℝ) :
    iteratedDeriv n (fun y => rbmHeat t (y - η)) x = rbmHermitePsi t n (η - x) := by
  rw [iteratedDeriv_rbmHeat_sub ht]
  dsimp only
  rw [eval_rbmHeatDerivPoly ht, rbmHermitePsi, aeval_hermite_eq,
    show x - η = -(η - x) by ring, rbmHeat_neg, div_eq_mul_inv]
  ring

/-- `e^{−t∂²/2}(b − ·)^m = t^{m/2} He_m((b − ·)/√t)`. -/
theorem eval_rbmHeatPoly_neg_pow {t : ℝ} (ht : 0 < t) (b : ℝ) (m : ℕ) (y : ℝ) :
    (rbmHeatPoly (-t) ((C b - X) ^ m)).eval y =
      Real.sqrt t ^ m * (rbmHermiteReal m).eval ((b - y) * (Real.sqrt t)⁻¹) := by
  set r := Real.sqrt t
  set s := (Real.sqrt t)⁻¹
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hrs : r * s = 1 := mul_inv_cancel₀ hr.ne'
  have hrr : r * r = t := Real.mul_self_sqrt ht.le
  induction m generalizing y with
  | zero =>
    rw [pow_zero, ← C_1, rbmHeatPoly_C]
    simp [rbmHermiteReal]
  | succ m ih =>
    have hfun : (fun y => (rbmHeatPoly (-t) ((C b - X) ^ m)).eval y) =
        fun y => r ^ m * (rbmHermiteReal m).eval ((b - y) * s) := funext ih
    have hder : HasDerivAt (fun y => r ^ m * (rbmHermiteReal m).eval ((b - y) * s))
        (r ^ m * ((derivative (rbmHermiteReal m)).eval ((b - y) * s) * (-s))) y := by
      have hin : HasDerivAt (fun y => (b - y) * s) (-s) y := by
        simpa using ((hasDerivAt_id y).const_sub b).mul_const s
      exact (((rbmHermiteReal m).hasDerivAt ((b - y) * s)).comp y hin).const_mul _
    have hd : (derivative (rbmHeatPoly (-t) ((C b - X) ^ m))).eval y =
        r ^ m * ((derivative (rbmHermiteReal m)).eval ((b - y) * s) * (-s)) := by
      rw [← Polynomial.deriv, hfun]
      exact hder.deriv
    have hsplit : (C b - X) ^ (m + 1) = C (-1) * ((X - C b) * (C b - X) ^ m) := by
      rw [pow_succ, C_neg, C_1]
      ring
    rw [hsplit, rbmHeatPoly_C_mul, rbmHeatPoly_X_sub_C_mul, ← derivative_rbmHeatPoly]
    simp only [eval_mul, eval_C, eval_add, eval_sub, eval_X, hd, ih, eval_rbmHermiteReal_succ]
    rw [← hrr]
    linear_combination (-(r ^ m) * (rbmHermiteReal m).eval ((b - y) * s) * (b - y) -
      r ^ (m + 1) * (derivative (rbmHermiteReal m)).eval ((b - y) * s)) * hrs

/-- `e^{−t∂²/2} bar(∂)^{(−m−1)}(b, ·) = bar(ψ)_m(t, b − ·)` (NQR (2.4)). -/
theorem eval_rbmHeatPoly_invDerivExt {t : ℝ} (ht : 0 < t) (b : ℝ) (m : ℕ) (y : ℝ) :
    (rbmHeatPoly (-t) (C ((m.factorial : ℝ)⁻¹) * (C b - X) ^ m)).eval y =
      rbmHermitePsiBar t m (b - y) := by
  rw [rbmHeatPoly_C_mul, eval_mul, eval_C, eval_rbmHeatPoly_neg_pow ht, rbmHermitePsiBar,
    aeval_hermite_eq, div_eq_mul_inv (b - y)]
  ring

theorem eval_invDerivExt_poly (b : ℝ) (m : ℕ) (y : ℝ) :
    (C ((m.factorial : ℝ)⁻¹) * (C b - X) ^ m).eval y = rbmInvDerivExt (m + 1) b y := by
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, rbmInvDerivExt, Nat.add_sub_cancel]
  ring

end KPZIdentification.RBM.TasepLimit

end
