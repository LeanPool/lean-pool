/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Polar
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Cartesian solid modes: the real and imaginary parts of (X+iY)^m,
combined with arbitrary real coefficients. -/

@[expose] public section
noncomputable section
open Real MvPolynomial
namespace ForgetDB.Harmonics.Angular.Cartesian

/-- The real polynomial ring in the three Cartesian coordinates. -/
abbrev R := MvPolynomial (Fin 3) ℝ
/-- The first Cartesian variable in the equatorial plane. -/
abbrev x : R := X 0
/-- The second Cartesian variable in the equatorial plane. -/
abbrev y : R := X 1
/-- The height variable along the polar axis. -/
abbrev z : R := X 2

/-- The squared Euclidean radius as a polynomial in three variables. -/
def rho : R := x ^ 2 + y ^ 2 + z ^ 2

/-- The Euclidean Laplacian on real polynomials in three variables. -/
def lap (p : R) : R := ∑ i : Fin 3, pderiv i (pderiv i p)

/-- The point of height `h` and azimuth `t` on the unit sphere for `-1 ≤ h ≤ 1`. -/
def point (h t : ℝ) : Fin 3 → ℝ := ![radius h * cos t, radius h * sin t, h]

/-- A real linear combination of the real and imaginary parts of `(x + iy)^m`. -/
def solid : ℕ → Coeff → R :=
  Nat.rec (motive := fun _ => Coeff → R) (fun a => C a.a)
    (fun _ previous a => x * previous a + y * previous (turn a))

theorem solid_zero (a : Coeff) : solid 0 a = C a.a := rfl
theorem solid_succ (m : ℕ) (a : Coeff) :
    solid (m + 1) a = x * solid m a + y * solid m (turn a) := rfl

theorem twice (m : ℕ) (a : Coeff) : solid m (turn (turn a)) = -solid m a := by
  induction m generalizing a with
  | zero => simp [solid_zero, turn]
  | succ m ih =>
    rw [solid_succ, solid_succ, ih a, ih (turn a)]
    ring

theorem solid_degree (m : ℕ) (a : Coeff) : (solid m a).IsHomogeneous m := by
  induction m generalizing a with
  | zero => rw [solid_zero]; exact isHomogeneous_C _ a.a
  | succ m ih =>
    rw [solid_succ, Nat.add_comm]
    exact ((isHomogeneous_X ℝ _).mul (ih a)).add ((isHomogeneous_X ℝ _).mul (ih (turn a)))

theorem solid_eval (m : ℕ) (a : Coeff) (h t : ℝ) :
    eval (point h t) (solid m a) = radius h ^ m * mode a m t := by
  induction m generalizing a with
  | zero => simp [solid_zero, mode]
  | succ m ih =>
    rw [solid_succ, map_add, map_mul, map_mul, ih a, ih (turn a), mode_factor, pow_succ]
    rw [x, y, eval_X, eval_X]
    change radius h * cos t * _ + radius h * sin t * _ = _
    ring

theorem rho_eval {h : ℝ} (hh : h ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    eval (point h t) rho = 1 := by
  rw [rho, map_add, map_add, map_pow, map_pow, map_pow, x, y, z, eval_X, eval_X, eval_X]
  change (radius h * cos t) ^ 2 + (radius h * sin t) ^ 2 + h ^ 2 = 1
  have hr : radius h ^ 2 = 1 - h ^ 2 :=
    Real.sq_sqrt (by nlinarith [hh.1, hh.2])
  calc
    _ = radius h ^ 2 * (sin t ^ 2 + cos t ^ 2) + h ^ 2 := by ring
    _ = 1 := by rw [sin_sq_add_cos_sq, hr]; ring

theorem rho_degree : rho.IsHomogeneous 2 :=
  ((isHomogeneous_X_pow _ _).add (isHomogeneous_X_pow _ _)).add (isHomogeneous_X_pow _ _)

theorem dx_solid (m : ℕ) (a : Coeff) :
    pderiv 0 (solid (m + 1) a) = C ((m : ℝ) + 1) * solid m a := by
  induction m generalizing a with
  | zero =>
    simp [solid_succ, solid_zero, x, y, pderiv_X]
  | succ m ih =>
    rw [solid_succ, map_add, pderiv_mul, pderiv_mul, ih a, ih (turn a)]
    simp only [x, y, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Nat.cast_succ, map_add, map_one]
    simp only [solid_succ]
    ring

theorem dy_solid (m : ℕ) (a : Coeff) :
    pderiv 1 (solid (m + 1) a) = C ((m : ℝ) + 1) * solid m (turn a) := by
  induction m generalizing a with
  | zero =>
    simp [solid_succ, solid_zero, x, y, pderiv_X]
  | succ m ih =>
    rw [solid_succ, map_add, pderiv_mul, pderiv_mul, ih a, ih (turn a)]
    simp only [x, y, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Nat.cast_succ, map_add, map_one]
    simp only [solid_succ]
    ring

theorem dz_solid (m : ℕ) (a : Coeff) : pderiv 2 (solid m a) = 0 := by
  induction m generalizing a with
  | zero => exact pderiv_C
  | succ m ih =>
    rw [solid_succ, map_add, pderiv_mul, pderiv_mul, ih a, ih (turn a)]
    simp [x, y, pderiv_X]

theorem solid_harmonic (m : ℕ) (a : Coeff) : lap (solid m a) = 0 := by
  rw [lap, Fin.sum_univ_three, dz_solid, map_zero, add_zero]
  match m with
  | 0 => simp [solid_zero]
  | 1 => rw [dx_solid, dy_solid]; simp [solid_zero]
  | m + 2 =>
    rw [dx_solid, dy_solid, pderiv_C_mul, pderiv_C_mul, dx_solid, dy_solid, twice]
    ring

theorem lap_add (p r : R) : lap (p + r) = lap p + lap r := by
  simp only [lap, map_add, Finset.sum_add_distrib]

theorem lap_linear (a : ℝ) (p : R) : lap (C a * p) = C a * lap p := by
  simp only [lap, pderiv_C_mul, Finset.mul_sum]

theorem lap_rho {p : R} {n : ℕ} (hp : p.IsHomogeneous n) :
    lap (rho * p) = rho * lap p + C (4 * (n : ℝ) + 6) * p := by
  have h (i : Fin 3) : pderiv i rho = 2 * X i := by
    fin_cases i <;>
      simp [rho, x, y, z, pderiv_X]
  have h₂ (i : Fin 3) : pderiv i (pderiv i (rho * p)) =
      rho * pderiv i (pderiv i p) + 4 * (X i * pderiv i p) + 2 * p := by
    rw [pderiv_mul, map_add, pderiv_mul, pderiv_mul, h, pderiv_mul, pderiv_X_self]
    have hc : pderiv i (2 : R) = 0 := by rw [← map_ofNat (C : ℝ →+* R) 2, pderiv_C]
    rw [hc]
    ring
  simp only [lap, h₂, Finset.sum_add_distrib, ← Finset.mul_sum, hp.sum_X_mul_pderiv]
  simp only [nsmul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, map_add,
    map_mul, map_ofNat, map_natCast]
  ring

end ForgetDB.Harmonics.Angular.Cartesian
