/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Rotation

/-! Differentiate rotations of finite polynomials using only linearity of
integration. This gives recurrences for the moments of the sphere measure. -/

@[expose] public section
noncomputable section
open Real MvPolynomial
namespace ForgetDB.Harmonics.Angular.Cartesian

/-- The infinitesimal action of rotation in the i,j coordinate plane on polynomials. -/
def generator (i j : Fin 3) (p : R) : R :=
  X j * pderiv i p - X i * pderiv j p

theorem gen_add (i j : Fin 3) (p q : R) :
    generator i j (p + q) = generator i j p + generator i j q := by
  unfold generator
  rw [map_add, map_add]
  ring

theorem gen_mul (i j : Fin 3) (p q : R) :
    generator i j (p * q) = generator i j p * q + p * generator i j q := by
  unfold generator
  rw [pderiv_mul, pderiv_mul]
  ring

/-- The extra factor q makes the polynomial induction compatible with
multiplication by a rotated variable. -/
theorem derivative_mean {i j : Fin 3} (hne : i ≠ j) (p q : R) :
    HasDerivAt (fun t => Signed.average (q * act i j t p))
      (Signed.average (q * generator i j p)) 0 := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C a =>
    simp only [act, aeval_C, algebraMap_eq, generator, pderiv_C, mul_zero,
      sub_zero, mean_zero]
    exact hasDerivAt_const _ _
  | add p r hp hr =>
    simp only [map_add, gen_add, mul_add, mean_add]
    exact (hp q).add (hr q)
  | mul_X p k hp =>
    have gx : generator i j (X k) =
        if k = i then X j else if k = j then -X i else 0 := by
      by_cases hi : k = i
      · subst k
        simp [generator, pderiv_X, hne]
      by_cases hj : k = j
      · subst k
        simp [generator, pderiv_X, hne.symm]
      · simp [generator, pderiv_X, hi, hj]
    have ha (t : ℝ) : act i j t (p * X k) = act i j t p * coordinate i j t k := by
      rw [map_mul, act, aeval_X]
    rw [gen_mul, gx]
    simp only [ha]
    by_cases hi : k = i
    · subst k
      simp only [coordinate, ite_true]
      have h := ((hasDerivAt_cos 0).mul (hp (q * X i))).add
        ((hasDerivAt_sin 0).mul (hp (q * X j)))
      convert h using 1
      · funext t
        change _ = cos t * Signed.average _ + sin t * Signed.average _
        rw [← mean_const, ← mean_const, ← mean_add]
        congr 1
        ring
      · simp only [sin_zero, cos_zero, act_zero, neg_zero, zero_mul, one_mul, add_zero, zero_add]
        rw [← mean_add]
        congr 1
        ring
    by_cases hj : k = j
    · subst k
      simp only [coordinate, ite_true, ite_eq_right hne.symm]
      have h := ((hasDerivAt_cos 0).mul (hp (q * X j))).sub
        ((hasDerivAt_sin 0).mul (hp (q * X i)))
      convert h using 1
      · funext t
        change _ = cos t * Signed.average _ - sin t * Signed.average _
        rw [← mean_const, ← mean_const, ← mean_sub]
        congr 1
        ring
      · simp only [sin_zero, cos_zero, act_zero, neg_zero, zero_mul, one_mul, add_zero, zero_add]
        rw [← mean_sub]
        congr 1
        ring
    · simp only [coordinate, ite_eq_right hi, ite_eq_right hj, mul_zero, add_zero]
      convert hp (q * X k) using 1
      · funext t
        congr 1
        ring
      · congr 1
        ring

theorem mean_generator {i j : Fin 3} (hne : i ≠ j) (p : R) :
    Signed.average (generator i j p) = 0 := by
  have h := derivative_mean hne p 1
  simp only [one_mul, act_invariant hne] at h
  exact h.unique (hasDerivAt_const _ _)

theorem mean_horizontal (m j : ℕ) (a : Coeff) :
    Signed.average (z ^ j * solid (m + 1) a) = 0 := by
  have h := mean_generator (by decide : (0 : Fin 3) ≠ 1) (z ^ j * solid (m + 1) (turn a))
  have he : generator 0 1 (z ^ j * solid (m + 1) (turn a)) =
      C ((m : ℝ) + 1) * (z ^ j * solid (m + 1) a) := by
    have hz : generator 0 1 (z ^ j) = 0 := by simp [generator, z, pderiv_X]
    rw [gen_mul, hz, zero_mul, zero_add, generator, dx_solid, dy_solid, twice, solid_succ]
    unfold x y
    ring
  rw [he, mean_const] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem mean_vertical_step {i : Fin 3} (hi : i ≠ 2) (j : ℕ) :
    Signed.average (z ^ (j + 2)) = ((j : ℝ) + 1) * Signed.average ((X i) ^ 2 * z ^ j) := by
  have h := mean_generator hi (X i * z ^ (j + 1))
  have he : generator i 2 (X i * z ^ (j + 1)) =
      z ^ (j + 2) - C ((j : ℝ) + 1) * ((X i) ^ 2 * z ^ j) := by
    unfold generator z
    rw [pderiv_mul, pderiv_mul, pderiv_X_self, pderiv_X_of_ne hi,
      pderiv_pow, pderiv_pow, pderiv_X_of_ne hi.symm, pderiv_X_self]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast,
      pow_succ]
    ring
  rw [he, mean_sub, mean_const] at h
  exact sub_eq_zero.mp h

end ForgetDB.Harmonics.Angular.Cartesian
