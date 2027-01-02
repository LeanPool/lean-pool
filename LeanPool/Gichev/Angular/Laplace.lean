/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Span
public import LeanPool.Gichev.Angular.Coordinate

/-! Intertwine the Cartesian Laplacian with its separated polynomial
expression, first on the solid generators and then on every form. -/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Angular

open Polynomial in
theorem residual_power (j m : ℕ) :
    residual j m (X ^ j) = (X ^ j : ℝ[X]).derivative.derivative := by
  ext i
  rw [residual_coeff]
  by_cases h : i = j <;> simp [h, coeff_X_pow]

open Polynomial in
theorem residual_shift (j m b : ℕ) (p : ℝ[X]) :
    residual (j + 2 * (b + 1)) m p = residual (j + 2 * b) m p + C (4 * ((m + j +
      2 * b : ℕ) : ℝ) + 6) * p := by
  have he : eigen (j + 2 * (b + 1)) m = eigen (j + 2 * b) m + (4 * ((m + j +
    2 * b : ℕ) : ℝ) + 6) := by
    unfold eigen
    push_cast
    ring
  unfold residual
  rw [he, map_add, add_mul]; ring

namespace Cartesian
open MvPolynomial
open scoped Polynomial

theorem atom_eval (m j b : ℕ) (a : Coeff) {h : ℝ} (hh : h ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    eval (point h t) (atom m j b a) = h ^ j * (radius h ^ m * mode a m t) := by
  rw [atom, map_mul, map_pow, rho_eval hh, one_pow, one_mul, map_mul, map_pow,
    z, eval_X, solid_eval]
  rfl

theorem lap_vertical (m j : ℕ) (a : Coeff) :
    lap (z ^ j * solid m a) = pderiv 2 (pderiv 2 (z ^ j)) * solid m a := by
  have hx : pderiv 0 (z ^ j) = 0 := by simp [z, pderiv_X]
  have hy : pderiv 1 (z ^ j) = 0 := by simp [z, pderiv_X]
  have hp := solid_harmonic m a
  rw [lap, Fin.sum_univ_three, dz_solid, map_zero, add_zero] at hp
  rw [lap, Fin.sum_univ_three]
  simp only [pderiv_mul, hx, hy, dz_solid, zero_mul, mul_zero,
    zero_add, add_zero]
  rw [← mul_add, hp, mul_zero, zero_add]

theorem eval_vertical (j : ℕ) (h t : ℝ) :
    eval (point h t) (pderiv 2 (pderiv 2 (z ^ j))) =
      ((Polynomial.X ^ j : ℝ[X]).derivative.derivative).eval h := by
  rw [pderiv_pow, z, pderiv_X_self, mul_one, ← map_natCast (C : ℝ →+* R),
    pderiv_C_mul, pderiv_pow, pderiv_X_self, mul_one, map_mul, map_mul, map_pow,
    eval_C, eval_X, map_natCast]
  rw [Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rfl

theorem lap_atom (m j b : ℕ) (a : Coeff) {h : ℝ} (hh : h ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    eval (point h t) (lap (atom m j b a)) =
      (residual (j + 2 * b) m (Polynomial.X ^ j)).eval h * (radius h ^ m * mode a m t) := by
  induction b with
  | zero =>
    rw [atom, pow_zero, one_mul, lap_vertical, map_mul, eval_vertical, solid_eval,
      Nat.mul_zero, Nat.add_zero, residual_power]
  | succ b ih =>
    have he : atom m j (b + 1) a = rho * atom m j b a := by
      unfold atom
      rw [pow_succ]; ring
    rw [he, lap_rho (atom_degree m j b a), map_add, map_mul, rho_eval hh, ih, map_mul,
      eval_C, atom_eval _ _ _ _ hh, residual_shift, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring

/-- One expansion must work for the polynomial and its ordinary Laplacian. -/
def HasPolar (n : ℕ) (p : R) : Prop :=
  ∃ P : Polar n, ∀ h ∈ Set.Icc (-1 : ℝ) 1, ∀ t,
    eval (point h t) p = P.value h t ∧ eval (point h t) (lap p) = P.lap.value h t

theorem atom_hasPolar (m j b : ℕ) (a : Coeff) : HasPolar (m + j + 2 * b) (atom m j b a) := by
  cases m with
  | zero =>
    refine ⟨Polar.zeroMode _ (Polynomial.C a.a * Polynomial.X ^ j), ?_⟩
    intro h hh t
    rw [atom_eval _ _ _ _ hh, lap_atom _ _ _ _ hh, Polar.lap_zeroMode,
      Polar.value_zeroMode, Polar.value_zeroMode, residual_linear, Nat.zero_add]
    simp only [mode, Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, pow_zero,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    constructor <;> ring
  | succ k =>
    let i : Fin (k + 1 + j + 2 * b) := ⟨k, by omega⟩
    refine ⟨Polar.single i (Polynomial.X ^ j) a, ?_⟩
    intro h hh t
    rw [atom_eval _ _ _ _ hh, lap_atom _ _ _ _ hh, Polar.lap_single, Polar.value_single,
      Polar.value_single, Polynomial.eval_pow, Polynomial.eval_X,
      show k + 1 + j + 2 * b - (i.val + 1) = j + 2 * b by unfold i; simp; omega]
    exact ⟨rfl, rfl⟩

theorem polar_exists {n : ℕ} {p : R} (hp : p.IsHomogeneous n) : HasPolar n p := by
  have hs := span_all hp
  clear hp
  induction hs using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨m, j, b, a, rfl, rfl⟩ := hp
    exact atom_hasPolar m j b a
  | zero =>
    refine ⟨Polar.zeroMode _ 0, ?_⟩
    intro h _ t
    simp [lap, Polar.lap_zeroMode, Polar.value_zeroMode]
  | add p q _ _ hp hq =>
    obtain ⟨P, hp⟩ := hp
    obtain ⟨Q, hq⟩ := hq
    refine ⟨P.add Q, ?_⟩
    intro h hh t
    rw [lap_add, map_add, map_add, Polar.lap_add, Polar.value_add, Polar.value_add,
      (hp h hh t).1, (hp h hh t).2, (hq h hh t).1, (hq h hh t).2]
    trivial
  | smul a p _ hp =>
    obtain ⟨P, hp⟩ := hp
    refine ⟨P.mul a, ?_⟩
    intro h hh t
    rw [smul_eq_C_mul, lap_linear, map_mul, map_mul, eval_C,
      Polar.lap_mul, Polar.value_mul, Polar.value_mul, (hp h hh t).1, (hp h hh t).2]
    trivial

/-- Every homogeneous polynomial killed by the sum of its three second
partial derivatives admits the normalized real basis expansion on S². -/
theorem expand {n : ℕ} {p : R} (hp : p.IsHomogeneous n) (hl : lap p = 0) :
    ∃ F : Expansion n, ∀ h ∈ Set.Icc (-1 : ℝ) 1, ∀ t, eval (point h t) p = F.value h t := by
  obtain ⟨P, hP⟩ := polar_exists hp
  have hh : P.Harmonic := by
    intro h hh t
    rw [← (hP h ⟨hh.1.le, hh.2.le⟩ t).2, hl, map_zero]
  obtain ⟨F, he⟩ := hh.expand
  exact ⟨F, fun h hh t => (hP h hh t).1.trans (by rw [he])⟩

end Cartesian
end ForgetDB.Harmonics.Angular
