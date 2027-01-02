/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Polar
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp

/-!
# The Legendre equation and its simple roots
-/

@[expose] public section

noncomputable section
namespace SplitRoots
open Polynomial ForgetDB.Harmonics.Angular Filter Topology

/-- The degree-n Legendre polynomial in the normalization of the zonal basis. -/
def L (n : ℕ) := base n 0
/-- The Legendre eigenvalue `n * (n + 1)`. -/
def spec (n : ℕ) := eigen n 0
/-- The equation for a k-th Legendre derivative with spectral parameter `w`. -/
def ode (p : ℝ[X]) (k w : ℝ) :=
  v * p.derivative.derivative - C (2 * (k + 1)) * (X * p.derivative) + C w * p = 0

lemma leg (n : ℕ) : ode (L n) 0 (spec n) := by
  simpa [ode, L, spec, step, map_neg, neg_mul] using
    (eq_neg_iff_add_eq_zero.mp (show step 0 (base n 0).derivative =
        -(C (eigen n 0) * base n 0) by rw [base_ode, map_neg, neg_mul]))

variable {p : ℝ[X]} {k w t : ℝ}

lemma differentiate (h : ode p k w) : ode p.derivative (k + 1) (w - 2 * (k + 1)) := by
  have H := congrArg (⇑(derivative (R:=ℝ))) h
  simp only [v, map_add, map_sub, derivative_mul, derivative_one, derivative_C, derivative_sq,
    derivative_X, map_zero] at H
  unfold ode v
  rw [map_sub, show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by ring, map_add]
  linear_combination H

lemma point (h : ode p k w) (t : ℝ) :
    (1 - t ^ 2) * p.derivative.derivative.eval t =
       2 * (k + 1) * t * p.derivative.eval t - w * p.eval t := by
  have H := congrArg (eval t) h
  simp [v] at H
  linear_combination H

lemma uniqueness (s : 1 - t ^ 2 ≠ 0) (h : ode p k w) (h0 : p.eval t = 0)
    (h1 : p.derivative.eval t = 0) : p = 0 := by
  generalize he : p.natDegree = N
  induction N generalizing p k w with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero he] at h0 ⊢
    simp at h0
    simp [h0]
  | succ N ih =>
    have h2 := point h t
    rw [h0, h1, mul_zero, mul_zero, sub_zero] at h2
    have hd := ih (differentiate h) h1 ((mul_eq_zero.mp h2).resolve_left s)
      (by rw [natDegree_derivative, he]; rfl)
    exact False.elim ((derivative_ne_zero.mpr (by rw [he]; omega)) hd)

lemma interior {n : ℕ} (a : (L n).eval t = 0) : 1 - t ^ 2 ≠ 0 := by
  intro H
  have b : t ^ 2 = 1 := by linarith
  rcases sq_eq_one_iff.mp b with rfl|rfl
  · exact base_endpoint n 0 a
  rw [L, base_parity] at a
  exact mul_ne_zero (by simp) (base_endpoint n 0) a

lemma simple {n : ℕ} (a : (L n).eval t = 0) : (L n).derivative.eval t ≠ 0 := by
  intro b
  have z := uniqueness (interior a) (leg n) a b
  exact base_endpoint n 0 (by change (L n).eval 1 = 0;rw [z, eval_zero])

lemma zero_odd {n : ℕ} (a : (L n).eval 0 = 0) : Odd n := by
  by_contra hn
  have e := Nat.not_odd_iff_even.mp hn
  have h := ((L n).hasDerivAt (-(0 : ℝ))).comp (h := fun t : ℝ => -t)
    (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg
  have H : (fun t : ℝ => (L n).eval (-t)) = (fun t => (L n).eval t) := by
    funext t
    rw [L, base_parity, e.neg_one_pow, one_mul]
  have h' : HasDerivAt (fun t => (L n).eval (-t)) (-((L n).derivative.eval 0)) 0 := by
    simpa [Function.comp_def] using h
  rw [H] at h'
  exact simple a (by linarith [h'.unique ((L n).hasDerivAt 0)])

lemma vanishes {n : ℕ} (h : Odd n) : (L n).eval 0 = 0 := by
  have H := base_parity n 0 0
  rw [h.neg_one_pow, neg_zero] at H
  unfold L
  linarith

end SplitRoots
