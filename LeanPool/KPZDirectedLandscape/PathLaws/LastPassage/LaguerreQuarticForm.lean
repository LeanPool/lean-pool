/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Laguerre quartic form -/

@[expose] public section

open Polynomial
namespace PathLaws

/-- The linear-factor identity for the first Laguerre form, used in
Krasikov, Lemma 4, equation (3). -/
theorem laguerre_factor (p : ℝ[X]) (a x : ℝ) :
    let q := (X - C a) * p
    ((q.derivative).eval x)^2 - q.eval x * (q.derivative.derivative).eval x =
      (x-a)^2 * (((p.derivative).eval x)^2 - p.eval x * p.derivative.derivative.eval x) +
        (p.eval x)^2 := by
  -- Expand the product rule and collect the terms.
  dsimp
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
    one_mul, derivative_add,
    eval_add, eval_mul, eval_sub, eval_X, eval_C]
  ring

private theorem quartic_factor (p : ℝ[X]) (a x : ℝ) :
    let q := (X - C a) * p
    3 * (q.derivative.derivative.eval x)^2 -
      4 * q.derivative.eval x * q.derivative.derivative.derivative.eval x +
      q.eval x * q.derivative.derivative.derivative.derivative.eval x =
    (x-a)^2 * (3 * (p.derivative.derivative.eval x)^2 -
      4 * p.derivative.eval x * p.derivative.derivative.derivative.eval x +
      p.eval x * p.derivative.derivative.derivative.derivative.eval x) +
      12 * ((p.derivative.eval x)^2 - p.eval x * p.derivative.derivative.eval x) := by
  -- Four applications of the product rule give the source identity.
  dsimp
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
    one_mul, derivative_add,
    eval_add, eval_mul, eval_sub, eval_X, eval_C]
  ring

private theorem laguerre_product (s : Multiset ℝ) (c x : ℝ) :
    let p := C c * (s.map (X - C ·)).prod
    0 ≤ (p.derivative.eval x)^2 - p.eval x * p.derivative.derivative.eval x ∧
    0 ≤ 3 * (p.derivative.derivative.eval x)^2 -
      4 * p.derivative.eval x * p.derivative.derivative.derivative.eval x +
      p.eval x * p.derivative.derivative.derivative.derivative.eval x := by
  -- Induct over the roots, including their multiplicities.
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons] at ⊢
    rw [mul_left_comm (C c) (X - C a)]
    let p : ℝ[X] := C c * (s.map (X - C ·)).prod
    change 0 ≤ (((X - C a) * p).derivative.eval x)^2 -
        ((X - C a) * p).eval x * ((X - C a) * p).derivative.derivative.eval x ∧
      0 ≤ 3 * (((X - C a) * p).derivative.derivative.eval x)^2 -
        4 * ((X - C a) * p).derivative.eval x *
          ((X - C a) * p).derivative.derivative.derivative.eval x +
        ((X - C a) * p).eval x *
          ((X - C a) * p).derivative.derivative.derivative.derivative.eval x at ⊢
    -- The two factor identities preserve nonnegativity in succession.
    rw [laguerre_factor, quartic_factor]
    exact ⟨add_nonneg (mul_nonneg (sq_nonneg _) ih.1) (sq_nonneg _),
      add_nonneg (mul_nonneg (sq_nonneg _) ih.2) (mul_nonneg (by norm_num) ih.1)⟩

/-- The first Laguerre inequality for a real-rooted polynomial; Foster–Krasikov,
Lemma 1 and equation (1). -/
theorem laguerre_inequality (p : ℝ[X]) (hp : p.Splits) (x : ℝ) :
    0 ≤ (p.derivative.eval x)^2 - p.eval x * p.derivative.derivative.eval x := by
  -- Factor into the leading coefficient and real linear factors.
  obtain ⟨s, hs⟩ := splits_iff_exists_multiset.mp hp
  rw [hs]
  exact (laguerre_product s p.leadingCoeff x).1

/-- The second Laguerre inequality for a real-rooted polynomial; Foster–Krasikov,
Lemma 1 and equation (3). -/
theorem laguerre_quartic_inequality (p : ℝ[X]) (hp : p.Splits) (x : ℝ) :
    0 ≤ 3 * (p.derivative.derivative.eval x)^2 -
      4 * p.derivative.eval x * p.derivative.derivative.derivative.eval x +
      p.eval x * p.derivative.derivative.derivative.derivative.eval x := by
  -- Apply the factor induction to all real roots, with multiplicity.
  obtain ⟨s, hs⟩ := splits_iff_exists_multiset.mp hp
  rw [hs]
  exact (laguerre_product s p.leadingCoeff x).2

end PathLaws
