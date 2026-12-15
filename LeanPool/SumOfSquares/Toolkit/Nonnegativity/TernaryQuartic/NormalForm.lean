/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Ternary quartics: the form at a zero

* `SoS.TernaryQuartic.quad u p q r = u ^ 2 * p + 2 * u * q + r`, for a polynomial `u` in three
  indeterminates and binary forms `p`, `q`, `r` in the last two (`X 1`, `X 2`, through
  `rename Fin.succ`).
* `SoS.TernaryQuartic.exists_eq_quad`: a nonnegative ternary quartic form `f` with `f(e₀) = 0`
  is `quad (X 0) p q r` for binary forms `p`, `q`, `r` of degrees `2`, `3`, `4`: the coefficient
  of `X 0 ^ 4` is `f(e₀)`, and that of `X 0 ^ 3` vanishes as `t ↦ f(t, y, z) ≥ 0` has even degree.
* `SoS.TernaryQuartic.nonneg_of_quad_nonneg`: if `quad (X 0) p q r ≥ 0` on `ℝ³`, then `p ≥ 0`,
  `r ≥ 0`, and `q ^ 2 ≤ p r` on `ℝ²` (a nonnegative quadratic in `X 0`).
-/

@[expose] public section

namespace SoS.TernaryQuartic

open MvPolynomial

/-- The polynomial `u ^ 2 * p + 2 * u * q + r` in three indeterminates, for binary forms `p`, `q`,
`r` in the last two. -/
noncomputable def quad (u : MvPolynomial (Fin 3) ℝ) (p q r : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  u ^ 2 * rename Fin.succ p + 2 * u * rename Fin.succ q + rename Fin.succ r

theorem eval_quad (u : MvPolynomial (Fin 3) ℝ) (p q r : MvPolynomial (Fin 2) ℝ)
    (x : Fin 3 → ℝ) :
    eval x (quad u p q r) = eval x u ^ 2 * eval (x ∘ Fin.succ) p +
      2 * eval x u * eval (x ∘ Fin.succ) q + eval (x ∘ Fin.succ) r := by
  simp [quad, eval_rename]

/-- A real cubic `a + b t + c t² + d t³` that is nonnegative on `ℝ` has `d ≤ 0`: otherwise it is
negative at `t = -M`, `M = 1 + (|a| + |b| + |c|) / d`. -/
private theorem cubic_coeff_nonpos {a b c d : ℝ}
    (h : ∀ t, 0 ≤ a + b * t + c * t ^ 2 + d * t ^ 3) : d ≤ 0 := by
  by_contra! hd
  set M := 1 + (|a| + |b| + |c|) / d with hM
  have hM1 : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hdM : d * M = d + (|a| + |b| + |c|) := by rw [hM, mul_add, mul_one, mul_div_cancel₀ _ hd.ne']
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
  have ha : a ≤ |a| * M ^ 2 := (le_abs_self a).trans (le_mul_of_one_le_right (abs_nonneg a) hM2)
  have hb : -(b * M) ≤ |b| * M ^ 2 := by
    calc -(b * M) ≤ |b| * M := by
          rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs b) (by linarith)
      _ ≤ |b| * M ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hM1 two_ne_zero) (abs_nonneg b)
  have hc : c * M ^ 2 ≤ |c| * M ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
  have h3 : d * (-M) ^ 3 = -((d + (|a| + |b| + |c|)) * M ^ 2) := by rw [← hdM]; ring
  have := h (-M)
  nlinarith [mul_pos hd (by positivity : 0 < M ^ 2)]

/-- A real cubic `a + b t + c t² + d t³` that is nonnegative on `ℝ` has `d = 0`. -/
private theorem cubic_coeff_eq_zero {a b c d : ℝ}
    (h : ∀ t, 0 ≤ a + b * t + c * t ^ 2 + d * t ^ 3) : d = 0 := by
  have h' := cubic_coeff_nonpos (a := a) (b := -b) (c := c) (d := -d) fun t ↦ by
    convert h (-t) using 1; ring
  linarith [cubic_coeff_nonpos h]

/-- A quartic form in `Fin 3`, as a polynomial in `X 0` over `Fin 2` (`finSuccEquiv`). -/
private theorem eval_cons_eq {f : MvPolynomial (Fin 3) ℝ} (hf : f.IsHomogeneous 4) (t : ℝ)
    (s : Fin 2 → ℝ) :
    eval (Fin.cons t s) f =
      ∑ k ∈ Finset.range 5, eval s ((finSuccEquiv ℝ 2 f).coeff k) * t ^ k := by
  rw [eval_eq_eval_mv_eval', Polynomial.eval_eq_sum_range' (n := 5)]
  · simp [Polynomial.coeff_map]
  · calc _ ≤ (finSuccEquiv ℝ 2 f).natDegree := Polynomial.natDegree_map_le
      _ = degreeOf 0 f := natDegree_finSuccEquiv f
      _ ≤ f.totalDegree := degreeOf_le_totalDegree f 0
      _ < 5 := Nat.lt_succ_of_le hf.totalDegree_le

/-- A ternary quartic form, nonnegative on `ℝ³` and vanishing at `e₀`, is `quad (X 0) p q r` for
binary forms `p`, `q`, `r` of degrees `2`, `3`, `4`. -/
theorem exists_eq_quad {f : MvPolynomial (Fin 3) ℝ} (hf : f.IsHomogeneous 4)
    (hnn : ∀ x, 0 ≤ eval x f) (h0 : eval (Pi.single 0 1) f = 0) :
    ∃ p q r : MvPolynomial (Fin 2) ℝ, p.IsHomogeneous 2 ∧ q.IsHomogeneous 3 ∧
      r.IsHomogeneous 4 ∧ f = quad (X 0) p q r := by
  set c := fun k ↦ (finSuccEquiv ℝ 2 f).coeff k
  have hhom (k j : ℕ) (h : k + j = 4) : (c k).IsHomogeneous j :=
    hf.finSuccEquiv_coeff_isHomogeneous k j h
  have he (t : ℝ) (s : Fin 2 → ℝ) : eval (Fin.cons t s) f = eval s (c 0) +
      eval s (c 1) * t + eval s (c 2) * t ^ 2 + eval s (c 3) * t ^ 3 + eval s (c 4) * t ^ 4 := by
    rw [eval_cons_eq hf]; simp [Finset.sum_range_succ, c]
  have hz (k j : ℕ) (h : k + j = 4) (hj : j ≠ 0) : eval 0 (c k) = 0 := by
    rw [eval_zero, constantCoeff_eq]; exact (hhom k j h).coeff_eq_zero (by simpa using hj.symm)
  have h4 : c 4 = 0 := by
    have hC := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp (hhom 4 0 rfl).totalDegree_le)
    have h1 := he 1 0
    rw [show (Fin.cons 1 0 : Fin 3 → ℝ) = Pi.single 0 1 by ext i; fin_cases i <;> rfl, h0,
      hz 0 4 rfl (by simp), hz 1 3 rfl (by simp), hz 2 2 rfl (by simp), hz 3 1 rfl (by simp),
      eval_zero, constantCoeff_eq] at h1
    rw [hC, show (c 4).coeff 0 = 0 by linarith, C_0]
  have h3 : c 3 = 0 := by
    refine MvPolynomial.funext fun s ↦ ?_
    rw [map_zero]
    refine cubic_coeff_eq_zero (a := eval s (c 0)) (b := eval s (c 1)) (c := eval s (c 2))
      fun t ↦ ?_
    simpa [he, h4] using hnn (Fin.cons t s)
  refine ⟨c 2, C (1 / 2) * c 1, c 0, hhom 2 2 rfl, (hhom 1 3 rfl).C_mul _, hhom 0 4 rfl, ?_⟩
  refine MvPolynomial.funext fun x ↦ Fin.consCases (fun t s ↦ ?_) x
  rw [he, h3, h4, eval_quad]
  simp only [map_zero, map_mul, eval_X, eval_C, Fin.cons_zero, Fin.cons_comp_succ]
  ring

/-- If `quad (X 0) p q r ≥ 0` on `ℝ³`, then `p ≥ 0`, `r ≥ 0`, and `q ^ 2 ≤ p r` on `ℝ²`. -/
theorem nonneg_of_quad_nonneg {p q r : MvPolynomial (Fin 2) ℝ}
    (h : ∀ x, 0 ≤ eval x (quad (X 0) p q r)) (v : Fin 2 → ℝ) :
    0 ≤ eval v p ∧ 0 ≤ eval v r ∧ eval v q ^ 2 ≤ eval v p * eval v r := by
  have key (t : ℝ) : 0 ≤ eval v p * (t * t) + 2 * eval v q * t + eval v r := by
    have := h (Fin.cons t v)
    simp only [eval_quad, eval_X, Fin.cons_zero, Fin.cons_comp_succ] at this
    linarith
  have hr : 0 ≤ eval v r := by simpa using key 0
  have hd := discrim_le_zero key
  rw [discrim] at hd
  refine ⟨?_, hr, by nlinarith⟩
  by_contra! hp
  nlinarith [key 1, key (-1), mul_pos (neg_pos.mpr hp) (neg_pos.mpr hp)]

end SoS.TernaryQuartic
