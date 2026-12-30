/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Nonnegative real polynomial factorization

An everywhere-nonnegative real polynomial of degree at most twice a given
bound is the squared modulus on the real line of a complex polynomial of
degree at most that bound.
-/

@[expose] public section

noncomputable section

namespace C174RealPolynomialFactor

open Polynomial Set

private theorem nonnegative_factor_off_root (q : ℝ[X]) (a : ℝ)
    (h : ∀ x : ℝ, x ≠ a → 0 ≤ q.eval x) : ∀ x : ℝ, 0 ≤ q.eval x := by
  have hc : IsClosed {x : ℝ | 0 ≤ q.eval x} :=
    isClosed_le continuous_const q.continuous
  have hs : ({a}ᶜ : Set ℝ) ⊆ {x : ℝ | 0 ≤ q.eval x} := by
    intro x hx
    exact h x (by simpa using hx)
  intro x
  exact (hc.closure_subset_iff.mpr hs) ((dense_compl_singleton a) x)

private theorem factor_at_real_root (p : ℝ[X]) (a : ℝ)
    (hp : ∀ x, 0 ≤ p.eval x) (ha : p.IsRoot a) :
    ∃ q : ℝ[X], p = (X - C a) ^ 2 * q ∧ ∀ x, 0 ≤ q.eval x := by
  have hmin : IsMinOn p.eval Set.univ a := isMinOn_univ_iff.mpr fun x => by
    rw [show p.eval a = 0 from ha]
    exact hp x
  have hd : p.derivative.eval a = 0 :=
    (hmin.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero (p.hasDerivAt a)
  obtain ⟨s, hps⟩ := (dvd_iff_isRoot.mpr ha)
  have hs : s.IsRoot a := by
    change s.eval a = 0
    simpa [hps, derivative_mul] using hd
  obtain ⟨q, hsq⟩ := (dvd_iff_isRoot.mpr hs)
  have hfac : p = (X - C a) ^ 2 * q := by rw [hps, hsq, pow_two, mul_assoc]
  refine ⟨q, hfac, nonnegative_factor_off_root q a (fun x hx => ?_)⟩
  have hprod := hp x
  rw [hfac, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hprod
  exact nonneg_of_mul_nonneg_right hprod (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))

/-- A nonconstant everywhere-nonnegative real polynomial has a real quadratic
factor equal on the real line to the squared modulus of a complex linear
factor. The quotient stays nonnegative, including at a real root. -/
private theorem nonnegative_quadratic_factor (p : ℝ[X])
    (hp : ∀ x, 0 ≤ p.eval x) (hd : 0 < p.natDegree) :
    ∃ (q g : ℝ[X]) (z : ℂ), p = g * q ∧ g.natDegree = 2 ∧
      (∀ x : ℝ, g.eval x = ‖(x : ℂ) - z‖ ^ 2) ∧ ∀ x, 0 ≤ q.eval x := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p
    (natDegree_pos_iff_degree_pos.mp hd).ne'
  by_cases him : z.im = 0
  · have hreal : (z.re : ℂ) = z := by
      apply Complex.ext <;> simp [him]
    have hr : p.IsRoot z.re := by
      have hcast : algebraMap ℝ ℂ z.re = z := hreal
      rw [← hcast] at hz
      exact isRoot_of_aeval_algebraMap_eq_zero hz
    obtain ⟨q, hpq, hq⟩ := factor_at_real_root p z.re hp hr
    refine ⟨q, (X - C z.re) ^ 2, z, hpq, by simp, ?_, hq⟩
    intro x
    rw [← hreal, eval_pow, eval_sub, eval_X, eval_C, ← Complex.ofReal_sub, Complex.sq_norm]
    simp [Complex.normSq_apply, pow_two]
  · let g : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)
    obtain ⟨q, hq⟩ := p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz him
    have hg : g.natDegree = 2 := by
      have hlt : (C (2 * z.re) * X).natDegree < (X ^ 2 : ℝ[X]).natDegree :=
        (natDegree_C_mul_le _ _).trans_lt (by simp)
      dsimp only [g]
      rw [natDegree_add_C, natDegree_sub_eq_left_of_natDegree_lt hlt]
      simp
    have hnorm (x : ℝ) : g.eval x = ‖(x : ℂ) - z‖ ^ 2 := by
      simp [g, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      ring
    refine ⟨q, g, z, hq, hg, hnorm, fun x => ?_⟩
    have hne : (x : ℂ) - z ≠ 0 := by
      intro hz'
      exact him (by simpa using (congrArg Complex.im (sub_eq_zero.mp hz')).symm)
    have hprod := hp x
    rw [hq, eval_mul, hnorm] at hprod
    exact nonneg_of_mul_nonneg_right hprod (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))

/-- An everywhere-nonnegative real polynomial of degree at most twice d is the
squared modulus on the real line of a complex polynomial of degree at most d. -/
theorem real_nonnegative_polynomial_factor (d : ℕ) (p : ℝ[X])
    (hd : p.natDegree ≤ 2 * d) (hp : ∀ x, 0 ≤ p.eval x) :
    ∃ q : ℂ[X], q.natDegree ≤ d ∧ ∀ x : ℝ, p.eval x = ‖q.eval (x : ℂ)‖ ^ 2 := by
  induction d generalizing p with
  | zero =>
    have hp0 : p.natDegree = 0 := by omega
    have hpc := eq_C_of_natDegree_eq_zero hp0
    have hc : 0 ≤ p.coeff 0 := by simpa only [coeff_zero_eq_eval_zero] using hp 0
    refine ⟨C (↑(Real.sqrt (p.coeff 0)) : ℂ), by simp, fun x => ?_⟩
    calc
      p.eval x = p.coeff 0 := by nth_rw 1 [hpc]; rw [eval_C]
      _ = ‖(C (↑(Real.sqrt (p.coeff 0)) : ℂ)).eval (x : ℂ)‖ ^ 2 := by
        rw [eval_C, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hc]
  | succ d ih =>
    by_cases h0 : p.natDegree = 0
    · obtain ⟨q, hq, h⟩ := ih p (by omega) hp
      exact ⟨q, hq.trans (Nat.le_succ _), h⟩
    · obtain ⟨q, g, z, hfac, hg, hnorm, hq⟩ :=
        nonnegative_quadratic_factor p hp (Nat.pos_of_ne_zero h0)
      have hp0 : p ≠ 0 := by
        intro hp0
        exact h0 (by simp [hp0])
      have hq0 : q ≠ 0 := by
        intro hq0
        exact hp0 (by rw [hfac, hq0, mul_zero])
      have hg0 : g ≠ 0 := by
        intro hg0
        simp [hg0] at hg
      have hdq : q.natDegree ≤ 2 * d := by
        rw [hfac, natDegree_mul hg0 hq0, hg] at hd
        omega
      obtain ⟨v, hv, hval⟩ := ih q hdq hq
      refine ⟨(X - C z) * v, ?_, fun x => ?_⟩
      · exact natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; omega)
      · rw [hfac, eval_mul, hnorm, hval, eval_mul, eval_sub, eval_X, eval_C, norm_mul,
          mul_pow]

end C174RealPolynomialFactor

end

end
