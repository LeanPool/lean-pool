/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-! Fixed-length polynomial pseudo-division with an even, positive specialization
factor. This is a symbolic algebra helper for real sign-table elimination; no
projection or quantifier-elimination correctness theorem is asserted here. -/

@[expose] public section

noncomputable section
open Polynomial SignType

namespace C149.EvenPseudoRemainder

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Cancel coefficient `d+k` using the selected divisor coefficient `d`.
The square scaling preserves signs after every real specialization for which
that selected coefficient is nonzero. No inverse is used. -/
def step (d k : ℕ) (p q : R[X]) : R[X] :=
  C (q.coeff d ^ 2) * p -
    C (q.coeff d * p.coeff (d+k)) * (q * X^k)

/-- Perform exactly `n` cancellation steps, from degree `d+n-1` down to `d`.
The fixed recursion length makes specialization commute without any assumptions
about leading coefficients or about specialized degrees. -/
def prem (d : ℕ) : ℕ → R[X] → R[X] → R[X]
  | 0, p, _ => p
  | n+1, p, q => prem d n (step d n p q) q

@[simp] theorem map_step (f : R →+* S) (d k : ℕ) (p q : R[X]) :
    (step d k p q).map f = step d k (p.map f) (q.map f) := by
  simp [step, Polynomial.map_sub, Polynomial.map_mul]

@[simp] theorem map_prem (f : R →+* S) (d n : ℕ) (p q : R[X]) :
    (prem d n p q).map f = prem d n (p.map f) (q.map f) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [prem, ih, map_step]

/-- A cancellation step lowers the known upper bound by one, including when
some selected coefficients vanish. Thus it is valid uniformly on degenerate
specializations and over coefficient rings with zero divisors. -/
theorem degree_step_lt (d k : ℕ) (p q : R[X])
    (hq : q.natDegree ≤ d) (hp : p.degree < (d + k + 1 : ℕ)) :
    (step d k p q).degree < (d+k : ℕ) := by
  rw [degree_lt_iff_coeff_zero] at hp ⊢
  intro m hm
  by_cases heq : m = d+k
  · subst m
    simp only [step, coeff_sub, coeff_C_mul, coeff_mul_X_pow]
    ring
  · have hp0 : p.coeff m = 0 := hp m (by omega)
    have hk : k ≤ m := by omega
    have hq0 : q.coeff (m-k) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [step, coeff_sub, coeff_C_mul, coeff_mul_X_pow', ite_eq_left hk,
      hp0, hq0, mul_zero, sub_zero]

/-- The final remainder has degree below the selected divisor degree. The
`degree` formulation handles zero remainders and the constant-divisor case. -/
theorem degree_prem_lt (d n : ℕ) (p q : R[X])
    (hq : q.natDegree ≤ d) (hp : p.degree < (d + n : ℕ)) :
    (prem d n p q).degree < (d : ℕ) := by
  induction n generalizing p with
  | zero => simpa [prem] using hp
  | succ n ih =>
    apply ih
    exact degree_step_lt d n p q hq (by simpa [Nat.add_assoc] using hp)

/-- A convenient length for a symbolic dividend with degree at most `N`.
It is also valid when `d > N`; no truncated subtraction side case is needed. -/
theorem degree_prem_bound (N d : ℕ) (p q : R[X])
    (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ d) :
    (prem d (N-d+1) p q).degree < (d : ℕ) := by
  apply degree_prem_lt d (N-d+1) p q hq
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  exact coeff_eq_zero_of_natDegree_lt (by omega)

@[simp] theorem eval_step_of_root (d k : ℕ) (p q : R[X]) (x : R)
    (hx : q.eval x = 0) :
    (step d k p q).eval x = q.coeff d ^ 2 * p.eval x := by
  simp [step, hx]

/-- Exact positive scaling at roots, without a squarefree or simplicity
assumption on the divisor. -/
theorem eval_prem_of_root (d n : ℕ) (p q : R[X]) (x : R)
    (hx : q.eval x = 0) :
    (prem d n p q).eval x = (q.coeff d ^ 2)^n * p.eval x := by
  induction n generalizing p with
  | zero => simp [prem]
  | succ n ih =>
    rw [prem, ih, eval_step_of_root d n p q x hx]
    simp [pow_succ, mul_assoc]

/-- The real root-sign transfer used in the sign-table lift. Equality signs
and repeated roots are included literally. -/
theorem sign_prem_of_root (d n : ℕ) (p q : ℝ[X]) (x : ℝ)
    (hx : q.eval x = 0) (ha : q.coeff d ≠ 0) :
    SignType.sign ((prem d n p q).eval x) = SignType.sign (p.eval x) := by
  rw [eval_prem_of_root d n p q x hx, sign_mul,
    sign_pos (pow_pos (sq_pos_of_ne_zero ha) n), one_mul]

/-- At a specialization, use only the specialized degree bound. The symbolic
divisor itself can have a larger degree whose coefficients vanish there. -/
theorem degree_map_prem_lt (f : R →+* S) (d n : ℕ) (p q : R[X])
    (hq : (q.map f).natDegree ≤ d)
    (hp : (p.map f).degree < (d + n : ℕ)) :
    ((prem d n p q).map f).degree < (d : ℕ) := by
  rw [map_prem]
  exact degree_prem_lt d n (p.map f) (q.map f) hq hp

theorem sign_map_prem_of_root (f : R →+* ℝ) (d n : ℕ) (p q : R[X]) (x : ℝ)
    (hx : (q.map f).eval x = 0) (ha : f (q.coeff d) ≠ 0) :
    SignType.sign (((prem d n p q).map f).eval x) =
      SignType.sign ((p.map f).eval x) := by
  rw [map_prem]
  apply sign_prem_of_root d n (p.map f) (q.map f) x hx
  simpa using ha


end C149.EvenPseudoRemainder
