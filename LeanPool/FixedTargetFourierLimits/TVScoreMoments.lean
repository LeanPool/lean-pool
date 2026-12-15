/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.TVBinomial

/-! Actual binomial expectations and the exact second-difference score second moment. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace CXS61Lean3.TV

/-- The expectation of `f` against the binomial masses on counts from zero to `n`. -/
def binExpect (n : ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), binMass n p k * f k

@[simp] theorem binExpect_const (n : ℕ) (p c : ℝ) :
    binExpect n p (fun _ => c) = c := by
  unfold binExpect
  rw [← Finset.sum_mul, binMass_sum, one_mul]

@[simp] theorem binExpect_zero (p : ℝ) (f : ℕ → ℝ) : binExpect 0 p f = f 0 := by
  simp [binExpect, binMass]

theorem binExpect_congr (n : ℕ) (p : ℝ) (f g : ℕ → ℝ) (h : ∀ k, f k = g k) :
    binExpect n p f = binExpect n p g := by
  simp_rw [binExpect, h]

@[simp] theorem binExpect_add (n : ℕ) (p : ℝ) (f g : ℕ → ℝ) :
    binExpect n p (fun k => f k + g k) = binExpect n p f + binExpect n p g := by
  simp [binExpect, mul_add, Finset.sum_add_distrib]

@[simp] theorem binExpect_mul (n : ℕ) (p c : ℝ) (f : ℕ → ℝ) :
    binExpect n p (fun k => c * f k) = c * binExpect n p f := by
  simp [binExpect, Finset.mul_sum, mul_left_comm]

/-- Exact Bernoulli convolution recursion, derived from Pascal's identity. -/
theorem binExpect_succ (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    binExpect (n+1) p f =
      (1-p)*binExpect n p f + p*binExpect n p (fun k => f (k+1)) := by
  have h := Finset.sum_choose_succ_mul (fun k l => p^k * (1-p)^l * f k) n
  unfold binExpect binMass
  simp only [Nat.add_assoc, ← mul_assoc] at h ⊢
  rw [h, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hn : k ≤ n := by simpa using hk
    have he : n+1-k = n-k+1 := by omega
    rw [he, pow_succ]
    ring
  · apply Finset.sum_congr rfl
    intro k hk
    rw [pow_succ]
    ring

/-- Mean of the genuine finite binomial distribution. -/
theorem binExpect_first (n : ℕ) (p : ℝ) :
    binExpect n p (fun k => (k : ℝ)) = n*p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [binExpect_succ]
    simp only [Nat.cast_add, Nat.cast_one, binExpect_add, binExpect_const, ih]
    ring

/-- Second raw moment, with polynomial falling factorials valid also at n=0. -/
theorem binExpect_second (n : ℕ) (p : ℝ) :
    binExpect n p (fun k => (k : ℝ)^2) = n*(n-1)*p^2+n*p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [binExpect_succ]
    have shift : binExpect n p (fun k => ((k+1 : ℕ) : ℝ)^2) =
        binExpect n p (fun k => (k : ℝ)^2 + 2*(k : ℝ) + 1) := by
      apply binExpect_congr
      intro k
      push_cast
      ring
    rw [shift]
    simp only [binExpect_add, binExpect_mul, binExpect_const, binExpect_first, ih,
      Nat.cast_add, Nat.cast_one]
    ring

/-- Third raw moment of the actual binomial law. -/
theorem binExpect_third (n : ℕ) (p : ℝ) :
    binExpect n p (fun k => (k : ℝ)^3) =
      n*(n-1)*(n-2)*p^3 + 3*n*(n-1)*p^2 + n*p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [binExpect_succ]
    have shift : binExpect n p (fun k => ((k+1 : ℕ) : ℝ)^3) =
        binExpect n p (fun k => (k : ℝ)^3 + 3*(k : ℝ)^2 + 3*(k : ℝ) + 1) := by
      apply binExpect_congr
      intro k
      push_cast
      ring
    rw [shift]
    simp only [binExpect_add, binExpect_mul, binExpect_const, binExpect_first,
      binExpect_second, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Fourth raw moment, including all small-count cases without separate assumptions. -/
theorem binExpect_fourth (n : ℕ) (p : ℝ) :
    binExpect n p (fun k => (k : ℝ)^4) =
      n*(n-1)*(n-2)*(n-3)*p^4 + 6*n*(n-1)*(n-2)*p^3 +
      7*n*(n-1)*p^2 + n*p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [binExpect_succ]
    have shift : binExpect n p (fun k => ((k+1 : ℕ) : ℝ)^4) =
        binExpect n p (fun k => (k : ℝ)^4 + 4*(k : ℝ)^3 + 6*(k : ℝ)^2 +
          4*(k : ℝ) + 1) := by
      apply binExpect_congr
      intro k
      push_cast
      ring
    rw [shift]
    simp only [binExpect_add, binExpect_mul, binExpect_const, binExpect_first,
      binExpect_second, binExpect_third, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- The numerator of the DRE22 second-difference score, with `n=k+2`. -/
def secondScore (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  ((n : ℝ)*p-j)^2 + (1-2*p)*((n : ℝ)*p-j) - n*p*(1-p)

theorem secondScore_polynomial (n : ℕ) (p : ℝ) (j : ℕ) :
    secondScore n p j = (j : ℝ)^2 + (2*p-1-2*n*p)*j + n*(n-1)*p^2 := by
  unfold secondScore
  ring

/-- The score has exactly zero expectation under the actual binomial law. -/
theorem secondScore_mean (n : ℕ) (p : ℝ) :
    binExpect n p (secondScore n p) = 0 := by
  change binExpect n p (fun j => secondScore n p j) = 0
  simp_rw [secondScore_polynomial]
  simp only [binExpect_add, binExpect_mul, binExpect_const, binExpect_first, binExpect_second]
  ring

/-- DRE22 equation (3)'s decisive moment: derived from the finite law, not postulated. -/
theorem secondScore_second_moment (n : ℕ) (p : ℝ) :
    binExpect n p (fun j => (secondScore n p j)^2) =
      2*n*(n-1)*(p*(1-p))^2 := by
  have h : (fun j => (secondScore n p j)^2) = (fun (j : ℕ) => (j : ℝ)^4 +
      (2*(2*p-1-2*n*p))*(j : ℝ)^3 +
      ((2*p-1-2*n*p)^2+2*n*(n-1)*p^2)*(j : ℝ)^2 +
      (2*(2*p-1-2*n*p)*(n*(n-1)*p^2))*(j : ℝ) + (n*(n-1)*p^2)^2) := by
    funext j
    rw [secondScore_polynomial]
    ring
  rw [h]
  simp only [binExpect_add, binExpect_mul, binExpect_const, binExpect_first,
    binExpect_second, binExpect_third, binExpect_fourth]
  ring

/-- Cauchy--Schwarz in the genuine binomial measure. -/
theorem binExpect_abs_sq_le (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (f : ℕ → ℝ) :
    (binExpect n p (fun j => |f j|))^2 ≤ binExpect n p (fun j => (f j)^2) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range (n+1))
    (f := fun j => binMass n p j) (g := fun j => binMass n p j * (f j)^2)
    (r := fun j => binMass n p j * |f j|)
    (fun j _ => binMass_nonneg n hp hp1 j)
    (fun j _ => mul_nonneg (binMass_nonneg n hp hp1 j) (sq_nonneg _))
    (fun j _ => by rw [mul_pow, sq_abs]; nlinarith)
  simpa [binMass_sum, binExpect] using h

/-- The exact score moment gives the quantitative L1 score bound, before division. -/
theorem secondScore_abs_expectation_sq (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (binExpect n p (fun j => |secondScore n p j|))^2 ≤ 2*n*(n-1)*(p*(1-p))^2 := by
  simpa [secondScore_second_moment] using binExpect_abs_sq_le n hp hp1 (secondScore n p)

end CXS61Lean3.TV
